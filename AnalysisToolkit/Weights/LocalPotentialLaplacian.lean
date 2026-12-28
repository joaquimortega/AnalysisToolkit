/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Weights.LocalPotential
public import AnalysisToolkit.Weights.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The equation of the local potential

For `IsLocalPotentialData Ω σ s`:

* `AnalysisToolkit.IsLocalPotentialData.integral_localPotential_mul_laplacian`:
  `Δ (localPotential σ s) = smoothedDensity σ s - σ` in the sense of distributions on `Ω`;
* `AnalysisToolkit.IsSubharmonicWeight.add_localPotential`: adding the local potential of its
  Riesz measure to a weight gives a weight with a smoothed measure;
* `AnalysisToolkit.exists_localPotential_le`: a pointwise bound with a universal constant.

**Provenance.** `OrtegaCerdaMultipliers/Potential/Local.lean` of MR1949832 (same author,
Apache-2.0); renamings as in `AnalysisToolkit.Weights.LocalPotential`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Laplacian Real Topology

namespace AnalysisToolkit

namespace IsLocalPotentialData

variable {Ω : Set ℂ} {σ : Measure ℂ} {s : ℂ → ℝ}

/-- A function on `ℂ × ℂ` is integrable for `volume.prod σ` if its integrals in the first variable
are bounded by a constant on a set of finite measure and vanish outside. -/
private theorem integrable_uncurry_of_integral_norm_le_indicator [SigmaFinite σ] {F : ℂ → ℂ → ℝ}
    {A : Set ℂ} {C : ℝ} (hA : MeasurableSet A) (hσA : σ A < ∞)
    (hF : StronglyMeasurable (Function.uncurry F))
    (hint : ∀ᵐ ζ ∂σ, Integrable fun z ↦ F z ζ)
    (hle : ∀ᵐ ζ ∂σ, ∫ z, ‖F z ζ‖ ≤ A.indicator (fun _ ↦ C) ζ) :
    Integrable (Function.uncurry F) (volume.prod σ) := by
  rw [integrable_prod_iff' hF.aestronglyMeasurable]
  refine ⟨hint, Integrable.mono' (g := A.indicator fun _ ↦ C)
    ((integrable_indicator_iff hA).2 (integrableOn_const hσA.ne))
    (hF.norm.integral_prod_left' (μ := volume)).aestronglyMeasurable ?_⟩
  filter_upwards [hle] with ζ hζ
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hζ

/-- The potential part `(z, ζ) ↦ G_{s ζ}(z − ζ) Δχ(z)` is integrable for `volume.prod σ`. -/
private theorem integrable_potentialPart (h : IsLocalPotentialData Ω σ s) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable (Function.uncurry fun z ζ ↦ mollifierPotential (s ζ) (z - ζ) * Δ χ z)
      (volume.prod σ) := by
  have := h.sigmaFinite
  set K := tsupport χ
  set A := {ζ | ∃ z ∈ K, dist z ζ < s ζ}
  have hA : MeasurableSet A := h.measurableSet_nbhd hc
  have hσA : σ A < ∞ := h.measure_nbhd_lt_top K hs hc
  obtain ⟨S, hS⟩ := h.exists_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_integral_abs_mollifierPotential_le
  have hΔc := hχ.continuous_laplacian
  have hΔs := hc.laplacian
  obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support hΔs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfar : ∀ ζ ∈ Ω, ζ ∉ A → ∀ z ∈ K, s ζ ≤ ‖z - ζ‖ := fun ζ _ hζA z hz ↦ by
    by_contra hcon
    exact hζA ⟨z, hz, by rw [dist_eq_norm]; exact not_le.1 hcon⟩
  have hΔK : ∀ z, z ∉ K → Δ χ z = 0 := fun z hz ↦
    TauCeti.laplacian_of_notMem_tsupport hz
  set F : ℂ → ℂ → ℝ := fun z ζ ↦ mollifierPotential (s ζ) (z - ζ) * Δ χ z with hFdef
  have hFm : StronglyMeasurable (Function.uncurry F) :=
    ((measurable_mollifierPotential_sub h.measurable).mul
      (hΔc.measurable.comp measurable_fst)).stronglyMeasurable
  have hFint : ∀ ζ ∈ Ω, Integrable (fun z ↦ F z ζ) := fun ζ hζ ↦
    ((hC₁ (s ζ) (h.pos ζ hζ)).1.comp_sub_right ζ).mul_bdd hΔc.aestronglyMeasurable
      (Eventually.of_forall hM)
  have hFnorm : ∀ ζ ∈ Ω, ∫ z, ‖F z ζ‖ ≤ A.indicator (fun _ ↦ M * (C₁ * S ^ 2)) ζ := by
    intro ζ hζ
    have hsζ := h.pos ζ hζ
    by_cases hζA : ζ ∈ A
    · rw [indicator_of_mem hζA]
      calc ∫ z, ‖F z ζ‖ ≤ ∫ z, M * |mollifierPotential (s ζ) (z - ζ)| := by
            refine integral_mono (hFint ζ hζ).norm
              (((hC₁ (s ζ) hsζ).1.comp_sub_right ζ).abs.const_mul M) fun z ↦ ?_
            rw [hFdef, norm_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
        _ = M * ∫ z, |mollifierPotential (s ζ) z| := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (fun z ↦ |mollifierPotential (s ζ) z|) ζ]
        _ ≤ M * (C₁ * S ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((hC₁ (s ζ) hsζ).2.trans ?_) hM0
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hsζ.le (hS ζ) 2) hC₁0
    · rw [indicator_of_notMem hζA]
      refine le_of_eq ?_
      rw [← integral_zero ℂ ℝ]
      congr 1; ext z
      by_cases hz : z ∈ K
      · simp [hFdef, mollifierPotential_eq_zero hsζ (hfar ζ hζ hζA z hz)]
      · simp [hFdef, hΔK z hz]
  exact integrable_uncurry_of_integral_norm_le_indicator hA hσA hFm
    (h.ae_mem.mono fun ζ hζ ↦ hFint ζ hζ) (h.ae_mem.mono hFnorm)

/-- The smoothed part `(z, ζ) ↦ k_{s ζ}(z − ζ) χ(z)` is integrable for `volume.prod σ`. -/
private theorem integrable_smoothPart (h : IsLocalPotentialData Ω σ s) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable (Function.uncurry fun z ζ ↦ mollifierKernel (s ζ) (z - ζ) * χ z)
      (volume.prod σ) := by
  have := h.sigmaFinite
  set K := tsupport χ
  set A := {ζ | ∃ z ∈ K, dist z ζ < s ζ}
  have hA : MeasurableSet A := h.measurableSet_nbhd hc
  have hσA : σ A < ∞ := h.measure_nbhd_lt_top K hs hc
  have hχc := hχ.continuous
  obtain ⟨Mχ, hMχ⟩ := hχc.bounded_above_of_compact_support hc
  have hfar : ∀ ζ ∈ Ω, ζ ∉ A → ∀ z ∈ K, s ζ ≤ ‖z - ζ‖ := fun ζ _ hζA z hz ↦ by
    by_contra hcon
    exact hζA ⟨z, hz, by rw [dist_eq_norm]; exact not_le.1 hcon⟩
  have hχK : ∀ z, z ∉ K → χ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  set H : ℂ → ℂ → ℝ := fun z ζ ↦ mollifierKernel (s ζ) (z - ζ) * χ z with hHdef
  have hHm : StronglyMeasurable (Function.uncurry H) :=
    ((measurable_mollifierKernel_sub h.measurable).mul (hχc.measurable.comp
      measurable_fst)).stronglyMeasurable
  have hHint : ∀ ζ, Integrable (fun z ↦ H z ζ) := fun ζ ↦
    (((contDiff_mollifierKernel _).continuous.comp
      (continuous_id.sub continuous_const)).mul hχc).integrable_of_hasCompactSupport hc.mul_left
  have hHnorm : ∀ ζ ∈ Ω, ∫ z, ‖H z ζ‖ ≤ A.indicator (fun _ ↦ Mχ) ζ := by
    intro ζ hζ
    have hsζ := h.pos ζ hζ
    by_cases hζA : ζ ∈ A
    · rw [indicator_of_mem hζA]
      calc ∫ z, ‖H z ζ‖ ≤ ∫ z, mollifierKernel (s ζ) (z - ζ) * Mχ := by
            refine integral_mono (hHint ζ).norm
              ((((contDiff_mollifierKernel _).continuous.integrable_of_hasCompactSupport
                (hasCompactSupport_mollifierKernel hsζ)).comp_sub_right ζ).mul_const Mχ) fun z ↦ ?_
            rw [hHdef, norm_mul, Real.norm_eq_abs, abs_of_nonneg (mollifierKernel_nonneg hsζ _)]
            exact mul_le_mul_of_nonneg_left (hMχ z) (mollifierKernel_nonneg hsζ _)
        _ = Mχ := by
            rw [integral_mul_const,
              show (∫ z, mollifierKernel (s ζ) (z - ζ)) = 1 from integral_mollifierKernel_sub hsζ ζ,
              one_mul]
    · rw [indicator_of_notMem hζA]
      refine le_of_eq ?_
      rw [← integral_zero ℂ ℝ]
      congr 1; ext z
      by_cases hz : z ∈ K
      · simp [hHdef, mollifierKernel_eq_zero hsζ (hfar ζ hζ hζA z hz)]
      · simp [hHdef, hχK z hz]
  exact integrable_uncurry_of_integral_norm_le_indicator hA hσA hHm
    (ae_of_all _ hHint) (h.ae_mem.mono hHnorm)

/-- **`ΔV = σ̃ − σ` weakly**: with `V = localPotential σ s` and `σ̃` the measure with density
`smoothedDensity σ s`, `∫ V Δχ = ∫ χ dσ̃ - ∫ χ dσ` for `χ` of class `C²` with compact support in
`Ω`. -/
theorem integral_localPotential_mul_laplacian (h : IsLocalPotentialData Ω σ s) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ z, localPotential σ s z * Δ χ z =
      ∫ z, χ z ∂(volume.withDensity (smoothedDensity σ s)) - ∫ z, χ z ∂σ := by
  have := h.sigmaFinite
  set K := tsupport χ
  have hKm : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  have hχc := hχ.continuous
  have hχK : ∀ z, z ∉ K → χ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  set F : ℂ → ℂ → ℝ := fun z ζ ↦ mollifierPotential (s ζ) (z - ζ) * Δ χ z with hFdef
  have hFint2 : Integrable (Function.uncurry F) (volume.prod σ) :=
    h.integrable_potentialPart hχ hc hs
  set H : ℂ → ℂ → ℝ := fun z ζ ↦ mollifierKernel (s ζ) (z - ζ) * χ z with hHdef
  have hHint2 : Integrable (Function.uncurry H) (volume.prod σ) :=
    h.integrable_smoothPart hχ hc hs
  have hχσ : Integrable χ σ :=
    hχc.integrable_of_measure_tsupport_lt_top hc (h.measure_lt_top hs hc)
  -- the density side
  set ρ := smoothedDensity σ s
  have hρm : Measurable ρ := h.measurable_smoothedDensity
  have hρlt : ∀ᵐ x ∂volume.restrict K, ρ x < ∞ :=
    ae_lt_top hρm (h.lintegral_smoothedDensity_lt_top hs hc).ne
  have hwd : ∫ z, χ z ∂(volume.withDensity ρ) = ∫ z, (ρ z).toReal * χ z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hχK x hx),
      restrict_withDensity hKm, integral_withDensity_eq_integral_toReal_smul hρm hρlt,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro x hx
      rw [hχK x hx, smul_zero]
  have hinner : ∀ z, ∫ ζ, H z ζ ∂σ = (ρ z).toReal * χ z := by
    intro z
    rw [hHdef]
    simp only
    rw [integral_mul_const, integral_eq_lintegral_of_nonneg_ae]
    · rfl
    · filter_upwards [h.ae_mem] with ζ hζ using mollifierKernel_nonneg (h.pos ζ hζ) _
    · exact ((measurable_mollifierKernel_sub h.measurable).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  -- assemble
  calc ∫ z, localPotential σ s z * Δ χ z = ∫ z, ∫ ζ, F z ζ ∂σ := by
        congr 1; ext z
        rw [hFdef]
        simp only [localPotential]
        rw [integral_mul_const]
    _ = ∫ ζ, (∫ z, F z ζ) ∂σ := integral_integral_swap hFint2
    _ = ∫ ζ, ((∫ z, H z ζ) - χ ζ) ∂σ := by
        refine integral_congr_ae ?_
        filter_upwards [h.ae_mem] with ζ hζ
        exact integral_mollifierPotential_mul_laplacian (h.pos ζ hζ) hχ hc ζ
    _ = (∫ ζ, (∫ z, H z ζ) ∂σ) - ∫ ζ, χ ζ ∂σ :=
        integral_sub hHint2.integral_prod_right hχσ
    _ = (∫ z, ∫ ζ, H z ζ ∂σ) - ∫ ζ, χ ζ ∂σ := by rw [integral_integral_swap hHint2]
    _ = _ := by simp_rw [hinner, hwd]

end IsLocalPotentialData

/-- **Regularization of a weight**: adding the local potential of the Riesz measure `μ` of a weight
gives a weight whose measure is the smoothed measure, which has a density. -/
theorem IsSubharmonicWeight.add_localPotential {Ω : Set ℂ} {φ s : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight Ω φ μ) (hs : IsLocalPotentialData Ω μ s) :
    IsSubharmonicWeight Ω (fun z ↦ φ z + localPotential μ s z)
      (volume.withDensity (smoothedDensity μ s)) := by
  refine ⟨h.continuousOn.add hs.continuousOn_localPotential, fun K hK hKc ↦ ?_, ?_,
    fun χ hχ hc hsu ↦ ?_⟩
  · rw [withDensity_apply _ hKc.measurableSet]
    exact hs.lintegral_smoothedDensity_lt_top hK hKc
  · rw [withDensity_apply _ hs.isOpen.measurableSet.compl]
    exact setLIntegral_eq_zero hs.isOpen.measurableSet.compl
      fun x hx ↦ hs.smoothedDensity_eq_zero hx
  · have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
    have hi : ∀ u : ℂ → ℝ, ContinuousOn u Ω → Integrable fun z ↦ u z * Δ χ z := fun u hu ↦
      (ContinuousOn.continuous_of_tsupport_subset
        (hu.mul hχ2.continuous_laplacian.continuousOn) hs.isOpen
        ((tsupport_mul_subset_right (f := u)).trans
          ((TauCeti.tsupport_laplacian_subset χ).trans hsu))).integrable_of_hasCompactSupport
        (hc.laplacian.mul_left (f := u))
    simp only [add_mul]
    rw [integral_add (hi _ h.continuousOn) (hi _ hs.continuousOn_localPotential),
      h.integral_mul_laplacian χ hχ hc hsu, hs.integral_localPotential_mul_laplacian hχ2 hc hsu]
    ring

/-- **Pointwise bound**: there is a universal `C₀ ≥ 0` (that of
`exists_mollifierPotential_le_log`) such that, under `IsLocalPotentialData Ω σ s`, at every `z`,
`V(z) ≤ ∫_{|z-ζ|<s(ζ)} (4π)⁻¹ (log (s(ζ)²/|z-ζ|²) + C₀) dσ(ζ)`, with `V = localPotential σ s`. -/
theorem exists_localPotential_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (Ω : Set ℂ) (σ : Measure ℂ) (s : ℂ → ℝ),
    IsLocalPotentialData Ω σ s → ∀ z : ℂ,
      ENNReal.ofReal (localPotential σ s z) ≤
        ∫⁻ ζ in {ζ | dist z ζ < s ζ},
          ENNReal.ofReal ((4 * π)⁻¹ * (Real.log (s ζ ^ 2 / ‖z - ζ‖ ^ 2) + C₀)) ∂σ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_mollifierPotential_le_log
  refine ⟨C₀, hC₀, fun Ω σ s h z ↦ ?_⟩
  set B := {ζ | dist z ζ < s ζ}
  have hB : MeasurableSet B := measurableSet_lt (measurable_const.dist measurable_id) h.measurable
  have hnn : 0 ≤ᵐ[σ] fun ζ ↦ mollifierPotential (s ζ) (z - ζ) := by
    filter_upwards [h.ae_mem, h.ae_ne z] with ζ hζ hζz
    exact mollifierPotential_nonneg (h.pos ζ hζ) (sub_ne_zero.2 hζz.symm)
  have h1 : ENNReal.ofReal (localPotential σ s z) ≤
      ∫⁻ ζ, ENNReal.ofReal (mollifierPotential (s ζ) (z - ζ)) ∂σ := by
    unfold localPotential
    by_cases hint : Integrable (fun ζ ↦ mollifierPotential (s ζ) (z - ζ)) σ
    · rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    · rw [integral_undef hint, ENNReal.ofReal_zero]
      exact bot_le
  refine h1.trans ?_
  rw [← lintegral_indicator hB]
  refine lintegral_mono_ae ?_
  filter_upwards [h.ae_mem, h.ae_ne z] with ζ hζ hζz
  have hne : z - ζ ≠ 0 := sub_ne_zero.2 hζz.symm
  by_cases hζB : ζ ∈ B
  · rw [indicator_of_mem hζB]
    have hlt : ‖z - ζ‖ < s ζ := by rw [← dist_eq_norm]; exact hζB
    exact ENNReal.ofReal_le_ofReal (hC (s ζ) (h.pos ζ hζ) (z - ζ) hne hlt)
  · rw [indicator_of_notMem hζB]
    have hge : s ζ ≤ ‖z - ζ‖ := by
      rw [← dist_eq_norm]; exact not_lt.1 hζB
    rw [mollifierPotential_eq_zero (h.pos ζ hζ) hge, ENNReal.ofReal_zero]

end AnalysisToolkit
