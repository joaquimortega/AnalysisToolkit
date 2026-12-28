/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Weights.Subharmonic
public import AnalysisToolkit.Complex.LocalEstimates
public import AnalysisToolkit.Complex.LogPotential
public import AnalysisToolkit.Complex.Polar
public import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Local holomorphic approximation of a subharmonic weight

`(φ, μ)` is a continuous subharmonic weight (`IsSubharmonicWeight`, `Δφ = μ` with the standard
Laplacian) and `ball a R` a disc in its domain.

## Main results

* `IsSubharmonicWeight.exists_harmonicOnNhd_sub_ae_eq`: the **Riesz decomposition** on the disc,
  `φ = H + (2π)⁻¹ ∫_{ball a R} log (‖z - ζ‖ / (2R)) dμ(ζ)` with `H` harmonic.
* `IsSubharmonicWeight.exists_differentiableOn_le_re`: `φ ≤ Re g` with `g` holomorphic.
* `IsSubharmonicWeight.exists_differentiableOn_re_approx`: if moreover the local logarithmic
  potential `∫ log (2R / ‖z - ζ‖) dμ(ζ)` is at most `A` on the disc, then
  `Re g - A / (2π) ≤ φ ≤ Re g`.
* `IsSubharmonicWeight.exists_differentiableOn_re_approx_of_le_smul`: if `μ ≤ M · dm` on the disc
  then `Re g - M R² ≤ φ ≤ Re g` and `φ - Re g` is `4 M R`-Lipschitz.

A bound `μ (ball a R) ≤ M` on the mass alone gives only the one-sided estimate `φ ≤ Re g`: a
smoothed point mass shows that `Re g - φ` is not bounded in terms of the mass.

**Provenance.** The statements are those of `BerndtssonOrtegaCerda/Complex/LocalApprox.lean`,
`BeurlingDensity/LocalEstimates.lean` and `BeurlingDensity/LocalEstimates/HoloApproxAux.lean` (all
MR1655834), same author, Apache-2.0, where the weight is `C²` with bounded Laplacian.  The proofs
are new: the Riesz decomposition replaces the solution of `∂̄` and the mollification of the weight,
the constants are better, and the radius is arbitrary.
-/

public section

open MeasureTheory Metric Set InnerProductSpace Filter
open scoped ENNReal NNReal Topology Laplacian Real

namespace AnalysisToolkit

/-! ### The local logarithmic potential -/

/-- `∫_0^ρ s log (ρ / s) ds = ρ² / 4`. -/
private theorem lintegral_mul_log_div {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ s in Ioo (0 : ℝ) ρ, ENNReal.ofReal s * ENNReal.ofReal (Real.log (ρ / s)) =
      ENNReal.ofReal (ρ ^ 2 / 4) := by
  set F : ℝ → ℝ := fun s ↦ s ^ 2 / 2 * Real.log ρ - s / 2 * (s * Real.log s) + s ^ 2 / 4
  have hF : Continuous F :=
    (((continuous_pow 2).div_const 2).mul_const _ |>.sub
      ((continuous_id.div_const 2).mul Real.continuous_mul_log)).add
      ((continuous_pow 2).div_const 4)
  have hd : ∀ s ∈ Ioo (0 : ℝ) ρ, HasDerivAt F (s * Real.log (ρ / s)) s := fun s hs ↦ by
    have h := ((((hasDerivAt_pow 2 s).div_const 2).mul_const (Real.log ρ)).sub
      (((hasDerivAt_id s).div_const 2).mul (Real.hasDerivAt_mul_log hs.1.ne'))).add
      ((hasDerivAt_pow 2 s).div_const 4)
    refine h.congr_deriv ?_
    rw [Real.log_div hρ.ne' hs.1.ne']
    simp only [id, Nat.cast_ofNat]
    ring
  have hnn : ∀ s ∈ Ioo (0 : ℝ) ρ, 0 ≤ s * Real.log (ρ / s) := fun s hs ↦
    mul_nonneg hs.1.le (Real.log_nonneg ((one_le_div hs.1).2 hs.2.le))
  have hint : IntegrableOn (fun s ↦ s * Real.log (ρ / s)) (Ioc 0 ρ) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hF.continuousOn hd hnn
  have heq : ∫ s in (0 : ℝ)..ρ, s * Real.log (ρ / s) = F ρ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hF.continuousOn hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).2 hint)
  have hF0 : F ρ - F 0 = ρ ^ 2 / 4 := by simp only [F]; ring
  rw [intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo, hF0] at heq
  rw [← heq, ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hnn))]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (ENNReal.ofReal_mul hs.1.le).symm

/-- The local logarithmic potential of the area measure on a disc of radius `R` is at most
`2 π R²`. -/
theorem setLIntegral_ball_log_div_norm_sub_le {a z : ℂ} {R : ℝ} (hz : z ∈ ball a R) :
    ∫⁻ ζ in ball a R, ENNReal.ofReal (Real.log (2 * R / ‖z - ζ‖)) ≤
      ENNReal.ofReal (2 * π * R ^ 2) := by
  have hR : 0 < R := pos_of_mem_ball hz
  have hsub : ball a R ⊆ ball z (2 * R) := ball_subset_ball' (by
    rw [mem_ball, dist_comm] at hz; linarith)
  refine (lintegral_mono_set hsub).trans_eq ?_
  simp_rw [norm_sub_rev z]
  rw [setLIntegral_ball_comp_norm_sub z (2 * R)
      (F := fun s ↦ ENNReal.ofReal (Real.log (2 * R / s))) (by fun_prop),
    lintegral_mul_log_div (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem log_norm_sub_div_nonpos {a z ζ : ℂ} {R : ℝ} (hz : z ∈ ball a R)
    (hζ : ζ ∈ ball a R) : Real.log (‖z - ζ‖ / (2 * R)) ≤ 0 := by
  have hR : 0 < R := pos_of_mem_ball hz
  refine Real.log_nonpos (by positivity) ((div_le_one (by positivity)).2 ?_)
  rw [mem_ball] at hz hζ
  rw [← dist_eq_norm]
  linarith [dist_triangle_right z ζ a]

/-- `log (‖z - ζ‖ / c)` is `log ‖z - ζ‖ - log c`, integrated against a measure without an atom
at `z`. -/
private theorem integral_log_norm_sub_div {ν : Measure ℂ} [IsFiniteMeasure ν] {z : ℂ} {c : ℝ}
    (hc : c ≠ 0) (hz : ν {z} = 0) (hi : Integrable (fun ζ ↦ Real.log ‖z - ζ‖) ν) :
    ∫ ζ, Real.log (‖z - ζ‖ / c) ∂ν = (∫ ζ, Real.log ‖z - ζ‖ ∂ν) - ν.real univ * Real.log c := by
  have h : (fun ζ ↦ Real.log (‖z - ζ‖ / c)) =ᵐ[ν] fun ζ ↦ Real.log ‖z - ζ‖ - Real.log c := by
    have : ∀ᵐ ζ ∂ν, ζ ≠ z := by
      rw [ae_iff]; simpa using hz
    filter_upwards [this] with ζ hζ
    rw [Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ.symm)) hc]
  rw [integral_congr_ae h, integral_sub hi (integrable_const _), integral_const, smul_eq_mul]

/-- Lower bound for the potential in terms of the integral of `log⁺`. -/
private theorem neg_div_le_potential {μ : Measure ℂ} {a w : ℂ} {R A : ℝ} (hA : 0 ≤ A)
    (hw : w ∈ ball a R)
    (hpot : ∫⁻ ζ in ball a R, ENNReal.ofReal (Real.log (2 * R / ‖w - ζ‖)) ∂μ ≤ ENNReal.ofReal A) :
    -(A / (2 * π)) ≤ (2 * π)⁻¹ * ∫ ζ in ball a R, Real.log (‖w - ζ‖ / (2 * R)) ∂μ := by
  have e : ∀ ζ, Real.log (‖w - ζ‖ / (2 * R)) = -Real.log (2 * R / ‖w - ζ‖) := fun ζ ↦ by
    rw [← Real.log_inv, inv_div]
  have hI : ∫ ζ in ball a R, Real.log (2 * R / ‖w - ζ‖) ∂μ ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · exact ENNReal.toReal_le_of_le_ofReal hA hpot
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have := log_norm_sub_div_nonpos hw hζ
      rw [e] at this
      exact neg_nonpos.1 this
    · exact (by fun_prop : Measurable fun ζ ↦ Real.log (2 * R / ‖w - ζ‖)).aestronglyMeasurable
  simp_rw [e, integral_neg, mul_neg, neg_le_neg_iff, div_eq_inv_mul A]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

namespace IsSubharmonicWeight

variable {Ω : Set ℂ} {φ : ℂ → ℝ} {μ : Measure ℂ} {a : ℂ} {R : ℝ}

/-- The difference between a weight and the normalized logarithmic potential of its finite measure
is weakly harmonic. -/
private theorem integral_laplacian_smul_sub_logPotential {B : Set ℂ} {ν : Measure ℂ}
    [IsFiniteMeasure ν] (h : IsSubharmonicWeight B φ ν) (hBo : IsOpen B)
    (hB : Bornology.IsBounded B)
    (hνae : ∀ᵐ ζ ∂ν, ζ ∈ B) (hL : LocallyIntegrable (fun z ↦ ∫ ζ, Real.log ‖z - ζ‖ ∂ν)) (c : ℝ)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ B) :
    ∫ z, Δ χ z • (φ z - (2 * π)⁻¹ * ((∫ ζ, Real.log ‖z - ζ‖ ∂ν) - c)) = 0 := by
  set U : ℂ → ℝ := fun z ↦ (2 * π)⁻¹ * ((∫ ζ, Real.log ‖z - ζ‖ ∂ν) - c)
  have hU : LocallyIntegrable U := (hL.sub (locallyIntegrable_const c)).smul ((2 * π)⁻¹ : ℝ)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔ : Continuous (Δ χ) := hχ2.continuous_laplacian
  have hΔc : HasCompactSupport (Δ χ) := hc.laplacian
  have i1 : Integrable fun z ↦ φ z * Δ χ z :=
    (ContinuousOn.continuous_of_tsupport_subset (h.continuousOn.mul hΔ.continuousOn)
      hBo ((tsupport_mul_subset_right (f := φ)).trans
      ((TauCeti.tsupport_laplacian_subset χ).trans hs))).integrable_of_hasCompactSupport
      (hΔc.mul_left (f := φ))
  have i2 : Integrable fun z ↦ U z * Δ χ z := by
    simpa only [smul_eq_mul] using hU.integrable_smul_right_of_hasCompactSupport hΔ hΔc
  have i3 : Integrable fun z ↦ (∫ ζ, Real.log ‖z - ζ‖ ∂ν) * Δ χ z := by
    simpa only [smul_eq_mul] using hL.integrable_smul_right_of_hasCompactSupport hΔ hΔc
  have i4 : Integrable (Δ χ) := hΔ.integrable_of_hasCompactSupport hΔc
  have hUΔ : ∫ z, U z * Δ χ z = ∫ z, χ z ∂ν := by
    have e : (fun z ↦ U z * Δ χ z) = fun z ↦
        (2 * π)⁻¹ * ((∫ ζ, Real.log ‖z - ζ‖ ∂ν) * Δ χ z - c * Δ χ z) := by
      funext z; simp only [U]; ring
    rw [e, integral_const_mul, integral_sub i3 (i4.const_mul c), integral_const_mul,
      TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hχ2 hc,
      integral_integral_log_norm_sub_mul_laplacian ν hB hνae hχ2 hc,
      mul_zero, sub_zero, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  simp_rw [smul_eq_mul, mul_comm (Δ χ _), sub_mul]
  rw [integral_sub i1 i2, h.integral_mul_laplacian χ hχ hc hs, hUΔ, sub_self]

/-- **Riesz decomposition** on a disc of finite mass: up to a harmonic function, a weight is the
logarithmic potential `(2π)⁻¹ ∫ log (‖z - ζ‖ / (2R)) dμ(ζ) ≤ 0` of its measure on the disc. -/
theorem exists_harmonicOnNhd_sub_ae_eq (h : IsSubharmonicWeight Ω φ μ) (hsub : ball a R ⊆ Ω)
    (hμ : μ (ball a R) ≠ ∞) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H (ball a R) ∧ ∀ᵐ z ∂volume.restrict (ball a R),
      φ z - H z = (2 * π)⁻¹ * ∫ ζ in ball a R, Real.log (‖z - ζ‖ / (2 * R)) ∂μ := by
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun z hz ↦ ?_, by simp [ball_eq_empty.2 hR]⟩
    simp [ball_eq_empty.2 hR] at hz
  set ν := μ.restrict (ball a R)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hμ
  have hνae : ∀ᵐ ζ ∂ν, ζ ∈ ball a R := ae_restrict_mem measurableSet_ball
  have h' := h.mono isOpen_ball hsub
  have hmom : Integrable (fun ζ : ℂ ↦ Real.posLog ‖ζ‖) ν := by
    refine .of_bound (Real.continuous_posLog.comp continuous_norm).aestronglyMeasurable
      (Real.posLog (‖a‖ + R)) (hνae.mono fun ζ hζ ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    refine Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg ζ)) ?_
    rw [mem_ball, dist_eq_norm] at hζ
    linarith [norm_le_norm_add_norm_sub' ζ a]
  set c := ν.real univ * Real.log (2 * R)
  set U : ℂ → ℝ := fun z ↦ (2 * π)⁻¹ * ((∫ ζ, Real.log ‖z - ζ‖ ∂ν) - c)
  have hL : LocallyIntegrable (fun z ↦ ∫ ζ, Real.log ‖z - ζ‖ ∂ν) :=
    (ν.locallyIntegrable_logarithmicPotential hmom).congr
      (Eventually.of_forall ν.logarithmicPotential_def)
  have hU : LocallyIntegrable U := (hL.sub (locallyIntegrable_const c)).smul ((2 * π)⁻¹ : ℝ)
  have hf : LocallyIntegrableOn (fun z ↦ φ z - U z) (ball a R) :=
    (h'.continuousOn.locallyIntegrableOn measurableSet_ball).sub (hU.locallyIntegrableOn _)
  obtain ⟨H, hH, hae⟩ := exists_harmonicOnNhd_ae_eq_of_integral_laplacian_smul_eq_zero
    (μ := volume) isOpen_ball hf fun χ hχ hc hs ↦
      h'.integral_laplacian_smul_sub_logPotential isOpen_ball isBounded_ball hνae hL c hχ hc hs
  refine ⟨H, hH, ?_⟩
  have hatom : ∀ᵐ z ∂volume.restrict (ball a R), ν {z} = 0 := by
    have hc : {z : ℂ | 0 < ν {z}}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun z ↦ measurableSet_singleton z)
        fun _ _ h ↦ disjoint_singleton.2 h
    filter_upwards [ae_restrict_of_ae (hc.ae_notMem volume)] with z hz
    simpa using hz
  filter_upwards [hae, hatom, ae_restrict_of_ae (ν.ae_integrable_logarithmicKernel hmom)]
    with z hz hz0 hzi
  rw [integral_log_norm_sub_div (by positivity) hz0 hzi]
  change _ = U z
  linarith

/-- On a disc of finite mass a weight lies below the real part of a holomorphic function, which
differs from it by the logarithmic potential of the measure. -/
private theorem exists_differentiableOn_potential (h : IsSubharmonicWeight Ω φ μ)
    (hsub : ball a R ⊆ Ω) (hμ : μ (ball a R) ≠ ∞) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a R) ∧ (∀ z ∈ ball a R, φ z ≤ (g z).re) ∧
      ∀ᵐ z ∂volume.restrict (ball a R),
        φ z - (g z).re = (2 * π)⁻¹ * ∫ ζ in ball a R, Real.log (‖z - ζ‖ / (2 * R)) ∂μ := by
  obtain ⟨H, hH, hae⟩ := h.exists_harmonicOnNhd_sub_ae_eq hsub hμ
  obtain ⟨g, hg, hgH⟩ := hH.exists_analyticOnNhd_ball_re_eq
  have hae' : ∀ᵐ z ∂volume.restrict (ball a R),
      φ z - (g z).re = (2 * π)⁻¹ * ∫ ζ in ball a R, Real.log (‖z - ζ‖ / (2 * R)) ∂μ := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz hzb
    rwa [show (g z).re = H z from hgH hzb]
  refine ⟨g, hg.differentiableOn, fun z hz ↦ ?_, hae'⟩
  have hcont : ContinuousOn (fun z ↦ φ z - (g z).re) (ball a R) :=
    (h.continuousOn.mono hsub).sub (Complex.continuous_re.comp_continuousOn hg.continuousOn)
  have hmin : (fun z ↦ min (φ z - (g z).re) 0) =ᵐ[volume.restrict (ball a R)]
      fun z ↦ φ z - (g z).re := by
    filter_upwards [hae', ae_restrict_mem measurableSet_ball] with w hw hwb
    refine min_eq_left (hw ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    exact log_norm_sub_div_nonpos hwb hζ
  have := Measure.eqOn_open_of_ae_eq hmin isOpen_ball
    (hcont.inf continuousOn_const) hcont hz
  exact sub_nonpos.1 (min_eq_left_iff.1 this)

/-- On a disc of finite mass a weight lies below the real part of a holomorphic function. -/
theorem exists_differentiableOn_le_re (h : IsSubharmonicWeight Ω φ μ) (hsub : ball a R ⊆ Ω)
    (hμ : μ (ball a R) ≠ ∞) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a R) ∧ ∀ z ∈ ball a R, φ z ≤ (g z).re := by
  obtain ⟨g, hg, hle, -⟩ := h.exists_differentiableOn_potential hsub hμ
  exact ⟨g, hg, hle⟩

/-- If the local logarithmic potential is finite at the centre of the disc, the disc has finite
mass: at `z = a` the kernel is at least `log 2` off the centre. -/
private theorem measure_ball_ne_top_of_potential_le (h : IsSubharmonicWeight Ω φ μ)
    (hsub : ball a R ⊆ Ω) {A : ℝ}
    (hpot : ∀ z ∈ ball a R,
      ∫⁻ ζ in ball a R, ENNReal.ofReal (Real.log (2 * R / ‖z - ζ‖)) ∂μ ≤ ENNReal.ofReal A) :
    μ (ball a R) ≠ ∞ := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have ha : a ∈ ball a R := mem_ball_self hR
  have h0 : μ {a} < ∞ := h.measure_lt_top _ (singleton_subset_iff.2 (hsub ha)) isCompact_singleton
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ENNReal.ofReal (Real.log 2) * μ (ball a R \ {a}) ≤ ENNReal.ofReal A := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton a))
      fun ζ hζ ↦ ?_).trans ((lintegral_mono_set sdiff_subset).trans (hpot a ha))
    have hn : 0 < ‖a - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ hζ.2 e.symm)
    have hl : ‖a - ζ‖ < R := by rw [← dist_eq_norm, dist_comm]; exact hζ.1
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log two_pos ?_)
    rw [le_div_iff₀ hn]
    linarith
  have h3 : μ (ball a R \ {a}) < ∞ := ENNReal.lt_top_of_mul_ne_top_right
    (h1.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.2 h2).ne'
  refine ((measure_mono (?_ : ball a R ⊆ (ball a R \ {a}) ∪ {a})).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h3, h0⟩))).ne
  rw [sdiff_union_self]
  exact subset_union_left

/-- **Local holomorphic approximation** of a weight: if the local logarithmic potential of its
measure is at most `A` on the disc, the weight is the real part of a holomorphic function up to
an error `A / (2π)`. -/
theorem exists_differentiableOn_re_approx (h : IsSubharmonicWeight Ω φ μ) (hsub : ball a R ⊆ Ω)
    {A : ℝ} (hA : 0 ≤ A)
    (hpot : ∀ z ∈ ball a R,
      ∫⁻ ζ in ball a R, ENNReal.ofReal (Real.log (2 * R / ‖z - ζ‖)) ∂μ ≤ ENNReal.ofReal A) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a R) ∧
      ∀ z ∈ ball a R, (g z).re - A / (2 * π) ≤ φ z ∧ φ z ≤ (g z).re := by
  obtain ⟨g, hg, hle, hae⟩ := h.exists_differentiableOn_potential hsub
    (h.measure_ball_ne_top_of_potential_le hsub hpot)
  refine ⟨g, hg, fun z hz ↦ ⟨?_, hle z hz⟩⟩
  have hcont : ContinuousOn (fun z ↦ φ z - (g z).re) (ball a R) :=
    (h.continuousOn.mono hsub).sub (Complex.continuous_re.comp_continuousOn hg.continuousOn)
  have hmax : (fun z ↦ max (φ z - (g z).re) (-(A / (2 * π)))) =ᵐ[volume.restrict (ball a R)]
      fun z ↦ φ z - (g z).re := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with w hw hwb
    rw [hw]
    exact max_eq_left (neg_div_le_potential hA hwb (hpot w hwb))
  have := Measure.eqOn_open_of_ae_eq hmax isOpen_ball
    (hcont.sup continuousOn_const) hcont hz
  have := max_eq_left_iff.1 this
  linarith

end IsSubharmonicWeight

/-! ### Measures with bounded density -/

variable {Ω : Set ℂ} {φ : ℂ → ℝ} {μ : Measure ℂ} {a : ℂ} {R : ℝ} {M : ℝ≥0}

private theorem measure_ball_ne_top_of_le_smul (hM : μ.restrict (ball a R) ≤ M • volume) :
    μ (ball a R) ≠ ∞ := by
  have h := hM (ball a R)
  rw [Measure.restrict_apply_self] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne) h

private theorem restrict_ball_le_smul_restrict (hM : μ.restrict (ball a R) ≤ M • volume) :
    μ.restrict (ball a R) ≤ M • volume.restrict (ball a R) := by
  have h := Measure.restrict_mono (subset_refl (ball a R)) hM
  rwa [Measure.restrict_restrict_of_subset subset_rfl, Measure.restrict_smul] at h

/-- The local logarithmic potential of a measure with density at most `M` on a disc of radius `R`
is at most `2 π M R²`. -/
theorem setLIntegral_ball_log_div_norm_sub_le_of_le_smul (hM : μ.restrict (ball a R) ≤ M • volume)
    {z : ℂ} (hz : z ∈ ball a R) :
    ∫⁻ ζ in ball a R, ENNReal.ofReal (Real.log (2 * R / ‖z - ζ‖)) ∂μ ≤
      ENNReal.ofReal (2 * π * (M * R ^ 2)) := by
  refine (lintegral_mono' (restrict_ball_le_smul_restrict hM) le_rfl).trans ?_
  rw [lintegral_smul_measure]
  refine (mul_le_mul_right (setLIntegral_ball_log_div_norm_sub_le hz) _).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul M.coe_nonneg]
  congr 1
  ring

/-- `|log x - log y| ≤ d (x⁻¹ + y⁻¹)` for positive `x`, `y` with `|x - y| ≤ d`. -/
private theorem abs_log_sub_log_le {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : |x - y| ≤ d) :
    |Real.log x - Real.log y| ≤ d * (x⁻¹ + y⁻¹) := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → |x - y| ≤ d → Real.log x - Real.log y ≤ d * y⁻¹ := by
    intro x y hx hy h
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [show x / y - 1 = (x - y) * y⁻¹ by field_simp]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (inv_nonneg.2 hy.le)
  have hd : 0 ≤ d := (abs_nonneg _).trans hxy
  have hx' : 0 ≤ d * x⁻¹ := mul_nonneg hd (inv_nonneg.2 hx.le)
  have hy' : 0 ≤ d * y⁻¹ := mul_nonneg hd (inv_nonneg.2 hy.le)
  rw [abs_sub_le_iff, mul_add]
  exact ⟨(key x y hx hy hxy).trans (le_add_of_nonneg_left hx'),
    (key y x hy hx (abs_sub_comm x y ▸ hxy)).trans (le_add_of_nonneg_right hy')⟩

/-- The logarithmic potential of a measure with density at most `M` on a disc is Lipschitz
there. -/
private theorem abs_integral_log_norm_sub_sub_le (hM : μ.restrict (ball a R) ≤ M • volume)
    {z w : ℂ} (hz : z ∈ ball a R) (hw : w ∈ ball a R) :
    Integrable (fun ζ ↦ Real.log ‖z - ζ‖) (μ.restrict (ball a R)) ∧
      |(∫ ζ in ball a R, Real.log ‖z - ζ‖ ∂μ) - ∫ ζ in ball a R, Real.log ‖w - ζ‖ ∂μ| ≤
        8 * π * R * M * ‖z - w‖ := by
  have hle := restrict_ball_le_smul_restrict hM
  have : 0 < R := pos_of_mem_ball hz
  have hlog : ∀ u : ℂ, Integrable (fun ζ ↦ Real.log ‖u - ζ‖) (μ.restrict (ball a R)) := fun u ↦
    ((((TauCeti.locallyIntegrable_log_norm_sub u).integrableOn_isCompact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall).smul_measure
      (c := (M : ℝ≥0∞)) ENNReal.coe_ne_top).mono_measure hle
  have hinv : ∀ u : ℂ, IntegrableOn (fun ζ ↦ ‖ζ - u‖⁻¹) (closedBall a R) := fun u ↦ by
    unfold IntegrableOn
    simpa only [norm_inv, norm_sub_rev u] using
      ((Complex.locallyIntegrable_sub_inv u).integrableOn_isCompact (isCompact_closedBall a R)).norm
  have hinv' : ∀ u : ℂ, IntegrableOn (fun ζ ↦ ‖ζ - u‖⁻¹) (ball a R) := fun u ↦
    (hinv u).mono_set ball_subset_closedBall
  refine ⟨hlog z, ?_⟩
  set B : ℂ → ℝ := fun ζ ↦ ‖z - w‖ * (‖ζ - z‖⁻¹ + ‖ζ - w‖⁻¹)
  have hB : IntegrableOn B (ball a R) := ((hinv' z).add (hinv' w)).const_mul _
  have hBμ : Integrable B (μ.restrict (ball a R)) :=
    (hB.smul_measure (c := (M : ℝ≥0∞)) ENNReal.coe_ne_top).mono_measure hle
  have hB0 : ∀ ζ, 0 ≤ B ζ := fun ζ ↦ by positivity
  have hpt : ∀ᵐ ζ ∂μ.restrict (ball a R), ‖Real.log ‖z - ζ‖ - Real.log ‖w - ζ‖‖ ≤ B ζ := by
    have hne : ∀ u : ℂ, ∀ᵐ ζ ∂μ.restrict (ball a R), ζ ≠ u := fun u ↦
      (Measure.absolutelyContinuous_of_le_smul hle).ae_le
        (ae_restrict_of_ae (Measure.ae_ne volume u))
    filter_upwards [hne z, hne w] with ζ h1 h2
    have hxy : |‖z - ζ‖ - ‖w - ζ‖| ≤ ‖z - w‖ := by
      simpa using abs_norm_sub_norm_le (z - ζ) (w - ζ)
    simp only [B, norm_sub_rev ζ, Real.norm_eq_abs]
    exact abs_log_sub_log_le (norm_pos_iff.2 (sub_ne_zero.2 h1.symm))
      (norm_pos_iff.2 (sub_ne_zero.2 h2.symm)) hxy
  have hI : ∫ ζ in ball a R, B ζ ≤ ‖z - w‖ * (8 * π * R) := by
    rw [integral_const_mul, integral_add (hinv' z) (hinv' w)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have : ∀ u ∈ ball a R, ∫ ζ in ball a R, ‖ζ - u‖⁻¹ ≤ 4 * π * R := fun u hu ↦
      (setIntegral_mono_set (hinv u) (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall ball_subset_closedBall)).trans
        (TauCeti.integral_norm_sub_inv_closedBall_le (ball_subset_closedBall hu))
    linarith [this z hz, this w hw]
  rw [← integral_sub (hlog z) (hlog w), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hBμ hpt).trans ?_
  refine (integral_mono_measure hle (Eventually.of_forall hB0)
    (hB.smul_measure (c := (M : ℝ≥0∞)) ENNReal.coe_ne_top)).trans ?_
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hI M.coe_nonneg).trans_eq (by ring)

namespace IsSubharmonicWeight

/-- **Local holomorphic approximation** of a weight with `Δφ ≤ M` on the disc `ball a R`: there is
a holomorphic `g` with `Re g - M R² ≤ φ ≤ Re g` and `φ - Re g` is `4 M R`-Lipschitz. -/
theorem exists_differentiableOn_re_approx_of_le_smul (h : IsSubharmonicWeight Ω φ μ)
    (hsub : ball a R ⊆ Ω) (hM : μ.restrict (ball a R) ≤ M • volume) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a R) ∧
      (∀ z ∈ ball a R, (g z).re - M * R ^ 2 ≤ φ z ∧ φ z ≤ (g z).re) ∧
      LipschitzOnWith (4 * M * R.toNNReal) (fun z ↦ φ z - (g z).re) (ball a R) := by
  have hμ := measure_ball_ne_top_of_le_smul hM
  have : IsFiniteMeasure (μ.restrict (ball a R)) := isFiniteMeasure_restrict.2 hμ
  obtain ⟨g, hg, hle, hae⟩ := h.exists_differentiableOn_potential hsub hμ
  set U : ℂ → ℝ := fun z ↦
    (2 * π)⁻¹ * ∫ ζ in ball a R, Real.log (‖z - ζ‖ / (2 * R)) ∂μ with hU
  -- the potential is Lipschitz, so the decomposition holds everywhere
  have hUL : LipschitzOnWith (4 * M * R.toNNReal) U (ball a R) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
    have hR : 0 < R := pos_of_mem_ball hz
    have key : ∀ u ∈ ball a R, U u = (2 * π)⁻¹ * ((∫ ζ in ball a R, Real.log ‖u - ζ‖ ∂μ) -
        (μ.restrict (ball a R)).real univ * Real.log (2 * R)) := fun u hu ↦ by
      have h0 : μ.restrict (ball a R) {u} = 0 := le_antisymm ((hM {u}).trans (by simp)) zero_le
      simp only [hU]
      rw [integral_log_norm_sub_div (by positivity) h0
        (abs_integral_log_norm_sub_sub_le hM hu hu).1]
    have h1 := (abs_integral_log_norm_sub_sub_le hM hz hw).2
    rw [Real.dist_eq, dist_eq_norm, key z hz, key w hw, ← mul_sub, sub_sub_sub_cancel_right,
      abs_mul, abs_of_pos (inv_pos.2 Real.two_pi_pos)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal R hR.le, NNReal.coe_ofNat]
    field_simp
    ring
  have heq : EqOn (fun z ↦ φ z - (g z).re) U (ball a R) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hae isOpen_ball
      ((h.continuousOn.mono hsub).sub (Complex.continuous_re.comp_continuousOn hg.continuousOn))
      hUL.continuousOn
  refine ⟨g, hg, fun z hz ↦ ⟨?_, hle z hz⟩, fun z hz w hw ↦ ?_⟩
  · have hlow := neg_div_le_potential (A := 2 * π * (M * R ^ 2)) (by positivity) hz
      (setLIntegral_ball_log_div_norm_sub_le_of_le_smul hM hz)
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at hlow
    have : φ z - (g z).re = U z := heq hz
    change _ ≤ U z at hlow
    linarith
  · rw [heq hz, heq hw]
    exact hUL hz hw

end IsSubharmonicWeight

end AnalysisToolkit
