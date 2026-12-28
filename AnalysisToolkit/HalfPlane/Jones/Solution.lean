/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.CauchyTransform
public import AnalysisToolkit.HalfPlane.Jones.Estimates

/-!
# Jones's formula solves `∂̄u = θρ` in the upper half-plane

For fixed `ζ` with `Im ζ > 0`, Jones's kernel is `H(z)/(π (z - ζ))` with `H` holomorphic in the
upper half-plane and `H ζ = 1`, so it is a fundamental solution of `∂̄` at `ζ` (Pompeiu's formula);
Fubini's theorem then gives the weak equation.

The equation with a measure as datum is stated as in `IsWeakDbarSol`, with the right-hand side
integrated against `ρ`: `u` is locally integrable and `∫ u ∂̄α = -∫ α θ dρ` for every smooth `α`
with compact support in the half-plane.

This is the solution of Jones for a Carleson measure as datum.  His formula for the interpolation
problem (values at points as data) is a different statement.

## Main results

* `locallyIntegrableOn_jonesDbarSol`, `integral_jonesDbarSol_mul_dbar`: `∂̄u = θρ` in the weak
  sense.
* `differentiableOn_jonesDbarSol`, `continuousOn_jonesDbarSol`: `u` is holomorphic off a closed set
  carrying `ρ`, and continuous up to the real line there.
* `exists_integral_mul_dbar_norm_le_of_isCarlesonWith`: for a Carleson measure as datum, a solution
  with `‖u‖ ≤ (8e/π) (1 + s)/(1 - s) K` on the strip `0 ≤ Im z ≤ s h`, `s < 1`.
* `exists_isWeakDbarSol_norm_le_of_isCarlesonWith`: the same for an integrable function as datum.

**Provenance.** `OrtegaCerdaSeip/Jones/Weak.lean` of MR2500512 (same author, Apache-2.0).  Changes:
support in `{h ≤ Im w}` for every `h > 0`; Pompeiu's formula is the one of the library; continuity
off the support is replaced by holomorphy; the statement for a density is new.
-/

public noncomputable section

open MeasureTheory Metric Set Complex TauCeti
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

variable {ρ : Measure ℂ} [IsFiniteMeasure ρ] {h : ℝ} {θ : ℂ → ℂ}

/-- For `Im ζ > 0` and `α` a test function supported in the upper half-plane:
`∫ K(z, ζ) ∂̄α(z) dm z = -α ζ`. -/
private theorem integral_kernel_mul_dbar (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im) {ζ : ℂ} (hζ : 0 < ζ.im)
    {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαc : HasCompactSupport α)
    (hαs : tsupport α ⊆ upperHalfPlaneSet) :
    ∫ z, jonesDbarKernel ρ z ζ * dbar α z = -α ζ := by
  set H : ℂ → ℂ := fun z ↦
    2 * I * (ζ.im : ℂ) * Complex.exp (jonesDbarExponent ρ z ζ) / (z - conj ζ) with hH
  have hHd : DifferentiableOn ℂ H upperHalfPlaneSet :=
    (((differentiableOn_jonesDbarExponent h0 (by simpa using hζ)).mono
      (by rw [neg_zero])).cexp.const_mul _).div (by fun_prop)
      fun z hz ↦ sub_conj_ne_zero_of_im_add_pos (add_pos hz hζ)
  have hH1 : H ζ = 1 := by
    have h1 : jonesDbarExponent ρ ζ ζ = 0 := by simp [jonesDbarExponent]
    have : (ζ.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hζ.ne'
    simp only [hH, h1, Complex.exp_zero, Complex.sub_conj]
    push_cast
    field_simp
  have key := cauchyTransform_mul_dbar isOpen_upperHalfPlaneSet hHd
    (hα.of_le (by exact_mod_cast le_top)) hαc hαs ζ
  rw [hH1, one_mul, cauchyTransform_apply] at key
  rw [← key, ← integral_smul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hk : jonesDbarKernel ρ z ζ = -((Real.pi : ℂ)⁻¹ * ((ζ - z)⁻¹ * H z)) := by
    rw [show ζ - z = -(z - ζ) by ring, inv_neg]
    simp only [jonesDbarKernel, hH, div_eq_mul_inv, mul_inv]
    ring
  simp only [hk, smul_eq_mul]
  ring

/-- `∫_Q |K(z, ζ) θ ζ| dm z ≤ C (2π + |Q|)` for `Q` in the closed upper half-plane. -/
private theorem setLIntegral_kernel_le (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {Q : Set ℂ}
    (hQm : MeasurableSet Q) (hQ : ∀ z ∈ Q, 0 ≤ z.im) {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    (hθζ : ‖θ ζ‖ ≤ 1) :
    ∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ ≤
      ENNReal.ofReal (2 / Real.pi * Real.exp (ρ.real univ / (2 * h))) *
        (ENNReal.ofReal (2 * Real.pi) + volume Q) := by
  set C := 2 / Real.pi * Real.exp (ρ.real univ / (2 * h))
  have hC : 0 ≤ C := by positivity
  calc ∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ
      ≤ ∫⁻ z in Q, ENNReal.ofReal C * ‖(z - ζ)⁻¹‖ₑ := by
        refine setLIntegral_mono' hQm fun z hz ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC, norm_mul, norm_inv,
          ← div_eq_mul_inv]
        exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (norm_nonneg _) hθζ).trans
          (norm_jonesDbarKernel_le_div hh hρ (hQ z hz) hζ))
    _ = ENNReal.ofReal C * ∫⁻ z in Q, ‖(z - ζ)⁻¹‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact setLIntegral_enorm_sub_inv_le Q ζ

/-- `∫ ∫_Q |K(z, ζ) θ ζ| dm z dρ ζ < ∞` for `Q` of finite area in the closed upper half-plane. -/
private theorem lintegral_setLIntegral_kernel_lt_top (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) {Q : Set ℂ} (hQm : MeasurableSet Q) (hQ : ∀ z ∈ Q, 0 ≤ z.im)
    (hQv : volume Q < ∞) :
    ∫⁻ ζ, (∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ) ∂ρ < ∞ := by
  set B := ENNReal.ofReal (2 / Real.pi * Real.exp (ρ.real univ / (2 * h))) *
    (ENNReal.ofReal (2 * Real.pi) + volume Q)
  have hBt : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hQv⟩)
  calc ∫⁻ ζ, (∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ) ∂ρ
      ≤ ∫⁻ _, B ∂ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hρ, hθ] with ζ hζ hθζ
        exact setLIntegral_kernel_le hh hρ hQm hQ (hh.le.trans hζ) hθζ
    _ = B * ρ univ := lintegral_const _
    _ < ∞ := ENNReal.mul_lt_top hBt (measure_lt_top ρ univ)

private theorem measurable_kernel_mul (ρ : Measure ℂ) [SFinite ρ] (hθm : Measurable θ) :
    Measurable fun p : ℂ × ℂ ↦ jonesDbarKernel ρ p.1 p.2 * θ p.2 :=
  (measurable_jonesDbarKernel ρ).mul (hθm.comp measurable_snd)

/-- Jones's solution is locally integrable on the upper half-plane. -/
theorem locallyIntegrableOn_jonesDbarSol (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    (hθm : Measurable θ) (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) :
    LocallyIntegrableOn (jonesDbarSol ρ θ) upperHalfPlaneSet := by
  rw [locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed]
  intro Q hQs hQ
  have hmeas := measurable_kernel_mul ρ hθm
  refine ⟨(hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ)).aestronglyMeasurable, ?_⟩
  calc ∫⁻ z in Q, ‖jonesDbarSol ρ θ z‖ₑ
      ≤ ∫⁻ z in Q, ∫⁻ ζ, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ ∂ρ :=
        lintegral_mono fun z ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ζ, (∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ) ∂ρ :=
        lintegral_lintegral_swap hmeas.eNorm.aemeasurable
    _ < ∞ := lintegral_setLIntegral_kernel_lt_top hh hρ hθ hQ.isClosed.measurableSet
        (fun z hz ↦ (show 0 < z.im from hQs hz).le) hQ.measure_lt_top

/-- The integrand of the weak equation is integrable on `m × ρ`. -/
private theorem integrable_kernel_mul_dbar (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    (hθm : Measurable θ) (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ upperHalfPlaneSet) :
    Integrable (fun p : ℂ × ℂ ↦ jonesDbarKernel ρ p.1 p.2 * θ p.2 * dbar α p.1)
      (volume.prod ρ) := by
  have hdc : Continuous (dbar α) := continuous_dbar (hα.of_le (by exact_mod_cast le_top))
  obtain ⟨M, hM⟩ := hdc.bounded_above_of_compact_support (hasCompactSupport_dbar hαc)
  set Q := tsupport α
  have hQm : MeasurableSet Q := (isClosed_tsupport α).measurableSet
  have hmeas : Measurable fun p : ℂ × ℂ ↦ jonesDbarKernel ρ p.1 p.2 * θ p.2 * dbar α p.1 :=
    (measurable_kernel_mul ρ hθm).mul (hdc.measurable.comp measurable_fst)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hpt (z ζ : ℂ) : ‖jonesDbarKernel ρ z ζ * θ ζ * dbar α z‖ₑ ≤
      Q.indicator (fun z ↦ ENNReal.ofReal M * ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ) z := by
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz, eNorm_mul, mul_comm, ← ofReal_norm (dbar α z)]
      gcongr
      exact hM z
    · rw [indicator_of_notMem hz,
        image_eq_zero_of_notMem_tsupport (fun h ↦ hz (tsupport_dbar_subset α h)), mul_zero,
        eNorm_zero]
  calc ∫⁻ p, ‖jonesDbarKernel ρ p.1 p.2 * θ p.2 * dbar α p.1‖ₑ ∂(volume.prod ρ)
      = ∫⁻ ζ, ∫⁻ z, ‖jonesDbarKernel ρ z ζ * θ ζ * dbar α z‖ₑ ∂volume ∂ρ :=
        lintegral_prod_symm _ hmeas.eNorm.aemeasurable
    _ ≤ ∫⁻ ζ, ENNReal.ofReal M * (∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ) ∂ρ := by
        refine lintegral_mono fun ζ ↦ (lintegral_mono fun z ↦ hpt z ζ).trans_eq ?_
        rw [lintegral_indicator hQm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal M * ∫⁻ ζ, (∫⁻ z in Q, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ) ∂ρ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_setLIntegral_kernel_lt_top hh hρ hθ hQm (fun z hz ↦ (hαs hz).le)
          hαc.isCompact.measure_lt_top)

/-- Jones's function `u = jonesDbarSol ρ θ` solves `∂̄u = θρ` in the upper half-plane:
`∫ u ∂̄α = -∫ α θ dρ` for every smooth `α` with compact support in it, if `ρ` is a finite measure
carried by `{h ≤ Im w}`, `h > 0`, and `θ` is measurable with `‖θ‖ ≤ 1`. -/
theorem integral_jonesDbarSol_mul_dbar (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    (hθm : Measurable θ) (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ upperHalfPlaneSet) :
    ∫ z, jonesDbarSol ρ θ z * dbar α z = -∫ z, α z * θ z ∂ρ := by
  have h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im := hρ.mono fun w hw ↦ hh.le.trans hw
  calc ∫ z, jonesDbarSol ρ θ z * dbar α z
      = ∫ z, ∫ ζ, jonesDbarKernel ρ z ζ * θ ζ * dbar α z ∂ρ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (integral_mul_const _ _).symm)
    _ = ∫ ζ, ∫ z, jonesDbarKernel ρ z ζ * θ ζ * dbar α z ∂volume ∂ρ :=
        integral_integral_swap (integrable_kernel_mul_dbar hh hρ hθm hθ hα hαc hαs)
    _ = ∫ ζ, -(α ζ * θ ζ) ∂ρ := by
        refine integral_congr_ae (hρ.mono fun ζ hζ ↦ ?_)
        calc ∫ z, jonesDbarKernel ρ z ζ * θ ζ * dbar α z
            = θ ζ * ∫ z, jonesDbarKernel ρ z ζ * dbar α z := by
              rw [← integral_const_mul]; congr 1; ext z; ring
          _ = -(α ζ * θ ζ) := by
              rw [integral_kernel_mul_dbar h0 (hh.trans_le hζ) hα hαc hαs]; ring
    _ = -∫ z, α z * θ z ∂ρ := integral_neg _

private theorem continuousAt_kernel (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) (hh : 0 < h) {ζ z₀ : ℂ}
    (hζ : 0 < ζ.im) (hz₀ : 0 ≤ z₀.im) (hne : z₀ ≠ ζ) :
    ContinuousAt (fun z ↦ jonesDbarKernel ρ z ζ) z₀ := by
  have hE : ContinuousAt (fun z ↦ jonesDbarExponent ρ z ζ) z₀ :=
    ((differentiableOn_jonesDbarExponent hρ (by linarith)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show -h < z₀.im by linarith))).continuousAt
  have hden : (z₀ - ζ) * (z₀ - conj ζ) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne)
    (sub_conj_ne_zero_of_im_add_pos (add_pos_of_nonneg_of_pos hz₀ hζ))
  have h2 : ContinuousAt (fun z : ℂ ↦ (ζ.im : ℂ) / ((z - ζ) * (z - conj ζ))) z₀ := by
    fun_prop (disch := exact hden)
  unfold jonesDbarKernel
  exact (continuousAt_const.mul h2).mul hE.cexp

/-- Jones's solution is continuous up to the real line, off a closed set carrying `ρ`. -/
theorem continuousOn_jonesDbarSol (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {L : Set ℂ}
    (hL : IsClosed L) (hρL : ∀ᵐ w ∂ρ, w ∈ L) (hθm : Measurable θ) (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) :
    ContinuousOn (jonesDbarSol ρ θ) ({z | 0 ≤ z.im} \ L) := by
  rintro z₀ ⟨hz₀, hz₀L⟩
  replace hz₀ : 0 ≤ z₀.im := hz₀
  obtain ⟨r, hr, hrL⟩ := Metric.isOpen_iff.1 hL.isOpen_compl z₀ hz₀L
  set C := 2 / Real.pi * Real.exp (ρ.real univ / (2 * h))
  have hC : 0 ≤ C := by positivity
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ C / (r / 2)) ?_ ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun z ↦
      ((measurable_kernel_mul ρ hθm).comp measurable_prodMk_left).aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ (half_pos hr)),
      self_mem_nhdsWithin] with z hz hzim
    filter_upwards [hρL, hρ, hθ] with ζ hζL hζh hθζ
    have hd : r / 2 ≤ ‖z - ζ‖ := by
      have h1 : r ≤ dist ζ z₀ := not_lt.1 fun h ↦ hrL (mem_ball.2 h) hζL
      have h2 := dist_triangle ζ z z₀
      rw [mem_ball] at hz
      rw [← dist_eq_norm, dist_comm]
      linarith
    rw [norm_mul]
    calc ‖jonesDbarKernel ρ z ζ‖ * ‖θ ζ‖ ≤ ‖jonesDbarKernel ρ z ζ‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hθζ
      _ ≤ C / ‖z - ζ‖ := norm_jonesDbarKernel_le_div hh hρ hzim.1 (hh.le.trans hζh)
      _ ≤ C / (r / 2) := div_le_div_of_nonneg_left hC (half_pos hr) hd
  · filter_upwards [hρL, hρ] with ζ hζL hζh
    have hne : z₀ ≠ ζ := fun h ↦ hz₀L (h ▸ hζL)
    exact ((continuousAt_kernel hρ hh (hh.trans_le hζh) hz₀ hne).mul
      continuousAt_const).continuousWithinAt

/-- Jones's solution is holomorphic in the upper half-plane off a closed set carrying `ρ`. -/
theorem differentiableOn_jonesDbarSol (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {L : Set ℂ}
    (hL : IsClosed L) (hρL : ∀ᵐ w ∂ρ, w ∈ L) (hθm : Measurable θ) (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) :
    DifferentiableOn ℂ (jonesDbarSol ρ θ) (upperHalfPlaneSet \ L) := by
  have hw : IsWeakDbarSol (upperHalfPlaneSet \ L) (jonesDbarSol ρ θ) 0 := by
    refine ⟨(locallyIntegrableOn_jonesDbarSol hh hρ hθm hθ).mono_set sdiff_subset,
      locallyIntegrableOn_zero, fun α hα hαc hαs ↦ ?_⟩
    rw [integral_jonesDbarSol_mul_dbar hh hρ hθm hθ hα hαc (hαs.trans sdiff_subset)]
    have h1 : ∫ z, α z * θ z ∂ρ = 0 := by
      refine integral_eq_zero_of_ae (hρL.mono fun w hw ↦ ?_)
      have hα0 : α w = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hαs h).2 hw
      simp [hα0]
    simp [h1]
  exact hw.differentiableOn (isOpen_upperHalfPlaneSet.sdiff hL)
    ((continuousOn_jonesDbarSol hh hρ hL hρL hθm hθ).mono
      (sdiff_subset_sdiff_left fun z (hz : 0 < z.im) ↦ hz.le))

/-- **Bounded solutions for a Carleson measure as datum**: there is `u`, locally integrable in the
upper half-plane, with `∫ u ∂̄α = -∫ α θ dρ` for every smooth `α` with compact support in it and
`‖u z‖ ≤ (8e/π) (1 + s)/(1 - s) K` for `0 ≤ Im z ≤ s h` and every `s < 1`, if `ρ` is a finite
measure carried by `{h ≤ Im w}`, `h > 0`, with `ρ (D(x, r)) ≤ K r` for `x ∈ ℝ` and `r ≥ h`, and `θ`
is measurable with `‖θ‖ ≤ 1`. -/
theorem exists_integral_mul_dbar_norm_le_of_isCarlesonWith (hh : 0 < h)
    (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {K : ℝ≥0}
    (hC : IsCarlesonWith (range ofReal) h ρ K) {θ : ℂ → ℂ} (hθm : Measurable θ)
    (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) :
    ∃ u : ℂ → ℂ, (LocallyIntegrableOn u upperHalfPlaneSet ∧
      ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ upperHalfPlaneSet →
        ∫ z, u z * dbar α z = -∫ z, α z * θ z ∂ρ) ∧
      ∀ s < 1, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ s * h →
        ‖u z‖ ≤ 8 * Real.exp 1 / Real.pi * ((1 + s) / (1 - s)) * K := by
  rcases eq_or_ne K 0 with rfl | hK0
  · have h0 : ρ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← iUnion_ball_nat (0 : ℂ)]
      refine measure_iUnion_null fun n ↦ ?_
      have := hC _ (mem_range_self 0) (n + h) (by positivity) (by simp)
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, ofReal_zero] at this
      exact measure_mono_null (ball_subset_ball (by linarith)) this
    refine ⟨0, ⟨locallyIntegrableOn_zero, fun α _ _ _ ↦ by simp [h0]⟩, fun s _ z _ _ ↦ by simp⟩
  have : 0 < K := pos_iff_ne_zero.2 hK0
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK0
  set c : ℝ≥0 := (4 * K)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hρ' : ∀ᵐ w ∂(c • ρ), h ≤ w.im := Measure.ae_smul_measure hρ c
  have hθ' : ∀ᵐ w ∂(c • ρ), ‖θ w‖ ≤ 1 := Measure.ae_smul_measure hθ c
  have hC' : IsCarlesonWith (range ofReal) h (c • ρ) (c * K) := hC.of_le_smul le_rfl
  refine ⟨fun z ↦ (c : ℂ)⁻¹ * jonesDbarSol (c • ρ) θ z,
    ⟨(locallyIntegrableOn_jonesDbarSol hh hρ' hθm hθ').smul (c : ℂ)⁻¹,
    fun α h1 h2 h3 ↦ ?_⟩, fun s hs z h0 h1 ↦ ?_⟩
  · simp only [mul_assoc, integral_const_mul]
    rw [integral_jonesDbarSol_mul_dbar hh hρ' hθm hθ' h1 h2 h3, integral_smul_nnreal_measure,
      NNReal.smul_def, real_smul, mul_neg]
    congr 1
    exact inv_mul_cancel_left₀ hcC _
  · have hb := norm_jonesDbarSol_le_of_isCarlesonWith hh hρ' hC' hθ' hs h0 h1
    have e1 : ‖(c : ℂ)⁻¹‖ = 4 * K := by simp [hc]
    have e2 : (4 : ℝ) * ((c * K : ℝ≥0) : ℝ) = 1 := by
      simp [hc]; field_simp
    rw [e2] at hb
    rw [norm_mul, e1]
    calc 4 * (K : ℝ) * ‖jonesDbarSol (c • ρ) θ z‖ ≤
          4 * K * (2 / Real.pi * ((1 + s) / (1 - s)) * Real.exp 1) := by gcongr
      _ = _ := by ring

/-- **Bounded solutions of `∂̄u = ν` for a Carleson datum.** If `ν` is integrable, vanishes a.e. on
`{Im w < h}`, `h > 0`, and `|ν| dm` has mass at most `K r` in `D(x, r)` for `x ∈ ℝ`, `r ≥ h`, then
`∂̄u = ν` has a weak solution in the upper half-plane with `‖u z‖ ≤ (8e/π) (1 + s)/(1 - s) K` for
`0 ≤ Im z ≤ s h` and every `s < 1`. -/
theorem exists_isWeakDbarSol_norm_le_of_isCarlesonWith {ν : ℂ → ℂ} (hh : 0 < h)
    (hν : Integrable ν) (hsupp : ∀ᵐ w : ℂ, w.im < h → ν w = 0) {K : ℝ≥0}
    (hC : IsCarlesonWith (range ofReal) h (volume.withDensity fun w ↦ ‖ν w‖ₑ) K) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol upperHalfPlaneSet u ν ∧
      ∀ s < 1, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ s * h →
        ‖u z‖ ≤ 8 * Real.exp 1 / Real.pi * ((1 + s) / (1 - s)) * K := by
  obtain ⟨g, hg, hνg⟩ := hν.aemeasurable
  have hρeq : (volume.withDensity fun w ↦ ‖ν w‖ₑ) = volume.withDensity fun w ↦ ‖g w‖ₑ :=
    withDensity_congr_ae (hνg.mono fun w hw ↦ by simp only [hw])
  set μ := volume.withDensity fun w ↦ ‖g w‖ₑ with hμ
  rw [hρeq] at hC
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity (hν.congr hνg).2.ne
  have hμh : ∀ᵐ w ∂μ, h ≤ w.im := by
    rw [hμ, ae_withDensity_iff hg.eNorm]
    filter_upwards [hsupp, hνg] with w h1 h2 h3
    refine not_lt.1 fun hlt ↦ h3 ?_
    rw [← h2, h1 hlt, eNorm_zero]
  set θ : ℂ → ℂ := fun w ↦ (‖g w‖ : ℂ)⁻¹ * g w with hθdef
  have hθm : Measurable θ := by fun_prop
  have hθ : ∀ᵐ w ∂μ, ‖θ w‖ ≤ 1 := Filter.Eventually.of_forall fun w ↦ by
    rw [hθdef, norm_mul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_le_one
  obtain ⟨u, hu, hb⟩ := exists_integral_mul_dbar_norm_le_of_isCarlesonWith hh hμh hC hθm hθ
  refine ⟨u, ⟨hu.1, hν.locallyIntegrable.locallyIntegrableOn _, fun α hα hαc hαs ↦ ?_⟩, hb⟩
  rw [hu.2 α hα hαc hαs, hμ, integral_withDensity_eq_integral_toReal_smul hg.eNorm
    (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  refine congrArg _ (integral_congr_ae (hνg.mono fun w hw ↦ ?_))
  have h1 : (‖g w‖ : ℂ) * θ w = g w := by
    rcases eq_or_ne (g w) 0 with h0 | h0
    · simp [θ, h0]
    · simp only [θ]
      rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]
  simp only [toReal_eNorm, real_smul, hw]
  rw [mul_left_comm, h1, mul_comm]

end AnalysisToolkit
