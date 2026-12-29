/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Pointwise

/-!
# Dependence of the Bergman norms of the disc on the weight

## Main results

* for `α > -1`, `∫ |f|^q dA_α` is the integral over `x ∈ (0, 1)` of the mean of `|f|^q` on the
  circle of radius `√(1 - x^{1/(α+1)})`;
* hence `‖f‖_{p,α}` decreases in `α > -1`: `A^p_α ⊆ A^p_β` for `α ≤ β`, with a contraction.

**Provenance.** `ContractiveBergman/OneVar.lean` of MR3885157 (same author, Apache-2.0); the
radius is the one used there, and the proof uses the monotonicity of the circle means.
-/

public section

open MeasureTheory Metric Set Filter AddCircle
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {α β q : ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ}

/-- `∫ |f|^q dA_α`, `α > -1`, as an integral over `x ∈ (0, 1)` of the means of `|f|^q` on the
circles of radius `√(1 - x^{1/(α+1)})`. -/
theorem lintegral_eNorm_rpow_bergmanMeasure_eq_lintegral_radius (hα : -1 < α) (q : ℝ)
    (hf : ContinuousOn f (ball 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ q ∂bergmanMeasure α =
      ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ t : UnitAddCircle,
        ‖f (√(1 - x ^ (α + 1)⁻¹) * toCircle t)‖ₑ ^ q ∂haarAddCircle := by
  have ha : 0 < α + 1 := by linarith
  have hsq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < 1 - r ^ 2 :=
    sub_pos.2 (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
  have hinv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      √(1 - ((1 - r ^ 2) ^ (α + 1)) ^ (α + 1)⁻¹) = r := by
    rw [Real.rpow_rpow_inv (hsq r hr).le ha.ne', sub_sub_cancel, Real.sqrt_sq hr.1.le]
  have himage : (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1)) '' Ioo 0 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Real.rpow_pos_of_pos (hsq r hr) _,
        Real.rpow_lt_one (hsq r hr).le (by nlinarith [hr.1]) ha⟩
    · intro hx
      have h1 : x ^ (α + 1)⁻¹ < 1 := Real.rpow_lt_one hx.1.le hx.2 (inv_pos.2 ha)
      have h2 : 0 < x ^ (α + 1)⁻¹ := Real.rpow_pos_of_pos hx.1 _
      refine ⟨√(1 - x ^ (α + 1)⁻¹), ⟨Real.sqrt_pos.2 (by linarith),
        (Real.sqrt_lt' one_pos).2 (by linarith)⟩, ?_⟩
      dsimp only
      rw [Real.sq_sqrt (by linarith), sub_sub_cancel, Real.rpow_inv_rpow hx.1.le ha.ne']
  have hderiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1))
        (-(2 * r) * (α + 1) * (1 - r ^ 2) ^ α) (Ioo 0 1) r := by
    have h := ((hasDerivAt_pow 2 r).const_sub 1).rpow_const (p := α + 1) (.inl (hsq r hr).ne')
    rw [add_sub_cancel_right] at h
    exact (h.congr_deriv (by simp)).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1)) (Ioo 0 1) := fun r hr s hs h ↦ by
    have h' := congrArg (fun x : ℝ ↦ √(1 - x ^ (α + 1)⁻¹)) h
    dsimp only at h'
    rwa [hinv r hr, hinv s hs] at h'
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    fun x ↦ ∫⁻ t : UnitAddCircle,
      ‖f (√(1 - x ^ (α + 1)⁻¹) * toCircle t)‖ₑ ^ q ∂haarAddCircle
  rw [himage] at h
  rw [h, lintegral_eNorm_rpow_bergmanMeasure α q hf]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h0 : 0 ≤ 2 * (α + 1) * r * (1 - r ^ 2) ^ α :=
    mul_nonneg (mul_nonneg (by linarith) hr.1.le) (Real.rpow_nonneg (hsq r hr).le _)
  simp only [hinv r hr, neg_mul, abs_neg, mul_right_comm (2 : ℝ) r]
  rw [abs_of_nonneg h0]

private theorem bergmanNorm_le_of_le_of_lt_top (hα : -1 < α) (hαβ : α ≤ β) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm p β f ≤ bergmanNorm p α f := by
  have hq := ENNReal.toReal_pos hp0 hp
  have hm (γ : ℝ) : AEStronglyMeasurable f (bergmanMeasure γ) :=
    aestronglyMeasurable_bergmanMeasure γ hf.continuousOn
  rw [← ENNReal.rpow_le_rpow_iff hq, bergmanNorm_rpow_eq_lintegral hp0 hp (hm β),
    bergmanNorm_rpow_eq_lintegral hp0 hp (hm α),
    lintegral_eNorm_rpow_bergmanMeasure_eq_lintegral_radius (hα.trans_le hαβ) _ hf.continuousOn,
    lintegral_eNorm_rpow_bergmanMeasure_eq_lintegral_radius hα _ hf.continuousOn]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
  have ha : 0 < α + 1 := by linarith
  have hb : 0 < β + 1 := by linarith
  have hmem (γ : ℝ) (_ : 0 < γ + 1) : √(1 - x ^ (γ + 1)⁻¹) ∈ Ico (0 : ℝ) 1 := by
    have := Real.rpow_pos_of_pos hx.1 (γ + 1)⁻¹
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 (by linarith)⟩
  refine monotoneOn_lintegral_eNorm_rpow_circle hq hf (hmem β hb) (hmem α ha)
    (Real.sqrt_le_sqrt (sub_le_sub_left ?_ _))
  exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by gcongr)

/-- **The Bergman norms decrease with the weight**: `α ↦ ‖f‖_{p,α}` is antitone on `(-1, ∞)`, for
every `p` and every `f` holomorphic in the disc. -/
theorem antitoneOn_bergmanNorm (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    AntitoneOn (fun α ↦ bergmanNorm p α f) (Ioi (-1)) := by
  intro α (hα : -1 < α) β (hβ : -1 < β) hαβ
  dsimp only
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [bergmanNorm_exponent_zero hf.continuousOn, le_refl]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bergmanNorm_top hα hf.continuousOn, bergmanNorm_top hβ hf.continuousOn]
  exact bergmanNorm_le_of_le_of_lt_top hα hαβ hp0 hp hf

end AnalysisToolkit
