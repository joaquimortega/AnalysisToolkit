/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth cut-off functions with bounds of the derivatives

Cut-offs on real inner product spaces whose first and second derivatives are bounded by constants
that depend only on the function `Real.smoothTransition` of Mathlib: they do not depend on the
space, its dimension, the centre or the radii.

## Main definitions and results

* `smoothCutoff a b`: the smooth nonincreasing function on `ℝ` that is `1` on `(-∞, a]` and `0` on
  `[b, ∞)`, for `a < b`.
* `exists_abs_deriv_smoothCutoff_le`: the first two derivatives of `smoothCutoff a b` are bounded
  by `C / (b - a)` and `C / (b - a)²`.
* `exists_contDiff_cutoff_closedBall`: for `r < R` a smooth `χ` with values in `[0, 1]`, equal
  to `1` on the closed ball of radius `r`, supported in that of radius `R`, with
  `‖∇χ‖ ≤ C / (R - r)`, `‖∇²χ‖ ≤ C / (R - r)²` and `‖∇χ‖² ≤ C χ / (R - r)²`.
* `exists_contDiff_cutoff_seq`: cut-offs `χₖ` equal to `1` on the ball of radius `k + 1` and
  supported in that of radius `2 (k + 1)`, with `‖∇χₖ‖ ≤ C / (k + 1)`.

Tau Ceti has cut-offs with the first two bounds, with a constant for each space
(`TauCeti.exists_forall_contDiff_cutoff_closedBall`). New here: one constant for all spaces, no
completeness, and the bound `‖∇χ‖² ≤ C χ / (R - r)²`.

**Provenance.** Cut-offs of this kind are used in the formalizations of MR3459956, MR2538941 and
MR2217685 (among others), each for its own space and with fewer bounds. `smoothCutoff` was in
`AnalysisToolkit.Weights.AveragingKernel` (from MR1949832), which imports this module.
-/

public section

open Filter Metric Set
open scoped Topology ContDiff

namespace AnalysisToolkit

/-! ### The cut-off on the line -/

@[expose] public section Definitions

/-- The smooth cut-off in the variable `t = |z|²`: `1` on `(-∞, a]`, `0` on `[b, ∞)`,
nonincreasing (for `a < b`). It is a function on `ℝ`, to be composed with `|z|²`. -/
noncomputable def smoothCutoff (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))

end Definitions

variable {a b : ℝ}

/-- The cut-off is smooth. -/
theorem contDiff_smoothCutoff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoff a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- The cut-off is `1` on `(-∞, a]`. -/
theorem smoothCutoff_of_le (hab : a < b) {t : ℝ} (ht : t ≤ a) : smoothCutoff a b t = 1 := by
  rw [smoothCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith)), sub_zero]

/-- The cut-off is `0` on `[b, ∞)`. -/
theorem smoothCutoff_of_ge (hab : a < b) {t : ℝ} (ht : b ≤ t) : smoothCutoff a b t = 0 := by
  rw [smoothCutoff, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The cut-off takes values in `[0, 1]`. -/
theorem smoothCutoff_mem_Icc (a b t : ℝ) : smoothCutoff a b t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg ((t - a) / (b - a))
  have h2 := Real.smoothTransition.le_one ((t - a) / (b - a))
  exact ⟨by rw [smoothCutoff]; linarith, by rw [smoothCutoff]; linarith⟩

/-- Dilation of the cut-off: the squared radii `a`, `b` are multiplied by `ε ^ 2`. -/
theorem smoothCutoff_scale (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    smoothCutoff (ε ^ 2 * a) (ε ^ 2 * b) t = smoothCutoff a b (t / ε ^ 2) := by
  rw [smoothCutoff, smoothCutoff, ← mul_sub]
  congr 2
  field_simp

private theorem exists_abs_deriv_smoothTransition_le : ∃ M : ℝ, 0 ≤ M ∧
    (∀ t, |deriv Real.smoothTransition t| ≤ M) ∧
    ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ M := by
  obtain ⟨L₁, h₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, h₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  exact ⟨max L₁ L₂, ((norm_nonneg _).trans (h₁ 0)).trans (le_max_left _ _),
    fun t ↦ (h₁ t).trans (le_max_left _ _), fun t ↦ (h₂ t).trans (le_max_right _ _)⟩

private theorem deriv_smoothCutoff (a b : ℝ) :
    deriv (smoothCutoff a b) =
      fun t ↦ -(deriv Real.smoothTransition ((t - a) / (b - a)) / (b - a)) := by
  funext t
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((t - a) / (b - a))).hasDerivAt
  exact ((h.comp t (((hasDerivAt_id t).sub_const a).div_const (b - a))).const_sub 1).deriv.trans
    (by rw [mul_one_div])

private theorem deriv_deriv_smoothCutoff (a b : ℝ) :
    deriv (deriv (smoothCutoff a b)) =
      fun t ↦ -(deriv (deriv Real.smoothTransition) ((t - a) / (b - a)) / (b - a) ^ 2) := by
  rw [deriv_smoothCutoff]
  funext t
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2
  have h := (hd.differentiable (by simp) ((t - a) / (b - a))).hasDerivAt
  exact ((h.comp t (((hasDerivAt_id t).sub_const a).div_const (b - a))).div_const (b - a)).neg
    |>.deriv.trans (by rw [mul_one_div, div_div, ← sq])

/-- The first two derivatives of `smoothCutoff a b` are bounded by `C / (b - a)` and
`C / (b - a)²`, where the constant `C` does not depend on `a`, `b`. -/
theorem exists_abs_deriv_smoothCutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b t : ℝ, a < b →
    |deriv (smoothCutoff a b) t| ≤ C / (b - a) ∧
      |deriv (deriv (smoothCutoff a b)) t| ≤ C / (b - a) ^ 2 := by
  obtain ⟨M, hM, h₁, h₂⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M, hM, fun a b t hab ↦ ?_⟩
  have h : 0 < b - a := sub_pos.2 hab
  rw [deriv_deriv_smoothCutoff, deriv_smoothCutoff]
  simp only [abs_neg, abs_div, abs_pow, abs_of_pos h]
  exact ⟨by gcongr; exact h₁ _, by gcongr; exact h₂ _⟩

private theorem deriv_smoothCutoff_of_gt {a b t : ℝ} (hab : a < b) (ht : b < t) :
    deriv (smoothCutoff a b) t = 0 := by
  have : smoothCutoff a b =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (eventually_gt_nhds ht).mono fun s hs ↦ smoothCutoff_of_ge hab hs.le
  rw [this.deriv_eq, deriv_const]

private theorem deriv_deriv_smoothCutoff_of_gt {a b t : ℝ} (hab : a < b) (ht : b < t) :
    deriv (deriv (smoothCutoff a b)) t = 0 := by
  have : deriv (smoothCutoff a b) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (eventually_gt_nhds ht).mono fun s hs ↦ deriv_smoothCutoff_of_gt hab hs
  rw [this.deriv_eq, deriv_const]

/-! ### Cut-offs of balls -/

section Radial

variable {E : Type*} [NormedAddCommGroup E]

/-- When the inner ball is empty, the zero function is a cut-off with all the bounds. -/
private theorem exists_cutoff_closedBall_of_neg [NormedSpace ℝ E] (c : E) {r R C : ℝ} (hr : r < 0)
    (hrR : r < R) (hC : 0 ≤ C) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (closedBall c r) ∧ tsupport χ ⊆ closedBall c R ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ C / (R - r) ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C / (R - r) ^ 2 ∧
        ‖fderiv ℝ χ x‖ ^ 2 ≤ C * χ x / (R - r) ^ 2 := by
  have hd : 0 < R - r := sub_pos.2 hrR
  have h0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun x ↦ by simp
  have h1 : fderiv ℝ (fderiv ℝ (fun _ : E ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    rw [h0]
    exact funext fun x ↦ by simp
  have h2 : tsupport (fun _ : E ↦ (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
  refine ⟨fun _ ↦ 0, contDiff_const, by simp, ?_, h2 ▸ empty_subset _, fun x ↦ ?_⟩
  · rw [closedBall_eq_empty.2 hr]
    exact eqOn_empty _ _
  rw [h1, h0, norm_zero, ContinuousLinearMap.opNorm_zero]
  exact ⟨div_nonneg hC hd.le, div_nonneg hC (sq_nonneg _), by simp⟩

/-- The first two derivatives of a radial function `x ↦ σ (‖x - c‖²)` are bounded by those of
`σ` at `‖x - c‖²`. -/
private theorem norm_fderiv_comp_norm_sq_sub_le [InnerProductSpace ℝ E] {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (c x : E) :
    ‖fderiv ℝ (fun y ↦ σ (‖y - c‖ ^ 2)) x‖ ≤ ‖deriv σ (‖x - c‖ ^ 2)‖ * (2 * ‖x - c‖) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ σ (‖y - c‖ ^ 2))) x‖ ≤
        ‖deriv σ (‖x - c‖ ^ 2)‖ * 2 + ‖deriv (deriv σ) (‖x - c‖ ^ 2)‖ * (2 * ‖x - c‖) ^ 2 := by
  have hσ1 : ContDiff ℝ ∞ (deriv σ) := (contDiff_infty_iff_deriv.1 hσ).2
  obtain ⟨B, hB, hBn⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ x, B x = innerSL ℝ x) ∧ ‖B‖ ≤ 1 :=
    ⟨innerSL ℝ, fun _ ↦ rfl, norm_innerSL_le ℝ⟩
  set L : E → E →L[ℝ] ℝ := fun x ↦ (2 : ℝ) • B (x - c) with hL
  have hLd : ∀ x, HasFDerivAt L ((2 : ℝ) • B) x := fun x ↦
    (B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)
  have hn : ∀ x, HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) (L x) x := fun x ↦ by
    have h := ((hasFDerivAt_id x).sub_const c).norm_sq
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hL, hB, two_smul]
  have hg1 : fderiv ℝ (fun y ↦ σ (‖y - c‖ ^ 2)) = fun y ↦ deriv σ (‖y - c‖ ^ 2) • L y :=
    funext fun y ↦
      (((hσ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y (hn y)).fderiv
  have hg2 : HasFDerivAt (fun y ↦ deriv σ (‖y - c‖ ^ 2) • L y)
      (deriv σ (‖x - c‖ ^ 2) • ((2 : ℝ) • B) +
        (deriv (deriv σ) (‖x - c‖ ^ 2) • L x).smulRight (L x)) x :=
    (((hσ1.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hn x)).smul (hLd x)
  have hLn : ‖L x‖ = 2 * ‖x - c‖ := by
    simp only [hL, hB, norm_smul, Real.norm_ofNat, innerSL_apply_norm]
  have hLL : ‖(2 : ℝ) • B‖ ≤ 2 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_ofNat]
    linarith
  rw [hg1, hg2.fderiv]
  refine ⟨by rw [norm_smul, hLn], (ContinuousLinearMap.opNorm_add_le _ _).trans
    (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left hLL (norm_nonneg _))) ?_)⟩
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul (_ : ℝ) (L x), hLn]
  exact le_of_eq (by ring)

/-- Bounds of `σ' (ρ²) · 2ρ` and of `σ' (ρ²) · 2 + σ'' (ρ²) · (2ρ)²` for the cut-off `σ`
between `r²` and `R²`, if `M` bounds the derivatives of the cut-offs. -/
private theorem deriv_smoothCutoff_sq_le {M r R ρ : ℝ} (hM : 0 ≤ M)
    (hσ : ∀ a b t : ℝ, a < b → |deriv (smoothCutoff a b) t| ≤ M / (b - a) ∧
      |deriv (deriv (smoothCutoff a b)) t| ≤ M / (b - a) ^ 2)
    (hr : 0 ≤ r) (hrR : r < R) (hρ : 0 ≤ ρ) :
    ‖deriv (smoothCutoff (r ^ 2) (R ^ 2)) (ρ ^ 2)‖ * (2 * ρ) ≤ 2 * M / (R - r) ∧
      ‖deriv (smoothCutoff (r ^ 2) (R ^ 2)) (ρ ^ 2)‖ * 2 +
        ‖deriv (deriv (smoothCutoff (r ^ 2) (R ^ 2))) (ρ ^ 2)‖ * (2 * ρ) ^ 2 ≤
          6 * M / (R - r) ^ 2 := by
  have hR : 0 < R := hr.trans_lt hrR
  have hd : 0 < R - r := sub_pos.2 hrR
  have hab : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr two_ne_zero
  have hab' : 0 < R ^ 2 - r ^ 2 := sub_pos.2 hab
  rcases lt_or_ge R ρ with h | h
  · have h' : R ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ h hR.le two_ne_zero
    rw [deriv_smoothCutoff_of_gt hab h', deriv_deriv_smoothCutoff_of_gt hab h']
    simp only [norm_zero, zero_mul, add_zero]
    exact ⟨div_nonneg (by positivity) hd.le, div_nonneg (by positivity) (sq_nonneg _)⟩
  obtain ⟨h1, h2⟩ := hσ _ _ (ρ ^ 2) hab
  rw [← Real.norm_eq_abs] at h1 h2
  have hsq : (R - r) ^ 2 ≤ R ^ 2 - r ^ 2 := by nlinarith
  have hmul : R * (R - r) ≤ R ^ 2 - r ^ 2 := by nlinarith
  constructor
  · calc _ ≤ M / (R ^ 2 - r ^ 2) * (2 * R) := by gcongr
      _ ≤ 2 * M / (R - r) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hab' hd]
        nlinarith [mul_le_mul_of_nonneg_left hmul hM]
  have h3 : ‖deriv (smoothCutoff (r ^ 2) (R ^ 2)) (ρ ^ 2)‖ * 2 ≤ 2 * M / (R - r) ^ 2 := by
    calc _ ≤ M / (R ^ 2 - r ^ 2) * 2 := by gcongr
      _ ≤ M / (R - r) ^ 2 * 2 := by gcongr
      _ = 2 * M / (R - r) ^ 2 := by ring
  have h4 : ‖deriv (deriv (smoothCutoff (r ^ 2) (R ^ 2))) (ρ ^ 2)‖ * (2 * ρ) ^ 2 ≤
      4 * M / (R - r) ^ 2 := by
    calc _ ≤ M / (R ^ 2 - r ^ 2) ^ 2 * (2 * R) ^ 2 := by gcongr
      _ ≤ 4 * M / (R - r) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hab' 2) (pow_pos hd 2)]
        have := pow_le_pow_left₀ (mul_pos hR hd).le hmul 2
        nlinarith [mul_le_mul_of_nonneg_left this hM]
  exact (add_le_add h3 h4).trans_eq (by ring)

/-- The square of a function with values in `[0, 1]` whose first two derivatives are bounded by
`2 M / d` and `6 M / d²` satisfies the three bounds of a cut-off. -/
private theorem norm_fderiv_mul_self_le [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (h01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d)
    (hb1 : ∀ x, ‖fderiv ℝ g x‖ ≤ 2 * M / d)
    (hb2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 6 * M / d ^ 2) (x : E) :
    ‖fderiv ℝ (fun y ↦ g y * g y) x‖ ≤ (16 * M + 16 * M ^ 2) / d ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ g y * g y)) x‖ ≤ (16 * M + 16 * M ^ 2) / d ^ 2 ∧
      ‖fderiv ℝ (fun y ↦ g y * g y) x‖ ^ 2 ≤
        (16 * M + 16 * M ^ 2) * (g x * g x) / d ^ 2 := by
  have hg1 : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x ↦
    (hg.differentiable (by simp) x).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x).hasFDerivAt
  have hD : fderiv ℝ (fun y ↦ g y * g y) = fun x ↦ (2 * g x) • fderiv ℝ g x :=
    funext fun x ↦ by
      have h := (hg1 x).mul (hg1 x)
      rw [← add_smul, ← two_mul] at h
      exact h.fderiv
  have hg0 := (h01 x).1
  have h2g : ‖2 * g x‖ = 2 * g x := by rw [Real.norm_of_nonneg (by positivity)]
  have hMM : 0 ≤ M ^ 2 := sq_nonneg M
  have hn1 : ‖fderiv ℝ (fun y ↦ g y * g y) x‖ ≤ 2 * g x * (2 * M / d) := by
    rw [hD]
    simp only [norm_smul _ (fderiv ℝ g x), h2g]
    exact mul_le_mul_of_nonneg_left (hb1 x) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ 2 * 1 * (2 * M / d) := hn1.trans (by gcongr; exact (h01 x).2)
      _ = 4 * M / d := by ring
      _ ≤ (16 * M + 16 * M ^ 2) / d := by gcongr ?_ / _; linarith
  · have h : HasFDerivAt (fun y ↦ (2 * g y) • fderiv ℝ g y) _ x := ((hg1 x).const_mul 2).smul hg2
    rw [hD, h.fderiv]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans
      ((add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) le_rfl).trans ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul (2 : ℝ) (fderiv ℝ g x), h2g,
      Real.norm_ofNat]
    calc _ ≤ 2 * 1 * (6 * M / d ^ 2) + 2 * (2 * M / d) * (2 * M / d) := by
          gcongr
          exacts [(h01 x).2, hb2 x, hb1 x, hb1 x]
      _ = (12 * M + 8 * M ^ 2) / d ^ 2 := by ring
      _ ≤ (16 * M + 16 * M ^ 2) / d ^ 2 := by gcongr ?_ / _; linarith
  · calc _ ≤ (2 * g x * (2 * M / d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      _ = 16 * M ^ 2 * (g x * g x) / d ^ 2 := by ring
      _ ≤ (16 * M + 16 * M ^ 2) * (g x * g x) / d ^ 2 := by
          gcongr
          linarith

end Radial

/-- **Cut-off between two concentric balls.** There is a constant `C`, which does not depend on the
space (in a given universe), the centre `c` or the radii, such that for `r < R` some smooth function
`χ` with values in `[0, 1]` is `1` on `closedBall c r`, is supported in `closedBall c R`, and
satisfies `‖∇χ‖ ≤ C / (R - r)`, `‖∇²χ‖ ≤ C / (R - r)²` and `‖∇χ‖² ≤ C χ / (R - r)²`. -/
theorem exists_contDiff_cutoff_closedBall : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) {r R : ℝ},
      r < R → ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        EqOn χ 1 (closedBall c r) ∧ tsupport χ ⊆ closedBall c R ∧
        ∀ x, ‖fderiv ℝ χ x‖ ≤ C / (R - r) ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C / (R - r) ^ 2 ∧
          ‖fderiv ℝ χ x‖ ^ 2 ≤ C * χ x / (R - r) ^ 2 := by
  obtain ⟨M, hM, hσ⟩ := exists_abs_deriv_smoothCutoff_le
  refine ⟨16 * M + 16 * M ^ 2, by positivity, ?_⟩
  intro E _ _ c r R hrR
  rcases lt_or_ge r 0 with hr | hr
  · exact exists_cutoff_closedBall_of_neg c hr hrR (by positivity)
  have hR : 0 < R := hr.trans_lt hrR
  have hd : 0 < R - r := sub_pos.2 hrR
  have hab : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr two_ne_zero
  set σ := smoothCutoff (r ^ 2) (R ^ 2)
  have hσs : ContDiff ℝ ∞ σ := contDiff_smoothCutoff _ _
  set g : E → ℝ := fun x ↦ σ (‖x - c‖ ^ 2)
  have hgs : ContDiff ℝ ∞ g := hσs.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  -- bounds of the two derivatives of `g`
  have hbound (x : E) : ‖fderiv ℝ g x‖ ≤ 2 * M / (R - r) ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 6 * M / (R - r) ^ 2 := by
    obtain ⟨h1, h2⟩ := norm_fderiv_comp_norm_sq_sub_le hσs c x
    obtain ⟨h3, h4⟩ := deriv_smoothCutoff_sq_le hM hσ hr hrR (norm_nonneg (x - c))
    exact ⟨h1.trans h3, h2.trans h4⟩
  -- the cut-off is the square of `g`
  have h01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x ↦ smoothCutoff_mem_Icc _ _ _
  refine ⟨fun y ↦ g y * g y, hgs.mul hgs, fun x ↦ ?_, fun x hx ↦ ?_, ?_,
    norm_fderiv_mul_self_le hgs h01 hM hd (fun x ↦ (hbound x).1) fun x ↦ (hbound x).2⟩
  · exact ⟨mul_nonneg (h01 x).1 (h01 x).1, by nlinarith [(h01 x).1, (h01 x).2]⟩
  · rw [mem_closedBall, dist_eq_norm] at hx
    have : g x = 1 := smoothCutoff_of_le hab (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    simp [this]
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra! h
    have : g x = 0 := smoothCutoff_of_ge hab (pow_le_pow_left₀ hR.le h.le 2)
    exact hx (by simp [this])

/-- **Exhausting sequence of cut-offs.** There is a constant `C`, which does not depend on the
space (in a given universe), such that on every real inner product space there are smooth functions
`χ k` with values in `[0, 1]`, equal to `1` on the closed ball of radius `k + 1` and supported in
that of radius `2 (k + 1)`, with `‖∇χₖ‖ ≤ C / (k + 1)`, `‖∇²χₖ‖ ≤ C / (k + 1)²` and
`‖∇χₖ‖² ≤ C χₖ / (k + 1)²`. In finite dimension the `χ k` therefore have compact support. -/
theorem exists_contDiff_cutoff_seq : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      ∃ χ : ℕ → E → ℝ, (∀ k, ContDiff ℝ ∞ (χ k)) ∧
        (∀ k : ℕ, tsupport (χ k) ⊆ closedBall 0 (2 * (k + 1))) ∧
        (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, EqOn (χ k) 1 (closedBall 0 (k + 1))) ∧
        ∀ (k : ℕ) x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1) ∧
          ‖fderiv ℝ (fderiv ℝ (χ k)) x‖ ≤ C / (k + 1) ^ 2 ∧
          ‖fderiv ℝ (χ k) x‖ ^ 2 ≤ C * χ k x / (k + 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_contDiff_cutoff_closedBall
  refine ⟨C, hC, ?_⟩
  intro E _ _
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k ↦ by positivity
  choose χ hs h01 h1 hsupp hb using fun k : ℕ ↦
    h (0 : E) (r := k + 1) (R := 2 * (k + 1)) (by linarith [hk k])
  have he : ∀ k : ℕ, (2 * ((k : ℝ) + 1) - (k + 1)) = k + 1 := fun k ↦ by ring
  simp only [he] at hb
  exact ⟨χ, hs, hsupp, h01, h1, hb⟩

end AnalysisToolkit
