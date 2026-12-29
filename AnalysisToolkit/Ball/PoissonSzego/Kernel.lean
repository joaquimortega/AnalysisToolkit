/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Involution.Basic

/-!
# The Poisson–Szegő kernel of the unit ball of `ℂⁿ`

## Main definitions

* `AnalysisToolkit.poissonSzegoKernel a z = (1 - ‖a‖²)^n / |1 - ⟨z, a⟩|^(2n)`.

## Main results

* `poissonSzegoKernel_le`, `le_poissonSzegoKernel`: the sharp bounds
  `((1 ∓ ‖a‖) / (1 ± ‖a‖))^n`; continuity and symmetry of the kernel;
* `poissonSzegoKernel_ballInvolution`: `P(φ_a x, φ_a w) = P(x, w) / P(a, w)`.

The kernel has total mass one on the sphere: `integral_poissonSzegoKernel` in
`AnalysisToolkit.Ball.PoissonSzego.Formula`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace AnalysisToolkit

variable {n : ℕ} {a x z w : EuclideanSpace ℂ (Fin n)}

/-- The Poisson–Szegő kernel `P(a, z) = (1 - ‖a‖²)^n / |1 - ⟨z, a⟩|^(2n)` of the unit ball of
`ℂⁿ`, for `a` in the ball and `z` on the sphere. -/
def poissonSzegoKernel (a z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (1 - ‖a‖ ^ 2) ^ n / ‖1 - inner ℂ a z‖ ^ (2 * n)

/-- `P(0, z) = 1`. -/
@[simp]
theorem poissonSzegoKernel_zero_left (z : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoKernel 0 z = 1 := by
  simp [poissonSzegoKernel]

/-- The kernel is jointly measurable. -/
theorem measurable_poissonSzegoKernel : Measurable
    fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦ poissonSzegoKernel p.1 p.2 := by
  unfold poissonSzegoKernel
  fun_prop

private theorem one_sub_sq_pos (ha : ‖a‖ < 1) : 0 < 1 - ‖a‖ ^ 2 := by
  nlinarith [norm_nonneg a]

/-- The kernel is positive for `a` in the ball and `z` in the closed ball. -/
theorem poissonSzegoKernel_pos (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < poissonSzegoKernel a z :=
  div_pos (pow_pos (one_sub_sq_pos ha) _)
    (pow_pos (norm_pos_iff.2 (one_sub_inner_ne_zero ha hz)) _)

/-- The kernel is nonnegative for `a` in the closed ball, at every `z`. -/
theorem poissonSzegoKernel_nonneg (ha : ‖a‖ ≤ 1) (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ poissonSzegoKernel a z :=
  div_nonneg (pow_nonneg (by nlinarith [norm_nonneg a]) _) (pow_nonneg (norm_nonneg _) _)

/-- `1 - ‖a‖ ≤ |1 - ⟨z, a⟩| ≤ 1 + ‖a‖` for `z` in the closed ball. -/
private theorem norm_one_sub_inner_mem_Icc (hz : ‖z‖ ≤ 1) :
    ‖1 - inner ℂ a z‖ ∈ Icc (1 - ‖a‖) (1 + ‖a‖) := by
  have h1 : ‖inner ℂ a z‖ ≤ ‖a‖ :=
    (norm_inner_le_norm a z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  have h2 := norm_sub_norm_le (1 : ℂ) (inner ℂ a z)
  have h3 := norm_sub_le (1 : ℂ) (inner ℂ a z)
  rw [norm_one] at h2 h3
  exact ⟨by linarith, by linarith⟩

/-- `P(a, z) ≤ ((1 + ‖a‖) / (1 - ‖a‖))^n` for `a` in the ball and `z` in the closed ball. The
bound is attained at `z = a / ‖a‖`. -/
theorem poissonSzegoKernel_le (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    poissonSzegoKernel a z ≤ ((1 + ‖a‖) / (1 - ‖a‖)) ^ n := by
  have h2 := (norm_one_sub_inner_mem_Icc (a := a) hz).1
  have h0 : 0 < 1 - ‖a‖ := by linarith
  have h3 := (one_sub_sq_pos ha).le
  rw [poissonSzegoKernel, pow_mul, ← div_pow]
  refine pow_le_pow_left₀ (div_nonneg h3 (sq_nonneg _)) ?_ n
  refine (div_le_div_of_nonneg_left h3 (pow_pos h0 2) (pow_le_pow_left₀ h0.le h2 2)).trans_eq ?_
  field_simp
  ring

/-- `((1 - ‖a‖) / (1 + ‖a‖))^n ≤ P(a, z)` for `a` in the ball and `z` in the closed ball. The
bound is attained at `z = -a / ‖a‖`. -/
theorem le_poissonSzegoKernel (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ((1 - ‖a‖) / (1 + ‖a‖)) ^ n ≤ poissonSzegoKernel a z := by
  have h2 := (norm_one_sub_inner_mem_Icc (a := a) hz).2
  have hp := norm_pos_iff.2 (one_sub_inner_ne_zero ha hz)
  have h0 : 0 < 1 - ‖a‖ := by linarith
  have h3 := (one_sub_sq_pos ha).le
  rw [poissonSzegoKernel, pow_mul, ← div_pow]
  refine pow_le_pow_left₀ (div_nonneg h0.le (by positivity)) ?_ n
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left h3 (pow_pos hp 2)
    (pow_le_pow_left₀ hp.le h2 2))
  have := norm_nonneg a
  field_simp
  ring

/-- `P(a, ·)` is continuous on the closed ball. -/
theorem continuousOn_poissonSzegoKernel (ha : ‖a‖ < 1) :
    ContinuousOn (poissonSzegoKernel a) (closedBall 0 1) := by
  refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
  exact (pow_pos (norm_pos_iff.2
    (one_sub_inner_ne_zero ha (mem_closedBall_zero_iff.1 hz))) _).ne'

/-- `P(r ζ, w) = P(r w, ζ)` for `ζ`, `w` of the same norm. -/
theorem poissonSzegoKernel_smul_comm (r : ℝ) (h : ‖z‖ = ‖w‖) :
    poissonSzegoKernel (r • z) w = poissonSzegoKernel (r • w) z := by
  have h1 : ‖1 - inner ℂ (r • z) w‖ = ‖1 - inner ℂ (r • w) z‖ := by
    rw [← RCLike.norm_conj, map_sub, map_one, inner_conj_symm, ← Complex.coe_smul r z,
      ← Complex.coe_smul r w, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [poissonSzegoKernel, poissonSzegoKernel, h1, norm_smul, norm_smul, h]

/-- `P(a, φ_a w) = 1 / P(a, w)`. -/
theorem poissonSzegoKernel_ballInvolution_self (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    poissonSzegoKernel a (ballInvolution a w) = (poissonSzegoKernel a w)⁻¹ := by
  have ht := (one_sub_sq_pos ha).ne'
  have hD := norm_ne_zero_iff.2 (one_sub_inner_ne_zero ha hw)
  unfold poissonSzegoKernel
  rw [norm_one_sub_inner_ballInvolution ha hw, inv_div, div_pow]
  generalize 1 - ‖a‖ ^ 2 = t at *
  field_simp
  ring

/-- `P(φ_a x, φ_a w) = P(x, w) / P(a, w)`. -/
theorem poissonSzegoKernel_ballInvolution (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hw : ‖w‖ ≤ 1) :
    poissonSzegoKernel (ballInvolution a x) (ballInvolution a w) =
      poissonSzegoKernel x w / poissonSzegoKernel a w := by
  have ht := (one_sub_sq_pos ha).ne'
  have h1 := norm_ne_zero_iff.2 (one_sub_inner_ne_zero ha hw)
  have h2 := norm_ne_zero_iff.2 (one_sub_inner_ne_zero ha hx.le)
  have h3 := norm_ne_zero_iff.2 (one_sub_inner_ne_zero hx hw)
  have h4 : ‖1 - (‖a‖ : ℂ) ^ 2‖ = 1 - ‖a‖ ^ 2 := by
    rw [show 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (one_sub_sq_pos ha).le]
  have h5 : ‖1 - inner ℂ x a‖ = ‖1 - inner ℂ a x‖ := by
    rw [← RCLike.norm_conj, map_sub, map_one, inner_conj_symm]
  unfold poissonSzegoKernel
  rw [one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hx.le),
    one_sub_inner_ballInvolution ha.le (one_sub_inner_ne_zero ha hw)
      (one_sub_inner_ne_zero_right ha hx.le),
    norm_div, norm_mul, norm_mul, h4, h5]
  simp only [pow_mul, ← div_pow]
  congr 1
  field_simp

end AnalysisToolkit
