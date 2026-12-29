/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The invariant metric of the unit ball and its square root

`E` is a complex inner product space, in the applications `ℂⁿ`, and `⟨w, z⟩` of the textbooks,
linear in `w`, is Mathlib's `inner ℂ z w`.

## Main definitions

* `AnalysisToolkit.ballMetricRoot z`: the operator
  `M_z w = √(1 - ‖z‖²) (w - ⟨w, z⟩ z / (1 + √(1 - ‖z‖²)))`. For `‖z‖ ≤ 1` it is the positive square
  root of `(1 - ‖z‖²) (I - z z^*)`. It is `1 - ‖z‖²` on the line of `z` and `√(1 - ‖z‖²)` on its
  orthogonal complement. It vanishes for `‖z‖ ≥ 1`.
* `AnalysisToolkit.ballMetricRootInv z`: the inverse of `M_z`, for `‖z‖ < 1`.

## Main results

* `isPositive_ballMetricRoot`, `ballMetricRoot_ballMetricRoot`: `M_z` is positive and
  `M_z² = (1 - ‖z‖²) (I - z z^*)`.
* `norm_ballMetricRootInv_apply_sq`: the norm of the invariant metric,
  `‖M_z⁻¹ v‖² = ‖v‖² / (1 - ‖z‖²) + |⟨v, z⟩|² / (1 - ‖z‖²)²`.
* `det_ballMetricRoot`: `det M_z = (1 - ‖z‖²)^((n+1)/2)`, `n` the dimension.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {z : E}

/-- The square root `M_z w = √(1 - ‖z‖²) (w - ⟨w, z⟩ z / (1 + √(1 - ‖z‖²)))` of the matrix
`(1 - ‖z‖²) (I - z z^*)`, written without a square root of operators. -/
def ballMetricRoot (z : E) : E →L[ℂ] E :=
  (√(1 - ‖z‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E -
    ((1 + √(1 - ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ • (innerSL ℂ z).smulRight z)

/-- The inverse `v ↦ (v + ⟨v, z⟩ z / (s (1 + s))) / s`, `s = √(1 - ‖z‖²)`, of `ballMetricRoot z`
for `‖z‖ < 1`. -/
def ballMetricRootInv (z : E) : E →L[ℂ] E :=
  (√(1 - ‖z‖ ^ 2) : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ E +
    ((√(1 - ‖z‖ ^ 2) * (1 + √(1 - ‖z‖ ^ 2)) : ℝ) : ℂ)⁻¹ • (innerSL ℂ z).smulRight z)

/-- The value `M_z v = s (v - (1 + s)⁻¹ ⟨v, z⟩ z)`, `s = √(1 - ‖z‖²)`. -/
theorem ballMetricRoot_apply (z v : E) : ballMetricRoot z v = (√(1 - ‖z‖ ^ 2) : ℂ) •
    (v - (1 + (√(1 - ‖z‖ ^ 2) : ℂ))⁻¹ • inner ℂ z v • z) := by simp [ballMetricRoot]

/-- The value `M_z⁻¹ v = s⁻¹ (v + (s (1 + s))⁻¹ ⟨v, z⟩ z)`, `s = √(1 - ‖z‖²)`. -/
theorem ballMetricRootInv_apply (z v : E) : ballMetricRootInv z v = (√(1 - ‖z‖ ^ 2) : ℂ)⁻¹ •
    (v + ((√(1 - ‖z‖ ^ 2) : ℂ) * (1 + (√(1 - ‖z‖ ^ 2) : ℂ)))⁻¹ • inner ℂ z v • z) := by
  simp [ballMetricRootInv]

/-- `M_0 = I`. -/
@[simp]
theorem ballMetricRoot_zero : ballMetricRoot (0 : E) = ContinuousLinearMap.id ℂ E := by
  ext v; simp [ballMetricRoot_apply]

/-- `M_z = 0` for `‖z‖ ≥ 1`. -/
theorem ballMetricRoot_eq_zero_of_one_le_norm (hz : 1 ≤ ‖z‖) : ballMetricRoot z = 0 := by
  have h : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
  ext v
  simp [ballMetricRoot_apply, Real.sqrt_eq_zero_of_nonpos h]

/-- The facts on `s = √(1 - ‖z‖²)` that the computations use. -/
private theorem sqrt_facts (hz : ‖z‖ ≤ 1) :
    1 + (√(1 - ‖z‖ ^ 2) : ℂ) ≠ 0 ∧ 1 - (‖z‖ : ℂ) ^ 2 = (√(1 - ‖z‖ ^ 2) : ℂ) ^ 2 ∧
      inner ℂ z z = 1 - (√(1 - ‖z‖ ^ 2) : ℂ) ^ 2 := by
  have ht : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : 1 - (‖z‖ : ℂ) ^ 2 = (√(1 - ‖z‖ ^ 2) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt ht).symm
  refine ⟨?_, h1, ?_⟩
  · have : (0 : ℝ) < 1 + √(1 - ‖z‖ ^ 2) := by positivity
    exact_mod_cast this.ne'
  · rw [← h1, sub_sub_cancel]
    exact inner_self_eq_norm_sq_to_K z

omit [InnerProductSpace ℂ E] in
private theorem sqrt_ne_zero (hz : ‖z‖ < 1) : (√(1 - ‖z‖ ^ 2) : ℂ) ≠ 0 := by
  have ht : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact_mod_cast (Real.sqrt_pos.2 ht).ne'

/-- `M_z z = (1 - ‖z‖²) z` for `‖z‖ ≤ 1`. -/
theorem ballMetricRoot_self (hz : ‖z‖ ≤ 1) :
    ballMetricRoot z z = (1 - (‖z‖ : ℂ) ^ 2) • z := by
  obtain ⟨h1, ht, hzz⟩ := sqrt_facts hz
  rw [ballMetricRoot_apply, hzz, ht]
  generalize (√(1 - ‖z‖ ^ 2) : ℂ) = s at *
  match_scalars
  field_simp
  ring

/-- `M_z² v = (1 - ‖z‖²) (v - ⟨v, z⟩ z)` for `‖z‖ ≤ 1`. -/
theorem ballMetricRoot_ballMetricRoot (hz : ‖z‖ ≤ 1) (v : E) :
    ballMetricRoot z (ballMetricRoot z v) = (1 - (‖z‖ : ℂ) ^ 2) • (v - inner ℂ z v • z) := by
  obtain ⟨h1, ht, hzz⟩ := sqrt_facts hz
  rw [ballMetricRoot_apply, ballMetricRoot_apply, ht]
  simp only [inner_smul_right, inner_sub_right, hzz]
  generalize inner ℂ z v = c
  generalize (√(1 - ‖z‖ ^ 2) : ℂ) = s at *
  match_scalars <;> field_simp
  ring

/-- `M_z` is self-adjoint: `⟨M_z u, v⟩ = ⟨u, M_z v⟩`. -/
theorem inner_ballMetricRoot_left (z u v : E) :
    inner ℂ (ballMetricRoot z u) v = inner ℂ u (ballMetricRoot z v) := by
  rw [ballMetricRoot_apply, ballMetricRoot_apply]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, map_inv₀,
    map_add, map_one, Complex.conj_ofReal, inner_conj_symm]
  ring

private theorem re_inner_ballMetricRoot (z v : E) :
    (inner ℂ v (ballMetricRoot z v)).re =
      √(1 - ‖z‖ ^ 2) * (‖v‖ ^ 2 - (1 + √(1 - ‖z‖ ^ 2))⁻¹ * ‖inner ℂ z v‖ ^ 2) := by
  have h : inner ℂ z v * inner ℂ v z = ((‖inner ℂ z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v z, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : inner ℂ v (ballMetricRoot z v) =
      ((√(1 - ‖z‖ ^ 2) * (‖v‖ ^ 2 - (1 + √(1 - ‖z‖ ^ 2))⁻¹ * ‖inner ℂ z v‖ ^ 2) : ℝ) : ℂ) := by
    rw [ballMetricRoot_apply]
    simp only [inner_smul_right, inner_sub_right, h, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [key, Complex.ofReal_re]

/-- `M_z` is a positive operator. -/
theorem isPositive_ballMetricRoot (z : E) : (ballMetricRoot z).IsPositive := by
  refine ContinuousLinearMap.isPositive_def.2 ⟨inner_ballMetricRoot_left z, fun v ↦ ?_⟩
  have h0 : 0 ≤ (inner ℂ v (ballMetricRoot z v)).re := by
    rcases le_or_gt 1 ‖z‖ with hz | hz
    · simp [ballMetricRoot_eq_zero_of_one_le_norm hz]
    rw [re_inner_ballMetricRoot]
    refine mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 ?_)
    refine (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm z v).trans
      (mul_le_of_le_one_left (norm_nonneg _) hz.le)) 2
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_ballMetricRoot_left]
  exact h0

/-- `‖M_z v‖² = (1 - ‖z‖²) (‖v‖² - |⟨v, z⟩|²)` for `‖z‖ ≤ 1`. -/
theorem norm_ballMetricRoot_apply_sq (hz : ‖z‖ ≤ 1) (v : E) :
    ‖ballMetricRoot z v‖ ^ 2 = (1 - ‖z‖ ^ 2) * (‖v‖ ^ 2 - ‖inner ℂ z v‖ ^ 2) := by
  have h : inner ℂ (ballMetricRoot z v) (ballMetricRoot z v) =
      (((1 - ‖z‖ ^ 2) * (‖v‖ ^ 2 - ‖inner ℂ z v‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_ballMetricRoot_left, ballMetricRoot_ballMetricRoot hz, inner_smul_right,
      inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← inner_conj_symm v z,
      Complex.mul_conj']
    push_cast; rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [← h]; push_cast; rfl)

/-- `M_z⁻¹ M_z v = v` for `‖z‖ < 1`. -/
theorem ballMetricRootInv_ballMetricRoot (hz : ‖z‖ < 1) (v : E) :
    ballMetricRootInv z (ballMetricRoot z v) = v := by
  obtain ⟨h1, -, hzz⟩ := sqrt_facts hz.le
  have h0 := sqrt_ne_zero hz
  rw [ballMetricRootInv_apply, ballMetricRoot_apply]
  simp only [inner_smul_right, inner_sub_right, hzz]
  generalize inner ℂ z v = c
  generalize (√(1 - ‖z‖ ^ 2) : ℂ) = s at *
  match_scalars <;> field_simp
  ring

/-- `M_z M_z⁻¹ v = v` for `‖z‖ < 1`. -/
theorem ballMetricRoot_ballMetricRootInv (hz : ‖z‖ < 1) (v : E) :
    ballMetricRoot z (ballMetricRootInv z v) = v := by
  obtain ⟨h1, -, hzz⟩ := sqrt_facts hz.le
  have h0 := sqrt_ne_zero hz
  rw [ballMetricRootInv_apply, ballMetricRoot_apply]
  simp only [inner_smul_right, inner_add_right, hzz]
  generalize inner ℂ z v = c
  generalize (√(1 - ‖z‖ ^ 2) : ℂ) = s at *
  match_scalars <;> field_simp
  ring

/-- `‖M_z⁻¹ v‖² = ‖v‖² / (1 - ‖z‖²) + |⟨v, z⟩|² / (1 - ‖z‖²)²` for `‖z‖ < 1`: the square of the
norm of `v` in the invariant metric at `z`. -/
theorem norm_ballMetricRootInv_apply_sq (hz : ‖z‖ < 1) (v : E) :
    ‖ballMetricRootInv z v‖ ^ 2 =
      ‖v‖ ^ 2 / (1 - ‖z‖ ^ 2) + ‖inner ℂ z v‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have ht : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set s := √(1 - ‖z‖ ^ 2) with hsdef
  have hs : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt ht.le
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hz2 : ‖z‖ ^ 2 = 1 - s ^ 2 := by rw [hs]; ring
  set k : ℝ := (s * (1 + s))⁻¹ with hk
  have hcross : inner ℂ v ((k : ℂ) • inner ℂ z v • z) = ((k * ‖inner ℂ z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_smul_right, ← inner_conj_symm v z, Complex.mul_conj']
    push_cast; rfl
  have hk0 : 0 < k := by positivity
  have hkc : ((s : ℂ) * (1 + (s : ℂ)))⁻¹ = (k : ℂ) := by
    rw [hk]; push_cast; rfl
  rw [ballMetricRootInv_apply, ← hsdef, hkc, norm_smul, mul_pow, norm_add_sq (𝕜 := ℂ), hcross,
    norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hk0.le]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, mul_pow]
  rw [hz2, sub_sub_cancel, hk]
  field_simp
  ring

private theorem det_ballMetricRoot_of_norm_le [FiniteDimensional ℂ E] (hz : ‖z‖ ≤ 1) :
    (ballMetricRoot z : E →ₗ[ℂ] E).det =
      (√(1 - ‖z‖ ^ 2) : ℂ) ^ (Module.finrank ℂ E + 1) := by
  obtain ⟨h1, ht, hzz⟩ := sqrt_facts hz
  have h : (ballMetricRoot z : E →ₗ[ℂ] E) = (√(1 - ‖z‖ ^ 2) : ℂ) • LinearMap.transvection
      (-(1 + (√(1 - ‖z‖ ^ 2) : ℂ))⁻¹ • (innerSL ℂ z : E →ₗ[ℂ] ℂ)) z := by
    ext x
    simp only [ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
      LinearMap.transvection.apply, ballMetricRoot_apply, innerSL_apply_apply]
    match_scalars <;> ring
  have h2 : 1 + (-(1 + (√(1 - ‖z‖ ^ 2) : ℂ))⁻¹ • (innerSL ℂ z : E →ₗ[ℂ] ℂ)) z =
      (√(1 - ‖z‖ ^ 2) : ℂ) := by
    -- the value at `z` of the linear form is `-⟨z, z⟩ / (1 + s)`
    change 1 + -(1 + (√(1 - ‖z‖ ^ 2) : ℂ))⁻¹ * inner ℂ z z = _
    rw [hzz]
    generalize (√(1 - ‖z‖ ^ 2) : ℂ) = s at *
    field_simp
    ring
  rw [h, LinearMap.det_smul, LinearMap.transvection.det, h2, ← pow_succ]

/-- `det M_z = √(1 - ‖z‖²) ^ (n + 1)`, `n` the dimension of the space; both sides vanish for
`‖z‖ > 1`. -/
theorem det_ballMetricRoot [FiniteDimensional ℂ E] (z : E) :
    (ballMetricRoot z : E →ₗ[ℂ] E).det =
      (√(1 - ‖z‖ ^ 2) : ℂ) ^ (Module.finrank ℂ E + 1) := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact det_ballMetricRoot_of_norm_le hz
  have : Nontrivial E := ⟨⟨z, 0, fun h ↦ by
    rw [h, norm_zero] at hz
    exact not_lt_of_ge zero_le_one hz⟩⟩
  rw [ballMetricRoot_eq_zero_of_one_le_norm hz.le, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
  simp [Module.finrank_pos.ne']

end AnalysisToolkit
