/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Involution.Defs
public import AnalysisToolkit.Disc.PseudoHyperbolic

/-!
# The involutive automorphisms of the unit ball

`E` is a complex inner product space, in the applications `ℂⁿ`, and `⟨w, z⟩` of the textbooks,
linear in `w`, is Mathlib's `inner ℂ z w`.

## Main definitions

* `AnalysisToolkit.ballInvolution a z = a - M_a z / (1 - ⟨z, a⟩)`, with `M_a = ballMetricRoot a`:
  for `‖a‖ < 1` the automorphism `φ_a` of the ball that interchanges `0` and `a`; for `‖a‖ ≥ 1` it
  is the constant `a`.

## Main results

* `one_sub_inner_ballInvolution`, `one_sub_norm_sq_ballInvolution`: the formulas for
  `1 - ⟨φ_a z, φ_a w⟩` and `1 - ‖φ_a z‖²`.
* `ballInvolution_ballInvolution`, `bijOn_ballInvolution`, `ballInvolution_mem_sphere`: `φ_a` is an
  involution of the closed ball that preserves the ball and the sphere.
* `differentiableAt_ballInvolution`: `φ_a` is holomorphic where `⟨z, a⟩ ≠ 1`, in particular near
  the closed ball.
* `norm_one_sub_inner_ballInvolution`, `LinearIsometryEquiv.apply_ballInvolution`: the formula for
  `|1 - ⟨φ_a w, a⟩|` and the behaviour under unitary maps.
* `ballInvolution_eq_inv_smul_sub`: Rudin's formula with the projection on the line of `a`.
* `norm_ballInvolution_comm`: `‖φ_z w‖`, the pseudohyperbolic distance of the ball, is symmetric.
* `norm_ballInvolution_invariant`, `norm_ballInvolution_eq_zero_iff`,
  `norm_ballInvolution_triangle`: `‖φ_x y‖` is an invariant distance of the ball.
* `ballInvolution_eq_discInvolution`, `norm_ballInvolution_eq_pseudoHyperbolicExpr`: the case of
  the disc.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open Metric Set
open scoped ComplexConjugate

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a z w : E}

/-- The map `φ_a z = a - M_a z / (1 - ⟨z, a⟩)`. For `‖a‖ < 1` it is the involutive automorphism of
the unit ball that interchanges `0` and `a`; for `‖a‖ ≥ 1` it is the constant `a`
(`ballInvolution_eq_of_one_le_norm`). Rudin's formula with the projection on the line of `a` is
`ballInvolution_eq_inv_smul_sub`. -/
def ballInvolution (a z : E) : E := a - (1 - inner ℂ a z)⁻¹ • ballMetricRoot a z

/-- `φ_a 0 = a`. -/
@[simp]
theorem ballInvolution_zero_right (a : E) : ballInvolution a 0 = a := by
  simp [ballInvolution]

/-- `φ_0 z = -z`. -/
@[simp]
theorem ballInvolution_zero_left (z : E) : ballInvolution 0 z = -z := by
  simp [ballInvolution]

/-- `φ_a a = 0` for `‖a‖ < 1`. -/
theorem ballInvolution_self (ha : ‖a‖ < 1) : ballInvolution a a = 0 := by
  have h : (1 - (‖a‖ : ℂ) ^ 2) ≠ 0 := by
    have : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    exact_mod_cast this.ne'
  -- the coercion in `inner_self_eq_norm_sq_to_K` is that of `RCLike`
  have h1 : inner ℂ a a = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
  rw [ballInvolution, ballMetricRoot_self ha.le, h1, smul_smul, inv_mul_cancel₀ h, one_smul,
    sub_self]

/-- `1 - ⟨z, a⟩ ≠ 0` for `a` in the open ball and `z` in the closed ball. -/
theorem one_sub_inner_ne_zero (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - inner ℂ a z ≠ 0 := by
  refine sub_ne_zero.2 fun h ↦ ?_
  have h1 : ‖inner ℂ a z‖ < 1 := (norm_inner_le_norm a z).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha)
  rw [← h, norm_one] at h1
  exact lt_irrefl _ h1

/-- `1 - inner ℂ z a ≠ 0` for `a` in the open ball and `z` in the closed ball: the statement of
`one_sub_inner_ne_zero` with the two points in the other order. -/
theorem one_sub_inner_ne_zero_right (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - inner ℂ z a ≠ 0 := by
  have h := one_sub_inner_ne_zero ha hz
  rwa [← map_ne_zero (starRingEnd ℂ), map_sub, map_one, inner_conj_symm] at h

/-- `1 - ⟨φ_a w, φ_a z⟩ = (1 - ‖a‖²) (1 - ⟨w, z⟩) / ((1 - ⟨w, a⟩) (1 - ⟨a, z⟩))`, for `‖a‖ ≤ 1`
and the points `z`, `w` where the two denominators do not vanish. For `a` in the ball this holds at
all `z`, `w` of the closed ball (`one_sub_inner_ne_zero`, `one_sub_inner_ne_zero_right`). -/
theorem one_sub_inner_ballInvolution (ha : ‖a‖ ≤ 1) (hw0 : 1 - inner ℂ a w ≠ 0)
    (hz0 : 1 - inner ℂ z a ≠ 0) :
    1 - inner ℂ (ballInvolution a z) (ballInvolution a w) =
      (1 - (‖a‖ : ℂ) ^ 2) * (1 - inner ℂ z w) / ((1 - inner ℂ a w) * (1 - inner ℂ z a)) := by
  have h1 : inner ℂ a (ballMetricRoot a w) = (1 - (‖a‖ : ℂ) ^ 2) * inner ℂ a w := by
    rw [← inner_ballMetricRoot_left, ballMetricRoot_self ha, inner_smul_left, map_sub, map_one,
      map_pow, Complex.conj_ofReal]
  have h2 : inner ℂ (ballMetricRoot a z) a = (1 - (‖a‖ : ℂ) ^ 2) * inner ℂ z a := by
    rw [inner_ballMetricRoot_left, ballMetricRoot_self ha, inner_smul_right]
  have h3 : inner ℂ (ballMetricRoot a z) (ballMetricRoot a w) =
      (1 - (‖a‖ : ℂ) ^ 2) * (inner ℂ z w - inner ℂ a w * inner ℂ z a) := by
    rw [inner_ballMetricRoot_left, ballMetricRoot_ballMetricRoot ha, inner_smul_right,
      inner_sub_right, inner_smul_right]
  have h4 : inner ℂ a a = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
  have hc : (starRingEnd ℂ) ((1 - inner ℂ a z)⁻¹) = (1 - inner ℂ z a)⁻¹ := by
    rw [map_inv₀, map_sub, map_one, inner_conj_symm]
  simp only [ballInvolution, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hc, h1, h2, h3, h4]
  field_simp
  ring

/-- `1 - ‖φ_a z‖² = (1 - ‖a‖²) (1 - ‖z‖²) / |1 - ⟨a, z⟩|²`, for `‖a‖ ≤ 1` and `⟨a, z⟩ ≠ 1`, in
particular for `a` in the ball and `z` in the closed ball (`one_sub_inner_ne_zero`). -/
theorem one_sub_norm_sq_ballInvolution (ha : ‖a‖ ≤ 1) (h : 1 - inner ℂ a z ≠ 0) :
    1 - ‖ballInvolution a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
  have h2 : 1 - inner ℂ z a = (starRingEnd ℂ) (1 - inner ℂ a z) := by
    rw [map_sub, map_one, inner_conj_symm]
  have h3 := one_sub_inner_ballInvolution ha h (z := z) (by rw [h2]; exact (map_ne_zero _).2 h)
  have h1 (x : E) : inner ℂ x x = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [h1, h1, h2, Complex.mul_conj'] at h3
  exact_mod_cast h3

/-- `φ_a` maps the closed ball into itself. -/
theorem norm_ballInvolution_le_one (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖ballInvolution a z‖ ≤ 1 := by
  have h := one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz)
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h3 : 0 ≤ 1 - ‖ballInvolution a z‖ ^ 2 := by
    rw [h]
    exact div_nonneg (mul_nonneg h2 h1) (sq_nonneg _)
  nlinarith [norm_nonneg (ballInvolution a z)]

/-- `φ_a` maps the open ball into itself. -/
theorem norm_ballInvolution_lt_one (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖ballInvolution a z‖ < 1 := by
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h3 : 0 < 1 - ‖ballInvolution a z‖ ^ 2 := by
    rw [one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz.le)]
    exact div_pos (mul_pos h2 h1)
      (pow_pos (norm_pos_iff.2 (one_sub_inner_ne_zero ha hz.le)) 2)
  nlinarith [norm_nonneg (ballInvolution a z)]

/-- `φ_a` maps the unit sphere into itself. -/
theorem norm_ballInvolution_eq_one (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖ballInvolution a z‖ = 1 := by
  have h := one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz.le)
  rw [hz, one_pow, sub_self, mul_zero, zero_div, sub_eq_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm

/-- `φ_a` maps the open unit ball into itself. -/
theorem mapsTo_ballInvolution (ha : ‖a‖ < 1) :
    MapsTo (ballInvolution a) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz ⊢
  exact norm_ballInvolution_lt_one ha hz

/-- `φ_a` maps the closed unit ball into itself. -/
theorem mapsTo_ballInvolution_closedBall (ha : ‖a‖ < 1) :
    MapsTo (ballInvolution a) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz ⊢
  exact norm_ballInvolution_le_one ha hz

/-- `φ_a` maps the unit sphere into itself. -/
theorem ballInvolution_mem_sphere (ha : ‖a‖ < 1) (hz : z ∈ sphere (0 : E) 1) :
    ballInvolution a z ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  exact norm_ballInvolution_eq_one ha hz

/-- `φ_a (φ_a z) = z` for `a` in the ball and `z` in the closed ball. -/
theorem ballInvolution_ballInvolution (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ballInvolution a (ballInvolution a z) = z := by
  have hc := one_sub_inner_ne_zero ha hz
  have ht : (1 - (‖a‖ : ℂ) ^ 2) ≠ 0 := by
    have : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    exact_mod_cast this.ne'
  have h1 : inner ℂ a (ballMetricRoot a z) = (1 - (‖a‖ : ℂ) ^ 2) * inner ℂ a z := by
    rw [← inner_ballMetricRoot_left, ballMetricRoot_self ha.le, inner_smul_left, map_sub, map_one,
      map_pow, Complex.conj_ofReal]
  have h4 : inner ℂ a a = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
  have h5 : 1 - inner ℂ a (ballInvolution a z) =
      (1 - (‖a‖ : ℂ) ^ 2) / (1 - inner ℂ a z) := by
    rw [ballInvolution, inner_sub_right, inner_smul_right, h1, h4]
    field_simp
    ring
  have h6 : ballMetricRoot a (ballInvolution a z) =
      ((1 - (‖a‖ : ℂ) ^ 2) / (1 - inner ℂ a z)) • (a - z) := by
    rw [ballInvolution, map_sub, map_smul, ballMetricRoot_self ha.le,
      ballMetricRoot_ballMetricRoot ha.le]
    match_scalars <;> field_simp
    ring
  rw [ballInvolution, h5, h6, smul_smul, inv_mul_cancel₀ (div_ne_zero ht hc), one_smul,
    sub_sub_cancel]

/-- `φ_a` is a bijection of the open unit ball. -/
theorem bijOn_ballInvolution (ha : ‖a‖ < 1) :
    BijOn (ballInvolution a) (ball 0 1) (ball 0 1) := by
  have h : ∀ z ∈ ball (0 : E) 1, ballInvolution a (ballInvolution a z) = z := fun z hz ↦
    ballInvolution_ballInvolution ha (mem_ball_zero_iff.1 hz).le
  exact ⟨mapsTo_ballInvolution ha, LeftInvOn.injOn (f₁' := ballInvolution a) h,
    fun z hz ↦ ⟨_, mapsTo_ballInvolution ha hz, h z hz⟩⟩

/-- `φ_a` is holomorphic at every point where `⟨z, a⟩ ≠ 1`; for `‖a‖ < 1` in particular near the
closed ball. -/
theorem differentiableAt_ballInvolution (hz : 1 - inner ℂ a z ≠ 0) :
    DifferentiableAt ℂ (ballInvolution a) z := by
  have h1 : DifferentiableAt ℂ (fun w : E ↦ inner ℂ a w) z := (innerSL ℂ a).differentiableAt
  exact (differentiableAt_const a).sub
    ((((differentiableAt_const 1).sub h1).inv hz).smul
      (ballMetricRoot a).differentiableAt)

/-- `φ_a` is holomorphic in the open unit ball. -/
theorem differentiableOn_ballInvolution (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (ballInvolution a) (ball 0 1) := fun _ hz ↦
  (differentiableAt_ballInvolution
    (one_sub_inner_ne_zero ha (mem_ball_zero_iff.1 hz).le)).differentiableWithinAt

/-- `φ_a` is continuous on the closed unit ball. -/
theorem continuousOn_ballInvolution (ha : ‖a‖ < 1) :
    ContinuousOn (ballInvolution a) (closedBall 0 1) := fun _ hz ↦
  (differentiableAt_ballInvolution
    (one_sub_inner_ne_zero ha (mem_closedBall_zero_iff.1 hz))).continuousAt.continuousWithinAt

/-- `|1 - ⟨φ_a w, a⟩| = (1 - ‖a‖²) / |1 - ⟨w, a⟩|`, for `a` in the ball and `w` in the closed
ball. -/
theorem norm_one_sub_inner_ballInvolution (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖1 - inner ℂ a (ballInvolution a w)‖ = (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a w‖ := by
  have ht : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h := one_sub_inner_ballInvolution (z := 0) ha.le (one_sub_inner_ne_zero ha hw) (by simp)
  rw [ballInvolution_zero_right] at h
  have h1 : (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [inner_zero_left, sub_zero, mul_one] at h
  rw [h, h1, norm_div, Complex.norm_real, Real.norm_of_nonneg ht]

/-- `U (φ_a z) = φ_{U a} (U z)` for a unitary map `U`, that is, `U ∘ φ_a ∘ U⁻¹ = φ_{U a}`. -/
theorem _root_.LinearIsometryEquiv.apply_ballInvolution {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] (U : E ≃ₗᵢ[ℂ] E') (a z : E) :
    U (ballInvolution a z) = ballInvolution (U a) (U z) := by
  simp only [ballInvolution, ballMetricRoot_apply, map_sub, map_smul, U.inner_map_map, U.norm_map]

/-- `φ_a` is the constant `a` for `‖a‖ ≥ 1`. -/
theorem ballInvolution_eq_of_one_le_norm (ha : 1 ≤ ‖a‖) (z : E) : ballInvolution a z = a := by
  simp [ballInvolution, ballMetricRoot_eq_zero_of_one_le_norm ha]

/-- **Rudin's formula** `φ_a z = (a - P_a z - s_a Q_a z) / (1 - ⟨z, a⟩)`, where
`P_a z = (⟨z, a⟩ / ‖a‖²) a` is the projection on the line of `a` (`0` for `a = 0`),
`Q_a = I - P_a` and `s_a = √(1 - ‖a‖²)`; for `‖a‖ ≤ 1` and `⟨z, a⟩ ≠ 1`. -/
theorem ballInvolution_eq_inv_smul_sub (ha : ‖a‖ ≤ 1) (h : 1 - inner ℂ a z ≠ 0) :
    ballInvolution a z = (1 - inner ℂ a z)⁻¹ • (a - (inner ℂ a z / (‖a‖ : ℂ) ^ 2) • a -
      (√(1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a z / (‖a‖ : ℂ) ^ 2) • a)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have ht : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hs : (‖a‖ : ℂ) ^ 2 = 1 - (√(1 - ‖a‖ ^ 2) : ℂ) ^ 2 := by
    have := Real.sq_sqrt ht
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by linarith : ‖a‖ ^ 2 + √(1 - ‖a‖ ^ 2) ^ 2 = 1)
  have hn : (‖a‖ : ℂ) ^ 2 ≠ 0 := by simpa using ha0
  have h1 : 1 + (√(1 - ‖a‖ ^ 2) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + √(1 - ‖a‖ ^ 2) := by positivity
    exact_mod_cast this.ne'
  rw [ballInvolution, ballMetricRoot_apply]
  rw [hs] at hn ⊢
  generalize inner ℂ a z = c at *
  generalize (√(1 - ‖a‖ ^ 2) : ℂ) = s at *
  match_scalars <;> field_simp
  ring

/-- `h ∘ φ_a` is holomorphic in the ball if `h` is. -/
theorem _root_.DifferentiableOn.comp_ballInvolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {h : E → F} (hh : DifferentiableOn ℂ h (ball 0 1)) (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (fun w ↦ h (ballInvolution a w)) (ball 0 1) :=
  hh.comp (differentiableOn_ballInvolution ha) (mapsTo_ballInvolution ha)

/-- `1 - ‖φ_z w‖² = (1 - ‖z‖²) (1 - ‖w‖²) / |1 - ⟨w, z⟩|²` is symmetric: `‖φ_z w‖ = ‖φ_w z‖`, the
pseudohyperbolic distance of `z` and `w`. -/
theorem norm_ballInvolution_comm (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖ballInvolution z w‖ = ‖ballInvolution w z‖ := by
  have h : ‖1 - inner ℂ z w‖ = ‖1 - inner ℂ w z‖ := by
    rw [← RCLike.norm_conj, map_sub, map_one, inner_conj_symm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_right_inj (a := (1 : ℝ)),
    one_sub_norm_sq_ballInvolution hz.le (one_sub_inner_ne_zero hz hw.le),
    one_sub_norm_sq_ballInvolution hw.le (one_sub_inner_ne_zero hw hz.le), h,
    mul_comm (1 - ‖z‖ ^ 2)]

/-! ### The pseudohyperbolic distance of the ball -/

variable {x y : E}

/-- `‖φ_x y‖ = 0` if and only if `x = y`, for `x`, `y` in the ball. -/
theorem norm_ballInvolution_eq_zero_iff (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖ballInvolution x y‖ = 0 ↔ x = y := by
  rw [norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ballInvolution_self hx⟩
  rw [← ballInvolution_ballInvolution hx hy.le, h, ballInvolution_zero_right]

/-- `‖φ_x y‖ ≤ (‖x‖ + ‖y‖) / (1 + ‖x‖ ‖y‖)` for `x`, `y` in the ball. -/
theorem norm_ballInvolution_le_add_div (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖ballInvolution x y‖ ≤ (‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖) := by
  have hx2 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy2 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h0 : 0 < ‖1 - inner ℂ x y‖ := norm_pos_iff.2 (one_sub_inner_ne_zero hx hy.le)
  have h1 : ‖1 - inner ℂ x y‖ ≤ 1 + ‖x‖ * ‖y‖ :=
    (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact norm_inner_le_norm _ _)
  have h2 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / (1 + ‖x‖ * ‖y‖) ^ 2 ≤
      1 - ‖ballInvolution x y‖ ^ 2 := by
    rw [one_sub_norm_sq_ballInvolution hx.le (one_sub_inner_ne_zero hx hy.le)]
    exact div_le_div_of_nonneg_left (mul_nonneg hx2 hy2) (pow_pos h0 2)
      (pow_le_pow_left₀ h0.le h1 2)
  have h3 : ((‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖)) ^ 2 =
      1 - (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / (1 + ‖x‖ * ‖y‖) ^ 2 := by
    have : 1 + ‖x‖ * ‖y‖ ≠ 0 := by positivity
    field_simp
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith

/-- `‖φ_x y‖` is invariant under the involutions: `‖φ_{φ_a x} (φ_a y)‖ = ‖φ_x y‖`. -/
theorem norm_ballInvolution_invariant (ha : ‖a‖ < 1) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) : ‖ballInvolution (ballInvolution a x) (ballInvolution a y)‖ =
      ‖ballInvolution x y‖ := by
  have hax := norm_ballInvolution_lt_one ha hx
  have hay := norm_ballInvolution_lt_one ha hy
  have h0 (z : E) (hz : ‖z‖ ≤ 1) : ‖1 - inner ℂ a z‖ ≠ 0 :=
    norm_ne_zero_iff.2 (one_sub_inner_ne_zero ha hz)
  have h1 := h0 x hx.le
  have h2 := h0 y hy.le
  have h3 : ‖1 - inner ℂ x y‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_inner_ne_zero hx hy.le)
  have h4 : 1 - ‖a‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    exact this.ne'
  have h5 : ‖1 - (‖a‖ : ℂ) ^ 2‖ = 1 - ‖a‖ ^ 2 := by
    have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    rw [show 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg this]
  have h6 : ‖1 - inner ℂ x a‖ = ‖1 - inner ℂ a x‖ := by
    rw [← RCLike.norm_conj, map_sub, map_one, inner_conj_symm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_right_inj (a := (1 : ℝ)),
    one_sub_norm_sq_ballInvolution hax.le (one_sub_inner_ne_zero hax hay.le),
    one_sub_norm_sq_ballInvolution hx.le (one_sub_inner_ne_zero hx hy.le),
    one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hx.le),
    one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hy.le),
    one_sub_inner_ballInvolution ha.le (one_sub_inner_ne_zero ha hy.le)
      (one_sub_inner_ne_zero_right ha hx.le), norm_div, norm_mul, norm_mul, h5, h6]
  field_simp

/-- **The triangle inequality of the pseudohyperbolic distance** `‖φ_x y‖` of the ball, in its
strong form: `‖φ_x z‖ ≤ (‖φ_x y‖ + ‖φ_y z‖) / (1 + ‖φ_x y‖ ‖φ_y z‖)`. -/
theorem norm_ballInvolution_triangle (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    ‖ballInvolution x z‖ ≤ (‖ballInvolution x y‖ + ‖ballInvolution y z‖) /
      (1 + ‖ballInvolution x y‖ * ‖ballInvolution y z‖) := by
  rw [← norm_ballInvolution_invariant hy hx hz, norm_ballInvolution_comm hx hy]
  exact norm_ballInvolution_le_add_div (norm_ballInvolution_lt_one hy hx)
    (norm_ballInvolution_lt_one hy hz)

/-- In the disc, `E = ℂ`, the involution of the ball is `discInvolution`. -/
theorem ballInvolution_eq_discInvolution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ballInvolution a z = discInvolution a z := by
  have h : ballMetricRoot a z = (1 - (‖a‖ : ℂ) ^ 2) * z := by
    have h2 := ballMetricRoot_self (z := a) ha.le
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    have h3 : z = (z / a) • a := by rw [smul_eq_mul, div_mul_cancel₀ _ h0]
    conv_lhs => rw [h3, map_smul, h2]
    simp only [smul_eq_mul]
    field_simp
  rw [ballInvolution, discInvolution, h, RCLike.inner_apply, smul_eq_mul, mul_comm z]
  have h0 : 1 - conj a * z ≠ 0 := by
    have := one_sub_inner_ne_zero ha hz
    rwa [RCLike.inner_apply, mul_comm] at this
  have h1 : a * conj a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
  field_simp
  linear_combination (-z) * h1

/-- In the disc, `‖φ_a z‖` is the pseudohyperbolic distance `TauCeti.pseudoHyperbolicExpr`. -/
theorem norm_ballInvolution_eq_pseudoHyperbolicExpr {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖ballInvolution a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  rw [ballInvolution_eq_discInvolution ha hz, norm_discInvolution]

/-- The unit ball of `ℂ¹`: the coordinate of `φ_a z` is `discInvolution` of the coordinates. -/
theorem ballInvolution_fin_one_apply {a z : EuclideanSpace ℂ (Fin 1)} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ 1) :
    ballInvolution a z 0 = discInvolution (a 0) (z 0) := by
  have hn (x : EuclideanSpace ℂ (Fin 1)) : ‖x 0‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  have hi (x y : EuclideanSpace ℂ (Fin 1)) : inner ℂ x y = inner ℂ (x 0) (y 0) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
  rw [← ballInvolution_eq_discInvolution ((hn a).trans_lt ha) ((hn z).trans_le hz)]
  simp only [ballInvolution, ballMetricRoot_apply, PiLp.sub_apply, PiLp.smul_apply, hi, hn]

/-- In the unit ball of `ℂ¹`, `‖φ_a z‖` is the pseudohyperbolic distance of the coordinates. -/
theorem norm_ballInvolution_fin_one {a z : EuclideanSpace ℂ (Fin 1)} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ 1) : ‖ballInvolution a z‖ = TauCeti.pseudoHyperbolicExpr (z 0) (a 0) := by
  have h (x : EuclideanSpace ℂ (Fin 1)) : ‖x‖ = ‖x 0‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  rw [h, ballInvolution_fin_one_apply ha hz, norm_discInvolution]

end AnalysisToolkit
