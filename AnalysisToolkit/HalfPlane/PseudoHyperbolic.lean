/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# The pseudohyperbolic distance of the upper half-plane

`pseudoHyperbolicHalfPlane z w = |(z - w) / (z - w̄)|`, for complex numbers `z`, `w`. It means
something for two points of the upper half-plane, or for two points of the lower one. The upper
half-plane is the set `UpperHalfPlane.upperHalfPlaneSet = {z | 0 < z.im}` of Mathlib.

## Main definitions

* `pseudoHyperbolicHalfPlane z w`: the pseudohyperbolic distance.
* `halfPlaneOfDisc a w = (a - ā w) / (1 - w)`: the conformal map of the unit disc onto the upper
  half-plane that sends `0` to `a`; its inverse is `z ↦ (z - a) / (z - ā)`.

## Main results

* `pseudoHyperbolicHalfPlane_coe`: it is `tanh (d / 2)`, with `d` the distance of Mathlib's `ℍ`.
* `pseudoHyperbolicExpr_sub_div_sub_conj`, `pseudoHyperbolicHalfPlane_halfPlaneOfDisc`: the
  maps above
  carry it to the pseudohyperbolic distance `TauCeti.pseudoHyperbolicExpr` of the unit disc.
* `one_sub_pseudoHyperbolicHalfPlane_sq`: `1 - ρ(z, w)² = 4 Im z Im w / |z - w̄|²`.
* `pseudoHyperbolicHalfPlane_le_add_div`: the strong triangle inequality.
* `div_le_pseudoHyperbolicHalfPlane`: Euclidean separation gives pseudohyperbolic separation in a
  horizontal strip.

**Provenance.** `OrtegaCerdaSeip/Products/Blaschke.lean` of MR2500512 (there `pseudoHyp`,
`moebiusUpper`) and `InterpolationConstant/HalfPlane.lean` of MR2036925 (there `pdist`, `ofDisc`),
same author, Apache-2.0. Changes: one definition for both; the relations with Mathlib and Tau Ceti
and the strong form of the triangle inequality are new.
-/

@[expose] public noncomputable section

open Complex Set UpperHalfPlane
open scoped ComplexConjugate

namespace AnalysisToolkit

open TauCeti (pseudoHyperbolicExpr)

variable {a z w v : ℂ}

/-! ## Reflected points -/

/-- `z - w̄ ≠ 0` if `Im z + Im w > 0`; in particular if one of the two points is in the open upper
half-plane and the other in the closed one. -/
theorem sub_conj_ne_zero_of_im_add_pos (h : 0 < z.im + w.im) : z - conj w ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.im h0
  simp only [sub_im, conj_im, sub_neg_eq_add, zero_im] at this
  exact h.ne' this

/-- `|z - w̄| = |w - z̄|`. -/
theorem norm_sub_conj_comm (z w : ℂ) : ‖z - conj w‖ = ‖w - conj z‖ := by
  rw [← RCLike.norm_conj, map_sub, conj_conj, norm_sub_rev]

/-- `|z - z̄| = 2 |Im z|`. -/
theorem norm_sub_conj_self (z : ℂ) : ‖z - conj z‖ = 2 * |z.im| := by
  rw [sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_two]

/-- `|z - w̄|² - |z - w|² = 4 Im z Im w`. -/
theorem norm_sub_conj_sq_sub_norm_sub_sq (z w : ℂ) :
    ‖z - conj w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * z.im * w.im := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, conj_re, sub_im, conj_im]
  ring

/-- `Im z + Im w ≤ |z - w̄|`. -/
theorem add_im_le_norm_sub_conj (z w : ℂ) : z.im + w.im ≤ ‖z - conj w‖ := by
  simpa using Complex.im_le_norm (z - conj w)

/-! ## The pseudohyperbolic distance -/

/-- The pseudohyperbolic distance `|(z - w) / (z - w̄)|` of the upper half-plane, for complex
numbers. For two points in opposite half-planes it is at least `1`, or `0` if `w = z̄`. -/
def pseudoHyperbolicHalfPlane (z w : ℂ) : ℝ := ‖(z - w) / (z - conj w)‖

/-- `ρ(z, w) = |z - w| / |z - w̄|`. -/
theorem pseudoHyperbolicHalfPlane_eq_div (z w : ℂ) :
    pseudoHyperbolicHalfPlane z w = ‖z - w‖ / ‖z - conj w‖ :=
  norm_div _ _

/-- The pseudohyperbolic distance is nonnegative. -/
theorem pseudoHyperbolicHalfPlane_nonneg (z w : ℂ) : 0 ≤ pseudoHyperbolicHalfPlane z w :=
  norm_nonneg _

/-- The pseudohyperbolic distance of a point to itself is `0`. -/
@[simp]
theorem pseudoHyperbolicHalfPlane_self (z : ℂ) : pseudoHyperbolicHalfPlane z z = 0 := by
  simp [pseudoHyperbolicHalfPlane]

/-- The pseudohyperbolic distance is symmetric. -/
theorem pseudoHyperbolicHalfPlane_comm (z w : ℂ) :
    pseudoHyperbolicHalfPlane z w = pseudoHyperbolicHalfPlane w z := by
  rw [pseudoHyperbolicHalfPlane_eq_div, pseudoHyperbolicHalfPlane_eq_div, norm_sub_rev,
    norm_sub_conj_comm]

/-- The pseudohyperbolic distance is invariant under reflection of both points in the real line. -/
@[simp]
theorem pseudoHyperbolicHalfPlane_conj (z w : ℂ) :
    pseudoHyperbolicHalfPlane (conj z) (conj w) = pseudoHyperbolicHalfPlane z w := by
  rw [pseudoHyperbolicHalfPlane, ← map_sub, ← map_sub, ← map_div₀, RCLike.norm_conj,
    pseudoHyperbolicHalfPlane]

/-- `1 - ρ(z, w)² = 4 Im z Im w / |z - w̄|²` if `z ≠ w̄`. -/
theorem one_sub_pseudoHyperbolicHalfPlane_sq (h : z - conj w ≠ 0) :
    1 - pseudoHyperbolicHalfPlane z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  have : ‖z - conj w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  rw [pseudoHyperbolicHalfPlane_eq_div, div_pow, one_sub_div this,
    norm_sub_conj_sq_sub_norm_sub_sq]

/-- `ρ(z, w) = 0` if and only if `z = w`, for two points with `z ≠ w̄`. -/
theorem pseudoHyperbolicHalfPlane_eq_zero_iff (h : z - conj w ≠ 0) :
    pseudoHyperbolicHalfPlane z w = 0 ↔ z = w := by
  rw [pseudoHyperbolicHalfPlane, norm_eq_zero, div_eq_zero_iff, or_iff_left h, sub_eq_zero]

/-- The pseudohyperbolic distance of two distinct points of the upper half-plane is positive. -/
theorem pseudoHyperbolicHalfPlane_pos (hz : 0 < z.im) (hw : 0 < w.im) (h : z ≠ w) :
    0 < pseudoHyperbolicHalfPlane z w :=
  norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 h) (sub_conj_ne_zero_of_im_add_pos (add_pos hz hw)))

/-- The pseudohyperbolic distance of two points of the closed upper half-plane is at most `1`. -/
theorem pseudoHyperbolicHalfPlane_le_one (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    pseudoHyperbolicHalfPlane z w ≤ 1 := by
  rw [pseudoHyperbolicHalfPlane_eq_div]
  refine div_le_one_of_le₀ (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 (norm_nonneg _)
  nlinarith [norm_sub_conj_sq_sub_norm_sub_sq z w, mul_nonneg hz hw]

/-- The pseudohyperbolic distance of two points of the open upper half-plane is less than `1`. -/
theorem pseudoHyperbolicHalfPlane_lt_one (hz : 0 < z.im) (hw : 0 < w.im) :
    pseudoHyperbolicHalfPlane z w < 1 := by
  simpa only [pseudoHyperbolicHalfPlane, discCoordinate_def] using
    norm_discCoordinate_lt_one ⟨w, hw⟩ ⟨z, hz⟩

/-- The pseudohyperbolic distance of a point `x` of the real line to a point that is not real is
`1`. -/
theorem pseudoHyperbolicHalfPlane_ofReal_left (x : ℝ) (hw : w.im ≠ 0) :
    pseudoHyperbolicHalfPlane x w = 1 := by
  have h : ‖(x : ℂ) - conj w‖ = ‖(x : ℂ) - w‖ := by
    rw [← RCLike.norm_conj, map_sub, conj_conj, conj_ofReal]
  rw [pseudoHyperbolicHalfPlane_eq_div, h, div_self]
  refine norm_ne_zero_iff.2 fun h0 ↦ hw ?_
  simpa using congrArg Complex.im h0

/-- On Mathlib's upper half-plane `ℍ` the pseudohyperbolic distance is `tanh (d(z, w) / 2)`. -/
theorem pseudoHyperbolicHalfPlane_coe (z w : ℍ) :
    pseudoHyperbolicHalfPlane z w = Real.tanh (dist z w / 2) := by
  rw [← norm_discCoordinate, discCoordinate_def, pseudoHyperbolicHalfPlane]

/-! ## Comparison with the unit disc -/

/-- The conformal map `w ↦ (a - ā w) / (1 - w)` from the unit disc onto the upper half-plane that
sends `0` to `a`, for `Im a > 0`. For `a = i` it is `w ↦ i (1 + w) / (1 - w)`. It is the inverse of
Tau Ceti's `UpperHalfPlane.discCoordinate`, as a map of complex numbers. -/
def halfPlaneOfDisc (a w : ℂ) : ℂ := (a - conj a * w) / (1 - w)

/-- `halfPlaneOfDisc a` sends `0` to `a`. -/
@[simp]
theorem halfPlaneOfDisc_zero (a : ℂ) : halfPlaneOfDisc a 0 = a := by
  simp [halfPlaneOfDisc]

/-- `halfPlaneOfDisc i` is the inverse Cayley transform `w ↦ i (1 + w) / (1 - w)`. -/
theorem halfPlaneOfDisc_I (w : ℂ) : halfPlaneOfDisc I w = I * (1 + w) / (1 - w) := by
  rw [halfPlaneOfDisc, conj_I]
  ring

/-- `halfPlaneOfDisc a` maps the unit disc into the upper half-plane if `Im a > 0`. -/
theorem im_halfPlaneOfDisc_pos (ha : 0 < a.im) (hw : ‖w‖ < 1) : 0 < (halfPlaneOfDisc a w).im := by
  have h := ((discCoordinateHomeomorph ⟨a, ha⟩).symm (.mk w hw)).im_pos
  rwa [← UpperHalfPlane.coe_im, coe_discCoordinateHomeomorph_symm_apply] at h

/-- `halfPlaneOfDisc a` is holomorphic in the unit disc. -/
theorem differentiableOn_halfPlaneOfDisc (a : ℂ) :
    DifferentiableOn ℂ (halfPlaneOfDisc a) (Metric.ball 0 1) := by
  refine fun w hw ↦ DifferentiableAt.differentiableWithinAt ?_
  have h1 : 1 - w ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    simp at hw
  unfold halfPlaneOfDisc
  fun_prop (disch := exact h1)

/-- `halfPlaneOfDisc a ((z - a) / (z - ā)) = z` in the upper half-plane. -/
theorem halfPlaneOfDisc_div (ha : 0 < a.im) (hz : 0 < z.im) :
    halfPlaneOfDisc a ((z - a) / (z - conj a)) = z := by
  have h := congrArg UpperHalfPlane.coe
    ((discCoordinateHomeomorph ⟨a, ha⟩).symm_apply_apply ⟨z, hz⟩)
  rwa [coe_discCoordinateHomeomorph_symm_apply, coe_discCoordinateHomeomorph_apply,
    discCoordinate_def] at h

/-- `(z - a) / (z - ā) = w` for `z = halfPlaneOfDisc a w`, in the unit disc. -/
theorem halfPlaneOfDisc_sub_div (ha : 0 < a.im) (hw : ‖w‖ < 1) :
    (halfPlaneOfDisc a w - a) / (halfPlaneOfDisc a w - conj a) = w := by
  have h := discCoordinate_discCoordinateHomeomorph_symm ⟨a, ha⟩ (.mk w hw)
  rwa [discCoordinate_def, coe_discCoordinateHomeomorph_symm_apply] at h

/-- `halfPlaneOfDisc a` is a bijection of the unit disc onto the upper half-plane if `Im a > 0`.
The case `a = i` is `TauCeti.bijOn_I_mul_one_add_div_one_sub_ball`. -/
theorem bijOn_halfPlaneOfDisc (ha : 0 < a.im) :
    BijOn (halfPlaneOfDisc a) (Metric.ball 0 1) upperHalfPlaneSet := by
  refine InvOn.bijOn (f' := fun z ↦ (z - a) / (z - conj a))
    ⟨fun w hw ↦ halfPlaneOfDisc_sub_div ha (mem_ball_zero_iff.1 hw),
      fun z hz ↦ halfPlaneOfDisc_div ha hz⟩
    (fun w hw ↦ im_halfPlaneOfDisc_pos ha (mem_ball_zero_iff.1 hw))
    fun z hz ↦ mem_ball_zero_iff.2 (pseudoHyperbolicHalfPlane_lt_one hz ha)

/-- The conformal map `z ↦ (z - a) / (z - ā)` of the upper half-plane onto the unit disc carries the
pseudohyperbolic distance to that of the disc. For `a = i` this is the Cayley transform. -/
theorem pseudoHyperbolicExpr_sub_div_sub_conj (ha : 0 < a.im) (hz : 0 < z.im) (hw : 0 < w.im) :
    pseudoHyperbolicExpr ((z - a) / (z - conj a)) ((w - a) / (w - conj a)) =
      pseudoHyperbolicHalfPlane z w := by
  have h1 : z - conj a ≠ 0 := sub_conj_ne_zero_of_im_add_pos (add_pos hz ha)
  have h2 : w - conj a ≠ 0 := sub_conj_ne_zero_of_im_add_pos (add_pos hw ha)
  have h3 : conj w - a ≠ 0 := fun h ↦ h2 (by simpa using congrArg conj h)
  have h5 : a - conj a ≠ 0 := sub_conj_ne_zero_of_im_add_pos (add_pos ha ha)
  have e1 : (z - a) / (z - conj a) - (w - a) / (w - conj a) =
      (z - w) * (a - conj a) / ((z - conj a) * (w - conj a)) := by
    field_simp
    ring
  have e2 : 1 - conj ((w - a) / (w - conj a)) * ((z - a) / (z - conj a)) =
      (conj w - z) * (a - conj a) / ((conj w - a) * (z - conj a)) := by
    rw [map_div₀, map_sub, map_sub, conj_conj]
    field_simp
    ring
  have e3 : ‖conj w - a‖ = ‖w - conj a‖ := by
    rw [← RCLike.norm_conj, map_sub, conj_conj]
  have e4 : ‖conj w - z‖ = ‖z - conj w‖ := norm_sub_rev _ _
  have n1 := norm_ne_zero_iff.2 h1
  have n2 := norm_ne_zero_iff.2 h2
  have n4 := norm_ne_zero_iff.2 (sub_conj_ne_zero_of_im_add_pos (add_pos hz hw))
  have n5 := norm_ne_zero_iff.2 h5
  rw [TauCeti.pseudoHyperbolicExpr_def, e1, e2, pseudoHyperbolicHalfPlane]
  simp only [norm_div, norm_mul, e3, e4]
  field_simp

/-- `halfPlaneOfDisc a` carries the pseudohyperbolic distance of the unit disc to that of the upper
half-plane. For `a = i` this is the inverse Cayley transform. -/
theorem pseudoHyperbolicHalfPlane_halfPlaneOfDisc (ha : 0 < a.im) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoHyperbolicHalfPlane (halfPlaneOfDisc a z) (halfPlaneOfDisc a w) =
      pseudoHyperbolicExpr z w := by
  rw [← pseudoHyperbolicExpr_sub_div_sub_conj ha (im_halfPlaneOfDisc_pos ha hz)
    (im_halfPlaneOfDisc_pos ha hw), halfPlaneOfDisc_sub_div ha hz, halfPlaneOfDisc_sub_div ha hw]

/-! ## The triangle inequality and separation -/

/-- The strong triangle inequality `ρ(z, v) ≤ (ρ(z, w) + ρ(w, v)) / (1 + ρ(z, w) ρ(w, v))` in the
upper half-plane. -/
theorem pseudoHyperbolicHalfPlane_le_add_div (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im) :
    pseudoHyperbolicHalfPlane z v ≤
      (pseudoHyperbolicHalfPlane z w + pseudoHyperbolicHalfPlane w v) /
        (1 + pseudoHyperbolicHalfPlane z w * pseudoHyperbolicHalfPlane w v) := by
  rw [← pseudoHyperbolicExpr_sub_div_sub_conj hw hz hv, pseudoHyperbolicHalfPlane_comm w v]
  exact TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul_of_norm_lt_one
    (pseudoHyperbolicHalfPlane_lt_one hz hw) (pseudoHyperbolicHalfPlane_lt_one hv hw)

/-- The triangle inequality for the pseudohyperbolic distance in the upper half-plane. -/
theorem pseudoHyperbolicHalfPlane_triangle (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im) :
    pseudoHyperbolicHalfPlane z v ≤
      pseudoHyperbolicHalfPlane z w + pseudoHyperbolicHalfPlane w v := by
  have h1 := pseudoHyperbolicHalfPlane_nonneg z w
  have h2 := pseudoHyperbolicHalfPlane_nonneg w v
  exact (pseudoHyperbolicHalfPlane_le_add_div hz hw hv).trans
    (div_le_self (add_nonneg h1 h2) (le_add_of_nonneg_right (mul_nonneg h1 h2)))

/-- Euclidean separation gives pseudohyperbolic separation in a horizontal strip: if `|z - w| ≥ d`
and `|Im w| ≤ A`, then `ρ(z, w) ≥ d / (d + 2A)`, unless `z = w̄`. -/
theorem div_le_pseudoHyperbolicHalfPlane {d A : ℝ} (hd : 0 ≤ d) (hzw : d ≤ ‖z - w‖)
    (h : z - conj w ≠ 0) (hA : |w.im| ≤ A) : d / (d + 2 * A) ≤ pseudoHyperbolicHalfPlane z w := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have htri : ‖z - conj w‖ ≤ ‖z - w‖ + 2 * A := by
    refine (norm_sub_le_norm_sub_add_norm_sub z w (conj w)).trans ?_
    rw [norm_sub_conj_self]
    linarith
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_div]
    exact pseudoHyperbolicHalfPlane_nonneg _ _
  rw [pseudoHyperbolicHalfPlane_eq_div, div_le_div_iff₀ (by positivity) (norm_pos_iff.2 h)]
  nlinarith

end AnalysisToolkit
