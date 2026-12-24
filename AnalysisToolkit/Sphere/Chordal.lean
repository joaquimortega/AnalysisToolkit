/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The chordal distance on the plane

The plane `ℂ` is read as the Riemann sphere without one point, through the stereographic projection
(`AnalysisToolkit.Sphere.Stereographic`). This file has the chordal distance, the hermitian product
of the unit vectors of `ℂ²` over two points, and the invariant probability measure.

## Main definitions

* `chordalDist z w = |z - w| / (√(1 + |z|²) √(1 + |w|²))`. It is **half** the euclidean distance in
  `ℝ³` of the points of the unit sphere (`dist_sphereOfComplex`): antipodal points are at distance
  `1`.
* `chordalCoh z w = (1 + z w̄) / (√(1 + |z|²) √(1 + |w|²))`, with
  `|chordalCoh z w|² = 1 - chordalDist z w ²`.
* `chordalMeasure`: the probability measure `dm(z) / (π (1 + |z|²)²)`.
* `chordalBall z ρ`: the open disc of the chordal distance.

## Other normalizations

* The sphere of radius `1 / (2√π)` (area `1`) and the distance
  `|z - w| / (√π √(1 + |z|²) √(1 + |w|²))`: that distance is `chordalDist z w / √π`, so its disc of
  radius `r` is the disc `chordalDist w z ≤ √π r`, of measure `π r²` if `√π r ≤ 1`
  (`chordalMeasure_setOf_chordalDist_le`).
* The distance for which antipodal points are at distance `1`, with the measure
  `dm / (π (1 + |z|²)²)`: these are `chordalDist` and `chordalMeasure`.

## Main results

* `chordalDist_triangle`, `chordalDist_le_one`, `chordalDist_eq_zero_iff`.
* `norm_chordalCoh_sq`, `norm_chordalCoh_sub_mul`, `norm_one_sub_chordalCoh_triangle_le`.

**Provenance.** `SamplingPolynomials/{Defs,Chordal}.lean` of MR3887776 (same author, Apache-2.0);
names changed (`chord`, `coh`, `sphereMeasure`, `chordDisc` there).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace AnalysisToolkit

/-- The chordal distance `|z - w| / (√(1 + |z|²) √(1 + |w|²))` on the plane: half of the euclidean
distance of the corresponding points of the unit sphere of `ℝ³`. -/
def chordalDist (z w : ℂ) : ℝ := ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))

/-- The hermitian product `(1 + z w̄) / (√(1 + |z|²) √(1 + |w|²))` of the unit vectors
`(1, z) / √(1 + |z|²)` and `(1, w) / √(1 + |w|²)` of `ℂ²`. -/
def chordalCoh (z w : ℂ) : ℂ :=
  (1 + z * conj w) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) : ℝ)

/-- The open disc of center `z` and radius `ρ` for the chordal distance. -/
def chordalBall (z : ℂ) (ρ : ℝ) : Set ℂ := {w | chordalDist w z < ρ}

/-- A point is in the chordal disc if its distance to the centre is less than the radius. -/
@[simp]
theorem mem_chordalBall {z w : ℂ} {ρ : ℝ} : w ∈ chordalBall z ρ ↔ chordalDist w z < ρ := Iff.rfl

/-- The chordal distance of a point to itself vanishes. -/
@[simp]
theorem chordalDist_self (z : ℂ) : chordalDist z z = 0 := by simp [chordalDist]

/-- The rotation invariant probability measure `dm(z) / (π (1 + |z|²)²)` on the plane. -/
def chordalMeasure : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2))

/-- `1 + |z|²` is positive. -/
private lemma one_add_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

/-- `√(1 + |z|²)` is positive. -/
private lemma sqrt_one_add_pos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (one_add_pos z)

/-- `√(1 + |z|²)`, as a complex number, is not zero. -/
private lemma sqrt_ne (z : ℂ) : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (sqrt_one_add_pos z).ne'

/-- `√(1 + |z|²)² = 1 + z z̄`. -/
private lemma sqrt_one_add_mul_self (z : ℂ) :
    ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) * (√(1 + ‖z‖ ^ 2) : ℝ) = 1 + z * conj z := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_add_pos z).le, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- `chordalCoh` is hermitian. -/
theorem conj_chordalCoh (z w : ℂ) : conj (chordalCoh z w) = chordalCoh w z := by
  simp only [chordalCoh, map_div₀, map_add, map_one, map_mul, Complex.conj_conj,
    Complex.conj_ofReal]
  rw [mul_comm (conj z), mul_comm (√(1 + ‖z‖ ^ 2))]

/-- `chordalCoh z z = 1`. -/
theorem chordalCoh_self (z : ℂ) : chordalCoh z z = 1 := by
  rw [chordalCoh, Complex.ofReal_mul, sqrt_one_add_mul_self]
  refine div_self fun h ↦ ?_
  rw [← sqrt_one_add_mul_self, mul_self_eq_zero] at h
  exact sqrt_ne z h

/-- `|chordalCoh z w|² = 1 - (chordalDist z w)²`. -/
theorem norm_chordalCoh_sq (z w : ℂ) : ‖chordalCoh z w‖ ^ 2 = 1 - chordalDist z w ^ 2 := by
  have h : ‖1 + z * conj w‖ ^ 2 + ‖z - w‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h0 : 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by positivity
  rw [chordalCoh, chordalDist, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_pow,
    div_pow, mul_pow, Real.sq_sqrt (one_add_pos z).le, Real.sq_sqrt (one_add_pos w).le,
    eq_sub_iff_add_eq,
    ← add_div, h, div_self h0.ne']

/-- `|chordalCoh z w| ≤ 1`. -/
theorem norm_chordalCoh_le_one (z w : ℂ) : ‖chordalCoh z w‖ ≤ 1 := by
  have := norm_chordalCoh_sq z w
  nlinarith [norm_nonneg (chordalCoh z w), sq_nonneg (chordalDist z w)]

/-- `chordalCoh` is continuous. -/
theorem continuous_chordalCoh : Continuous fun p : ℂ × ℂ ↦ chordalCoh p.1 p.2 := by
  unfold chordalCoh
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  exact Complex.ofReal_ne_zero.2 (mul_pos (sqrt_one_add_pos _) (sqrt_one_add_pos _)).ne'

/-- The chordal distance is nonnegative. -/
theorem chordalDist_nonneg (z w : ℂ) : 0 ≤ chordalDist z w := by
  unfold chordalDist
  positivity

/-- The chordal distance is symmetric. -/
theorem chordalDist_comm (z w : ℂ) : chordalDist z w = chordalDist w z := by
  rw [chordalDist, chordalDist, norm_sub_rev, mul_comm]

/-- The square of the chordal distance. -/
theorem chordalDist_sq_eq (z w : ℂ) :
    chordalDist z w ^ 2 = ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [chordalDist, div_pow, mul_pow, Real.sq_sqrt (one_add_pos z).le,
    Real.sq_sqrt (one_add_pos w).le]

/-- The chordal distance is at most the euclidean one. -/
theorem chordalDist_le_norm (z w : ℂ) : chordalDist z w ≤ ‖z - w‖ := by
  have h : ∀ z : ℂ, 1 ≤ √(1 + ‖z‖ ^ 2) := fun z ↦
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (h z) (h w))

/-- The chordal distance is at most one. -/
theorem chordalDist_le_one (z w : ℂ) : chordalDist z w ≤ 1 := by
  have := norm_chordalCoh_sq z w
  nlinarith [chordalDist_nonneg z w, sq_nonneg ‖chordalCoh z w‖]

/-- The chordal distance separates points. -/
theorem chordalDist_eq_zero_iff {z w : ℂ} : chordalDist z w = 0 ↔ z = w := by
  rw [chordalDist, div_eq_zero_iff, or_iff_left (mul_pos (sqrt_one_add_pos _) (sqrt_one_add_pos
    _)).ne', norm_eq_zero,
    sub_eq_zero]

/-- The chordal distance is continuous. -/
theorem continuous_chordalDist : Continuous fun p : ℂ × ℂ ↦ chordalDist p.1 p.2 := by
  unfold chordalDist
  exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦
    (mul_pos (sqrt_one_add_pos _) (sqrt_one_add_pos _)).ne'

/-- The discs of the chordal distance are open. -/
theorem isOpen_chordalBall (z : ℂ) (ρ : ℝ) : IsOpen (chordalBall z ρ) :=
  isOpen_lt (continuous_chordalDist.comp (continuous_id.prodMk continuous_const)) continuous_const

/-- The discs of the chordal distance are measurable. -/
theorem measurableSet_chordalBall (z : ℂ) (ρ : ℝ) : MeasurableSet (chordalBall z ρ) :=
  measurableSet_lt (continuous_chordalDist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

/-- The defect of multiplicativity of `chordalCoh`. -/
theorem norm_chordalCoh_sub_mul (z u w : ℂ) :
    ‖chordalCoh z w - chordalCoh z u * chordalCoh u w‖ = chordalDist z u * chordalDist u w := by
  have h : chordalCoh z w - chordalCoh z u * chordalCoh u w = (z - u) * conj (w - u) /
      ((√(1 + ‖z‖ ^ 2) * √(1 + ‖u‖ ^ 2)) * (√(1 + ‖u‖ ^ 2) * √(1 + ‖w‖ ^ 2)) : ℝ) := by
    have h1 := sqrt_ne z
    have h2 := sqrt_ne u
    have h3 := sqrt_ne w
    have h4 := sqrt_one_add_mul_self u
    simp only [chordalCoh, Complex.ofReal_mul, map_sub]
    field_simp
    rw [sq, h4]
    ring
  rw [h, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
    Complex.norm_conj, norm_sub_rev w u, chordalDist, chordalDist, div_mul_div_comm]

/-- The triangle inequality for the chordal distance. -/
theorem chordalDist_triangle (z u w : ℂ) : chordalDist z w ≤ chordalDist z u + chordalDist u w := by
  have hd : ∀ a b : ℂ, chordalDist a b = ‖(a - b) /
      (√(1 + ‖a‖ ^ 2) * √(1 + ‖b‖ ^ 2) : ℝ)‖ := fun a b ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), chordalDist]
  have h : (z - w) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) : ℝ) =
      (z - u) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖u‖ ^ 2) : ℝ) * chordalCoh w u -
        (w - u) / (√(1 + ‖w‖ ^ 2) * √(1 + ‖u‖ ^ 2) : ℝ) * chordalCoh z u := by
    have h1 := sqrt_ne z
    have h2 := sqrt_ne u
    have h3 := sqrt_ne w
    have h4 := sqrt_one_add_mul_self u
    simp only [chordalCoh, Complex.ofReal_mul]
    field_simp
    rw [sq, h4]
    ring
  rw [hd z w, h, chordalDist_comm u w]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← hd, ← hd]
  exact add_le_add (mul_le_of_le_one_right (chordalDist_nonneg _ _) (norm_chordalCoh_le_one _ _))
    (mul_le_of_le_one_right (chordalDist_nonneg _ _) (norm_chordalCoh_le_one _ _))

/-- The product of `chordalCoh` around a triangle is close to one. -/
theorem norm_one_sub_chordalCoh_triangle_le (x y w : ℂ) :
    ‖1 - chordalCoh x y * chordalCoh y w * chordalCoh w x‖ ≤ 2 * (chordalDist x y ^ 2 + chordalDist
      x w ^ 2) := by
  have h1 : chordalCoh x w * chordalCoh w x = 1 - (chordalDist x w : ℂ) ^ 2 := by
    rw [← conj_chordalCoh x w, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chordalCoh_sq]
    push_cast
    rfl
  have h2 : 1 - chordalCoh x y * chordalCoh y w * chordalCoh w x =
      (chordalDist x w : ℂ) ^ 2 + (chordalCoh x w - chordalCoh x y * chordalCoh y w) * chordalCoh w
        x := by
    linear_combination -h1
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_chordalCoh_sub_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 := chordalDist_triangle y x w
  rw [chordalDist_comm y x] at h3
  have h4 : chordalDist x y * chordalDist y w * ‖chordalCoh w x‖ ≤ chordalDist x y * (chordalDist x
    y + chordalDist x w) :=
    (mul_le_of_le_one_right (mul_nonneg (chordalDist_nonneg _ _) (chordalDist_nonneg _ _))
      (norm_chordalCoh_le_one _ _)).trans (mul_le_mul_of_nonneg_left h3 (chordalDist_nonneg _ _))
  nlinarith [sq_nonneg (chordalDist x y - chordalDist x w), sq_nonneg (chordalDist x y),
    sq_nonneg (chordalDist x w)]


end AnalysisToolkit
