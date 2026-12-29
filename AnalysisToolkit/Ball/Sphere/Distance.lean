/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The non-isotropic distance of the unit sphere of a complex space

## Main definitions

* `AnalysisToolkit.nonisotropicDist ζ ξ = |1 - ⟨ξ, ζ⟩|^(1/2)`.
* `AnalysisToolkit.NonisotropicSphere E`: the unit sphere of `E`, as a metric space with this
  distance.

## Main results

* `sqrt_norm_one_sub_inner_triangle`, `nonisotropicDist_triangle`: the triangle inequality, on the
  closed ball and on the sphere.
* `norm_sub_le_nonisotropicDist`, `sq_nonisotropicDist_le_norm_sub`: `‖ζ - ξ‖ ≤ √2 d(ζ, ξ)` and
  `d(ζ, ξ)² ≤ ‖ζ - ξ‖`; the topology is the usual one.
* `NonisotropicSphere.ball_eq`: the balls are the sets `{ζ | |1 - ⟨ζ, η⟩| < r²}`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open Metric Set

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The non-isotropic distance `|1 - ⟨ξ, ζ⟩|^(1/2)` of two points of the unit sphere. -/
def nonisotropicDist (ζ ξ : sphere (0 : E) 1) : ℝ := √‖1 - inner ℂ (ζ : E) ξ‖

/-- `d(ζ, ξ) ≥ 0`. -/
theorem nonisotropicDist_nonneg (ζ ξ : sphere (0 : E) 1) : 0 ≤ nonisotropicDist ζ ξ :=
  Real.sqrt_nonneg _

/-- `d(ζ, ξ)² = |1 - ⟨ξ, ζ⟩|`. -/
theorem sq_nonisotropicDist (ζ ξ : sphere (0 : E) 1) :
    nonisotropicDist ζ ξ ^ 2 = ‖1 - inner ℂ (ζ : E) ξ‖ :=
  Real.sq_sqrt (norm_nonneg _)

private theorem inner_self_sphere (ζ : sphere (0 : E) 1) : inner ℂ (ζ : E) ζ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere]
  simp

/-- `d(ζ, ζ) = 0`. -/
@[simp]
theorem nonisotropicDist_self (ζ : sphere (0 : E) 1) : nonisotropicDist ζ ζ = 0 := by
  rw [nonisotropicDist, inner_self_sphere, sub_self, norm_zero, Real.sqrt_zero]

/-- The distance is symmetric. -/
theorem nonisotropicDist_comm (ζ ξ : sphere (0 : E) 1) :
    nonisotropicDist ζ ξ = nonisotropicDist ξ ζ := by
  have h : ‖1 - inner ℂ (ζ : E) ξ‖ = ‖1 - inner ℂ (ξ : E) ζ‖ := by
    rw [← RCLike.norm_conj, map_sub, map_one, inner_conj_symm]
  rw [nonisotropicDist, nonisotropicDist, h]

/-- `‖ζ - ξ‖ ≤ √2 d(ζ, ξ)`. -/
theorem norm_sub_le_nonisotropicDist (ζ ξ : sphere (0 : E) 1) :
    ‖(ζ : E) - ξ‖ ≤ √2 * nonisotropicDist ζ ξ := by
  have h1 : ‖(ζ : E) - ξ‖ ^ 2 = 2 * (1 - inner ℂ (ζ : E) ξ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.one_re]
    ring
  have h2 : ‖(ζ : E) - ξ‖ ^ 2 ≤ (√2 * nonisotropicDist ζ ξ) ^ 2 := by
    rw [h1, mul_pow, Real.sq_sqrt zero_le_two, sq_nonisotropicDist]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two
  exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (nonisotropicDist_nonneg _ _))

/-- **The triangle inequality on the closed ball** for `|1 - ⟨y, x⟩|^(1/2)`:
`√‖1 - ⟨z, x⟩‖ ≤ √‖1 - ⟨y, x⟩‖ + √‖1 - ⟨z, y⟩‖` for `x`, `y`, `z` of norm at most `1`, where
`⟨y, x⟩` is `inner ℂ x y`. On the sphere this is `nonisotropicDist_triangle`. -/
theorem sqrt_norm_one_sub_inner_triangle {x y z : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) :
    √‖1 - inner ℂ x z‖ ≤ √‖1 - inner ℂ x y‖ + √‖1 - inner ℂ y z‖ := by
  set A := ‖1 - inner ℂ x y‖
  set B := ‖1 - inner ℂ y z‖
  set t := 1 - ‖y‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by nlinarith [norm_nonneg y]
  have hyy : inner ℂ y y = 1 - (t : ℂ) := by
    rw [ht]; push_cast; rw [sub_sub_cancel]; exact inner_self_eq_norm_sq_to_K y
  have h1 (u v : E) (hu : ‖u‖ ≤ 1) : ‖u - v‖ ^ 2 ≤ 2 * ‖1 - inner ℂ u v‖ - (1 - ‖v‖ ^ 2) := by
    have h := Complex.re_le_norm (1 - inner ℂ u v)
    rw [Complex.sub_re, Complex.one_re] at h
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
    nlinarith [norm_nonneg u]
  have hA := h1 x y hx
  have hB := h1 z y hz
  rw [show ‖1 - inner ℂ z y‖ = B by
    rw [← RCLike.norm_conj, map_sub, map_one, inner_conj_symm]] at hB
  have hid : 1 - inner ℂ x z = (1 - inner ℂ x y) + (1 - inner ℂ y z)
      - (inner ℂ (x - y) (z - y) + t) := by
    simp only [inner_sub_left, inner_sub_right, hyy]; ring
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  -- Cauchy–Schwarz in the plane
  have hCS : ‖x - y‖ * ‖z - y‖ + t ≤ 2 * (√A * √B) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    have h2 : (‖x - y‖ * ‖z - y‖ + t) ^ 2 ≤ (‖x - y‖ ^ 2 + t) * (‖z - y‖ ^ 2 + t) := by
      nlinarith [mul_nonneg ht0 (sq_nonneg (‖x - y‖ - ‖z - y‖))]
    refine h2.trans ((mul_le_mul (by linarith : _ ≤ 2 * A) (by linarith : _ ≤ 2 * B)
      (by positivity) (by positivity)).trans_eq (by ring))
  have h3 : ‖1 - inner ℂ x z‖ ≤ A + B + 2 * (√A * √B) := by
    rw [hid]
    refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    refine (norm_add_le _ _).trans (le_trans ?_ hCS)
    rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    exact add_le_add_left (norm_inner_le_norm _ _) _
  refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans_eq ?_⟩
  rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring

/-- The triangle inequality of the non-isotropic distance. -/
theorem nonisotropicDist_triangle (ζ η ξ : sphere (0 : E) 1) :
    nonisotropicDist ζ ξ ≤ nonisotropicDist ζ η + nonisotropicDist η ξ :=
  sqrt_norm_one_sub_inner_triangle (norm_eq_of_mem_sphere ζ).le (norm_eq_of_mem_sphere η).le
    (norm_eq_of_mem_sphere ξ).le

/-- `d(ζ, ξ)² ≤ ‖ζ - ξ‖`; with `norm_sub_le_nonisotropicDist` it compares the two distances. -/
theorem sq_nonisotropicDist_le_norm_sub (ζ ξ : sphere (0 : E) 1) :
    nonisotropicDist ζ ξ ^ 2 ≤ ‖(ζ : E) - ξ‖ := by
  have h : 1 - inner ℂ (ζ : E) ξ = inner ℂ (ζ : E) ((ζ : E) - ξ) := by
    rw [inner_sub_right, inner_self_sphere]
  rw [sq_nonisotropicDist, h]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_eq_of_mem_sphere, one_mul])

/-- The unit sphere of `E`, to be given the non-isotropic distance instead of the distance of
`E`. -/
def NonisotropicSphere (E : Type*) [NormedAddCommGroup E] : Type _ :=
  sphere (0 : E) 1

namespace NonisotropicSphere

/-- The topology of `NonisotropicSphere E` is that of the unit sphere of `E`. -/
instance instTopologicalSpace : TopologicalSpace (NonisotropicSphere E) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : E) 1))

/-- The measurable space of `NonisotropicSphere E` is that of the unit sphere of `E`. -/
instance instMeasurableSpace [MeasurableSpace E] : MeasurableSpace (NonisotropicSphere E) :=
  inferInstanceAs (MeasurableSpace (sphere (0 : E) 1))

/-- The measurable sets of `NonisotropicSphere E` are the Borel sets. -/
instance instBorelSpace [MeasurableSpace E] [BorelSpace E] : BorelSpace (NonisotropicSphere E) :=
  inferInstanceAs (BorelSpace (sphere (0 : E) 1))

/-- The open sets of the sphere are the open sets of the non-isotropic distance. -/
theorem isOpen_iff_nonisotropicDist (s : Set (sphere (0 : E) 1)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, nonisotropicDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hs x hx
    refine ⟨ε / √2, by positivity, fun y hy ↦ h ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    refine (norm_sub_le_nonisotropicDist y x).trans_lt ?_
    rw [nonisotropicDist_comm]
    rwa [lt_div_iff₀' (by positivity)] at hy
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, h⟩ := h x hx
    have ho : IsOpen {y : sphere (0 : E) 1 | nonisotropicDist x y < ε} := by
      unfold nonisotropicDist
      exact isOpen_lt (by fun_prop) continuous_const
    exact Filter.mem_of_superset (ho.mem_nhds (by simpa using hε)) h

/-- The non-isotropic distance makes the sphere a metric space, with the usual topology. -/
instance instMetricSpace : MetricSpace (NonisotropicSphere E) :=
  MetricSpace.ofDistTopology (α := NonisotropicSphere E)
    (fun x y ↦ nonisotropicDist (E := E) x y) (nonisotropicDist_self (E := E))
    (nonisotropicDist_comm (E := E)) (nonisotropicDist_triangle (E := E))
    (isOpen_iff_nonisotropicDist (E := E)) (fun x y h ↦ by
      have h' := norm_sub_le_nonisotropicDist (E := E) x y
      rw [h, mul_zero] at h'
      exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h')))

/-- The distance of `NonisotropicSphere E` is `nonisotropicDist`. -/
theorem dist_eq (x y : NonisotropicSphere E) : dist x y = nonisotropicDist (E := E) x y := rfl

/-- The sphere with the non-isotropic distance is compact if `E` is proper, for instance finite
dimensional. -/
instance instCompactSpace [ProperSpace E] : CompactSpace (NonisotropicSphere E) :=
  inferInstanceAs (CompactSpace (sphere (0 : E) 1))

/-- The ball of radius `r > 0` and centre `η` is `{ζ | |1 - ⟨ζ, η⟩| < r²}`. -/
theorem ball_eq (η : NonisotropicSphere E) {r : ℝ} (hr : 0 < r) :
    Metric.ball η r = ({ζ | ‖1 - inner ℂ ((show sphere (0 : E) 1 from η) : E) ζ‖ < r ^ 2} :
      Set (sphere (0 : E) 1)) := by
  ext ζ
  rw [Metric.mem_ball, dist_comm]
  exact Real.sqrt_lt' hr

end NonisotropicSphere

end AnalysisToolkit
