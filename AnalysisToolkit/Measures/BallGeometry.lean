/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.Porous

/-!
# Metric spaces with a uniform ball geometry

The geometric hypothesis under which local doubling of a measure at one scale gives all bounded
scales, and reverse doubling.

## Main definitions and results

* `BallGeometry X`: between two points there are points at every intermediate distance (with
  equality in the triangle inequality), the space is unbounded from every point, and the number of
  `ε`-balls needed to cover a ball of radius `R` is bounded independently of its centre.
* Instances: nontrivial finite dimensional real normed spaces (so `ℝ`, `ℂ`, `ℝⁿ`). The disc with
  the hyperbolic distance is in `AnalysisToolkit.Measures.PoincareDisc`.
* `isPorous_sphere`, `isPorous_setOf_sub_mem`: spheres and proper closed affine subspaces are
  porous.

**Provenance.** `OrtegaCerdaMultipliers/Doubling/{AbstractBase, Plane}.lean` of MR1949832 (same
author, Apache-2.0). The porosity of lines in `ℂ` is extended to proper closed affine subspaces of
normed spaces; second countability is deduced instead of assumed.
-/

public section

open Metric Set

namespace AnalysisToolkit

/-- A metric space with a uniform ball geometry: intermediate points exist, the space is unbounded,
and balls of radius `R` are covered by a number of `ε`-balls that depends only on `R` and `ε`. -/
class BallGeometry (X : Type*) [MetricSpace X] : Prop where
  /-- For `0 ≤ s ≤ dist x y` there is a point at distance `≤ s` from `x` and `≤ dist x y - s`
  from `y`. -/
  exists_between : ∀ (x y : X) (s : ℝ), 0 ≤ s → s ≤ dist x y →
    ∃ m, dist x m ≤ s ∧ dist m y ≤ dist x y - s
  /-- There are points arbitrarily far from any point. -/
  exists_far : ∀ (x : X) (r : ℝ), ∃ y, r ≤ dist x y
  /-- Uniform total boundedness of balls. -/
  covering : ∀ R ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ x : X, ∃ s : Finset X, s.card ≤ K ∧
    ball x R ⊆ ⋃ y ∈ s, ball y ε

variable {X : Type*} [MetricSpace X] [BallGeometry X]

/-- Every nonnegative number is the distance from `x` to some point. -/
theorem BallGeometry.exists_dist_eq (x : X) {r : ℝ} (hr : 0 ≤ r) : ∃ y, dist x y = r := by
  obtain ⟨y, hy⟩ := BallGeometry.exists_far x r
  obtain ⟨m, hm1, hm2⟩ := BallGeometry.exists_between x y r hr hy
  exact ⟨m, le_antisymm hm1 (by linarith [dist_triangle x m y])⟩

/-- A space with `BallGeometry` is second countable. The priority is low because the instance
applies to every metric space, `ℂ` included: a definition must find the instance of Mathlib first,
as in a file that imports only Mathlib. -/
instance (priority := 10) BallGeometry.secondCountableTopology : SecondCountableTopology X := by
  refine secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨∅, countable_empty, fun x ↦ (h.false x).elim⟩
  have h : ∀ n : ℕ, ∃ s : Finset X, ball x₀ n ⊆ ⋃ y ∈ s, ball y ε := fun n ↦ by
    obtain ⟨_, hK⟩ := BallGeometry.covering (X := X) n ε hε
    obtain ⟨s, -, hs⟩ := hK x₀
    exact ⟨s, hs⟩
  choose s hs using h
  refine ⟨⋃ n, (s n : Set X), countable_iUnion fun n ↦ (s n).countable_toSet, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs n hn)
  exact ⟨y, mem_iUnion.2 ⟨n, hy⟩, (mem_ball.1 hxy).le⟩

/-- A nontrivial finite-dimensional real normed space satisfies `BallGeometry`. -/
instance BallGeometry.of_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : BallGeometry E where
  exists_between x y s hs hsd := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [dist_self] at hsd
      exact ⟨x, by simpa using hs, by simp [le_antisymm hsd hs]⟩
    have hd : 0 < dist x y := dist_pos.2 hxy
    have hc0 : 0 ≤ s / dist x y := div_nonneg hs hd.le
    have hc1 : s / dist x y ≤ 1 := (div_le_one hd).2 hsd
    refine ⟨AffineMap.lineMap x y (s / dist x y), le_of_eq ?_, le_of_eq ?_⟩
    · rw [dist_left_lineMap, Real.norm_of_nonneg hc0, div_mul_cancel₀ _ hd.ne']
    · rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
      field_simp
  exists_far x r := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨x + (max r 0 / ‖v‖) • v, ?_⟩
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
    exact le_max_left _ _
  covering R ε hε := by
    classical
    obtain ⟨t, -, htfin, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) R) hε
    refine ⟨htfin.toFinset.card, fun x ↦
      ⟨htfin.toFinset.image (x + ·), Finset.card_image_le, fun z hz ↦ ?_⟩⟩
    have hz' : z - x ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hz).le
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz')
    refine mem_iUnion₂.2 ⟨x + y, Finset.mem_image.2 ⟨y, htfin.mem_toFinset.2 hy, rfl⟩, ?_⟩
    rw [mem_ball, dist_eq_norm] at hzy ⊢
    rwa [← sub_sub]

/-- Spheres are porous. -/
theorem isPorous_sphere (x : X) (r : ℝ) : IsPorous (sphere x r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact ⟨1, 1, one_pos, one_pos, fun y hy ↦ by simp [sphere_eq_empty_of_neg hr] at hy⟩
  · refine ⟨1, 1, one_pos, one_pos, fun y hy s hs _ ↦ ?_⟩
    rw [sphere_zero, mem_singleton_iff] at hy
    subst hy
    obtain ⟨y', hy'⟩ := BallGeometry.exists_dist_eq y hs.le
    refine ⟨y', hy'.le, fun e he ↦ ?_⟩
    rw [sphere_zero, mem_singleton_iff] at he
    rw [he, dist_comm, hy', one_mul]
  · refine ⟨1, r, one_pos, hr, fun y hy s hs hsr ↦ ?_⟩
    rw [mem_sphere] at hy
    obtain ⟨y', h1, h2⟩ := BallGeometry.exists_between y x s hs.le (by rwa [hy])
    refine ⟨y', h1, fun e he ↦ ?_⟩
    rw [mem_sphere] at he
    rw [one_mul]
    linarith [dist_triangle e y' x, dist_comm e y']

/-- A proper closed affine subspace `p + F` of a real normed space is porous; for instance a line in
`ℂ` or a hyperplane in `ℝⁿ`. Subsets (segments, …) are porous by `IsPorous.mono`. -/
theorem isPorous_setOf_sub_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E)
    {F : Submodule ℝ E} (hF : IsClosed (F : Set E)) (hF' : F ≠ ⊤) :
    IsPorous {x : E | x - p ∈ F} := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : E, v ∉ F := by
    by_contra h
    exact hF' (eq_top_iff.2 fun v _ ↦ not_not.1 (not_exists.1 h v))
  obtain ⟨v, hvF, hv⟩ := riesz_lemma hF ⟨v₀, hv₀⟩ (r := 1 / 2) (by norm_num)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ hvF (h ▸ F.zero_mem)
  refine ⟨1 / 2, 1, by norm_num, one_pos, fun y hy s hs _ ↦ ?_⟩
  have hc : 0 ≤ s / ‖v‖ := by positivity
  refine ⟨y + (s / ‖v‖) • v, ?_, fun e he ↦ ?_⟩
  · rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hv0.ne']
  have hmem : (s / ‖v‖)⁻¹ • (e - y) ∈ F := by
    refine F.smul_mem _ ?_
    simpa using F.sub_mem he hy
  have h := mul_le_mul_of_nonneg_left (hv _ hmem) hc
  have hne : s / ‖v‖ ≠ 0 := (div_pos hs hv0).ne'
  calc 1 / 2 * s = s / ‖v‖ * (1 / 2 * ‖v‖) := by field_simp
    _ ≤ s / ‖v‖ * ‖v - (s / ‖v‖)⁻¹ • (e - y)‖ := h
    _ = dist (y + (s / ‖v‖) • v) e := by
        rw [← Real.norm_of_nonneg hc, ← norm_smul, Real.norm_of_nonneg hc, smul_sub,
          smul_inv_smul₀ hne, dist_eq_norm]
        congr 1
        abel

end AnalysisToolkit
