/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Geodesic
public import AnalysisToolkit.Isoperimetry.SphereRiesz.Radius

/-!
# Symmetric decreasing rearrangements on the sphere

## Main definitions

* `IsSymmRearrangement e f g`: `g` is a symmetric decreasing rearrangement of `f` with pole `e`,
  for functions on `𝕊^d` with values in `ℝ≥0∞`.

## Main results

* `exists_isSymmRearrangement`: every function has one.
* `IsSymmRearrangement.superlevel_indicator`: the superlevel sets are rearranged too.
* `isSymmRearrangement_indicator_sphericalCap`: a set is rearranged to a spherical cap.

**Provenance.** `ConcStab/Defs.lean` and `ConcStab/Riesz/Main.lean` of MR4895872 (same author,
Apache-2.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace AnalysisToolkit

variable {d : ℕ}

/-- `g` is a symmetric decreasing rearrangement of `f` on the sphere `𝕊^d`, with pole `e`: it
is measurable, it does not increase with the (chordal) distance to `e`, and its superlevel sets
`{g > t}` have the same `normSphereMeasure` as those of `f`. -/
structure IsSymmRearrangement (e : Sph d) (f g : Sph d → ℝ≥0∞) : Prop where
  /-- The rearrangement is measurable. -/
  measurable : Measurable g
  /-- The rearrangement does not increase with the distance to the pole. -/
  anti : ∀ x y, dist x e ≤ dist y e → g y ≤ g x
  /-- The superlevel sets have the same measure as those of the function. -/
  measure_eq : ∀ t, normSphereMeasure d {x | t < g x} = normSphereMeasure d {x | t < f x}

/-- On the two points of `𝕊^0` the rearrangement has the larger value at the pole. -/
private theorem exists_isSymmRearrangement_dim_zero (e : Sph 0) (f : Sph 0 → ℝ≥0∞) :
    ∃ f', IsSymmRearrangement e f f' := by
  classical
  have hne : -e ≠ e := (ne_neg_of_mem_unit_sphere ℝ e).symm
  refine ⟨fun x ↦ if x = e then max (f e) (f (-e)) else min (f e) (f (-e)),
    Measurable.ite (measurableSet_singleton e) measurable_const measurable_const,
    fun x y hxy ↦ ?_, fun t ↦ ?_⟩
  · by_cases hy : y = e
    · have hx : x = e := by simpa [hy] using hxy
      simp [hx, hy]
    · by_cases hx : x = e <;> simp [hx, hy]
  · simp only [normSphereMeasure_zero_apply e, indicator, mem_ofPred_eq, ite_true, ite_eq_right hne,
      lt_max_iff, lt_min_iff, Pi.one_apply]
    by_cases h1 : t < f e <;> by_cases h2 : t < f (-e) <;> simp [h1, h2]

/-- Every function has a symmetric decreasing rearrangement. If `f` is not measurable, the sets
`{f > t}` are measured with the outer measure. -/
theorem exists_isSymmRearrangement (e : Sph d) (f : Sph d → ℝ≥0∞) :
    ∃ f', IsSymmRearrangement e f f' := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact exists_isSymmRearrangement_dim_zero e f
  set F : ℝ → ℝ≥0∞ := fun r ↦ normSphereMeasure d {x | dist x e < r}
  set G : ℝ≥0∞ → ℝ≥0∞ := fun t ↦ normSphereMeasure d {x | t < f x}
  set f' : Sph d → ℝ≥0∞ := fun x ↦ sSup {t | F (dist x e) < G t}
  have hF : Monotone F := fun a b hab ↦
    measure_mono fun x (hx : dist x e < a) ↦ hx.trans_le hab
  have hG : Antitone G := fun a b hab ↦
    measure_mono fun x (hx : b < f x) ↦ hab.trans_lt hx
  have hsup : ∀ x t, t < f' x ↔ F (dist x e) < G t := by
    intro x t
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨s, hs, hts⟩ := lt_sSup_iff.1 h
      exact lt_of_lt_of_le hs (hG hts.le)
    have ht : t < ⊤ := by
      refine lt_top_iff_ne_top.2 fun htop ↦ ?_
      simp [G, htop] at h
    obtain ⟨u, hu, hut, hlim⟩ := exists_seq_strictAnti_tendsto' ht
    have hU : {x | t < f x} = ⋃ k, {x | u k < f x} := by
      ext y
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hy ↦ (hlim.eventually_lt_const hy).exists,
        fun ⟨k, hk⟩ ↦ (hut k).1.trans hk⟩
    have hmo : Monotone fun k ↦ {x | u k < f x} := fun a b hab y (hy : u a < f y) ↦
      (hu.antitone hab).trans_lt hy
    simp only [G, hU, hmo.measure_iUnion, lt_iSup_iff] at h
    obtain ⟨k, hk⟩ := h
    exact (hut k).1.trans_le (le_sSup hk)
  have hset : ∀ t, {x | t < f' x} = {x | F (dist x e) < G t} := fun t ↦ by
    ext x
    exact hsup x t
  refine ⟨f', measurable_of_Ioi fun t ↦ ?_, fun x y hxy ↦ ?_, fun t ↦ ?_⟩
  -- write the preimage `f' ⁻¹' Ioi t` as a set, the form of `hset`
  · change MeasurableSet {x | t < f' x}
    rw [hset]
    exact measurableSet_lt (hF.measurable.comp (by fun_prop)) measurable_const
  · exact sSup_le_sSup fun t (ht : F (dist y e) < G t) ↦ (hF hxy).trans_lt ht
  rw [hset]
  -- the right side is `G t` by definition of `G`; state it as `G t`
  change normSphereMeasure d {x | F (dist x e) < G t} = G t
  rcases eq_zero_or_pos (G t) with h0 | h0
  · simp [h0]
  obtain ⟨R, hR, hiff⟩ := exists_normSphereMeasure_ball_eq hd e h0 prob_le_one
  rw [Metric.ball] at hR
  rw [← hR]
  congr 1
  ext x
  rw [hR]
  exact hiff (dist x e)

/-- The superlevel sets of an indicator. -/
private theorem setOf_lt_indicator_one {α : Type*} (S : Set α) (t : ℝ≥0∞) :
    {x | t < S.indicator (1 : α → ℝ≥0∞) x} = if t < 1 then S else ∅ := by
  ext x
  by_cases hx : x ∈ S <;> split_ifs with ht <;> simp [hx, ht]

/-- The superlevel sets of a rearrangement are rearrangements of the superlevel sets. -/
theorem IsSymmRearrangement.superlevel_indicator {e : Sph d} {f f' : Sph d → ℝ≥0∞}
    (h : IsSymmRearrangement e f f') (c : ℝ≥0∞) :
    IsSymmRearrangement e ({x | c < f x}.indicator 1) ({x | c < f' x}.indicator 1) := by
  have hm : MeasurableSet {x | c < f' x} := measurableSet_lt measurable_const h.measurable
  refine ⟨measurable_one.indicator hm, fun x y hxy ↦ ?_, fun t ↦ ?_⟩
  · by_cases hy : y ∈ {x | c < f' x}
    · have hx : x ∈ {x | c < f' x} := lt_of_lt_of_le hy (h.anti x y hxy)
      simp only [indicator_of_mem hy, indicator_of_mem hx, Pi.one_apply, le_refl]
    · simp only [indicator_of_notMem hy, zero_le]
  rw [setOf_lt_indicator_one, setOf_lt_indicator_one]
  split_ifs
  exacts [h.measure_eq c, rfl]

/-- If the indicator of `A'` is a symmetric decreasing rearrangement of the indicator of `A`, then
`A'` is measurable, has the measure of `A`, and contains every point that is nearer to the pole than
one of its points. -/
theorem IsSymmRearrangement.of_indicator {e : Sph d} {A A' : Set (Sph d)}
    (h : IsSymmRearrangement e (A.indicator 1) (A'.indicator 1)) :
    MeasurableSet A' ∧ normSphereMeasure d A' = normSphereMeasure d A ∧
      ∀ x y, dist x e ≤ dist y e → y ∈ A' → x ∈ A' := by
  have key : ∀ S : Set (Sph d), {x | 0 < S.indicator (1 : Sph d → ℝ≥0∞) x} = S := fun S ↦ by
    rw [setOf_lt_indicator_one, ite_eq_left zero_lt_one]
  refine ⟨(measurable_indicator_const_iff (1 : ℝ≥0∞)).1 h.measurable, ?_, fun x y hxy hy ↦ ?_⟩
  · simpa only [key] using h.measure_eq 0
  · by_contra hx
    have := h.anti x y hxy
    rw [indicator_of_mem hy, indicator_of_notMem hx] at this
    exact one_ne_zero (nonpos_iff_eq_zero.1 this)

/-- The indicator of the spherical cap with centre `e` that has the measure of `A` is a symmetric
decreasing rearrangement of the indicator of `A`. -/
theorem isSymmRearrangement_indicator_sphericalCap {e : Sph d} {A : Set (Sph d)} {r : ℝ}
    (hμ : normSphereMeasure d (sphericalCap e r) = normSphereMeasure d A) :
    IsSymmRearrangement e (A.indicator 1) ((sphericalCap e r).indicator 1) := by
  have hCm : MeasurableSet (sphericalCap e r) := (isOpen_sphericalCap e r).measurableSet
  refine ⟨measurable_one.indicator hCm, fun x y hxy ↦ ?_, fun t ↦ ?_⟩
  · by_cases hy : y ∈ sphericalCap e r
    swap
    · simp only [indicator_of_notMem hy, zero_le]
    have hx : x ∈ sphericalCap e r := by
      refine lt_of_le_of_lt ?_ (mem_sphericalCap.1 hy)
      rw [dist_comm x, dist_comm y, sphere_dist_eq_two_mul_sin,
        sphere_dist_eq_two_mul_sin] at hxy
      have hmem : ∀ z : Sph d, geoDist e z / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun z ↦
        ⟨by linarith [geoDist_nonneg e z, Real.pi_pos], by linarith [geoDist_le_pi e z]⟩
      have := (Real.strictMonoOn_sin.le_iff_le (hmem x) (hmem y)).1 (by linarith)
      linarith
    simp only [indicator_of_mem hy, indicator_of_mem hx, Pi.one_apply, le_refl]
  rw [setOf_lt_indicator_one, setOf_lt_indicator_one]
  split_ifs
  exacts [hμ, rfl]

end AnalysisToolkit
