/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Geodesic
import AnalysisToolkit.Sphere.Complex.Measure
import AnalysisToolkit.Sphere.Euclidean.Annulus
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.BallRadius
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# The measure of the balls of the sphere as a function of the radius

The spheres of `𝕊^d`, `d ≥ 1`, are null sets, so the measure of the ball of radius `r` is a
continuous function of `r`.

## Main results

* `normSphereMeasure_metricSphere`: the chordal spheres are null sets.
* `exists_normSphereMeasure_ball_eq`: for `d ≥ 1` every number in `(0, 1]` is the measure of a
  chordal ball.
* `normSphereMeasure_zero_apply`: the measure of the two points of `𝕊^0`.
* `exists_sphericalCap_measure_eq`: for every set there is a spherical cap of the same measure, in
  every dimension.

**Provenance.** `ConcStab/Riesz/Spheres.lean` of MR4895872 (same author, Apache-2.0); the form with
spherical caps is new.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {d : ℕ}

/-- The geodesic spheres of positive radius are null sets. -/
private theorem sphereMeasure_geoDist_eq (hd : 1 ≤ d) (e : Sph d) {r : ℝ} (hr : 0 < r) :
    sphereMeasure d {x | geoDist e x = r} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  set M : ℝ≥0 := (sphereMeasure d univ).toNNReal + 1
  have hM : sphereMeasure d univ ≤ M := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact le_self_add
  have hM0 : 0 < M := by positivity
  obtain ⟨t, h0, h1, h⟩ := exists_sphereMeasure_cap_diff_le hd (η := ε / M) (by positivity)
  have hrt : r < r / (1 - t) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ, h2, h3⟩ := exists_between hrt
  rw [lt_div_iff₀ (by linarith)] at h3
  calc _ ≤ sphereMeasure d (sphericalCap e δ \ sphericalCap e ((1 - t) * δ)) := by
        refine measure_mono fun x (hx : geoDist e x = r) ↦ ⟨?_, ?_⟩
        · change geoDist e x < δ -- membership in `sphericalCap e δ` is `geoDist e x < δ`
          linarith
        -- membership in `sphericalCap e ((1 - t) * δ)` is this inequality
        · change ¬ geoDist e x < (1 - t) * δ
          linarith
    _ ≤ _ := h e δ (hr.trans h2)
    _ ≤ ((ε / M : ℝ≥0) : ℝ≥0∞) * M := by
        gcongr
        exact (measure_mono (subset_univ _)).trans hM
    _ ≤ 0 + ε := by rw [zero_add, ← ENNReal.coe_mul, div_mul_cancel₀ _ hM0.ne']

/-- The chordal spheres of `𝕊^d`, `d ≥ 1`, are null sets. -/
theorem normSphereMeasure_metricSphere (hd : 1 ≤ d) (e : Sph d) (r : ℝ) :
    normSphereMeasure d (Metric.sphere e r) = 0 := by
  -- `Metric.sphere e r` is by definition the set where `dist x e = r`
  change normSphereMeasure d {x | dist x e = r} = 0
  suffices h : sphereMeasure d {x | dist x e = r} = 0 by simp [normSphereMeasure, h]
  rcases eq_or_ne r 0 with rfl | hr
  · have : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [finrank_euclideanSpace_fin]
      omega
    simpa only [dist_eq_zero, ofPred_eq_eq_singleton, sphereMeasure] using
      Measure.toSphere_singleton (μ := volume) this e
  rcases {x | dist x e = r}.eq_empty_or_nonempty with h0 | ⟨x0, hx0 : dist x0 e = r⟩
  · rw [h0, measure_empty]
  have hρ : 0 < geoDist e x0 := by
    refine (geoDist_nonneg _ _).lt_of_ne fun h ↦ hr ?_
    rw [← hx0, geoDist_eq_zero_iff.1 h.symm, dist_self]
  refine measure_mono_null (fun x (hx : dist x e = r) ↦ ?_) (sphereMeasure_geoDist_eq hd e hρ)
  have h := hx.trans hx0.symm
  rw [dist_comm, dist_comm x0, sphere_dist_eq_two_mul_sin, sphere_dist_eq_two_mul_sin] at h
  have hmem : ∀ y : Sph d, geoDist e y / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun y ↦
    ⟨by linarith [geoDist_nonneg e y, Real.pi_pos], by linarith [geoDist_le_pi e y]⟩
  have := Real.injOn_sin (hmem x) (hmem x0) (by linarith)
  change geoDist e x = geoDist e x0 -- membership in the level set of `geoDist e` is this equality
  linarith

/-- On `𝕊^d`, `d ≥ 1`, every number in `(0, 1]` is the measure of the first open chordal ball with
centre `e` that reaches it. -/
theorem exists_normSphereMeasure_ball_eq (hd : 1 ≤ d) (e : Sph d) {m : ℝ≥0∞} (hm0 : 0 < m)
    (hm1 : m ≤ 1) :
    ∃ R, normSphereMeasure d (Metric.ball e R) = m ∧
      ∀ r, normSphereMeasure d (Metric.ball e r) < m ↔ r < R := by
  simp only [Metric.ball]
  set F : ℝ → ℝ≥0∞ := fun r ↦ normSphereMeasure d {x | dist x e < r} with hF
  have hmono : Monotone F := fun a b hab ↦
    measure_mono fun x (hx : dist x e < a) ↦ hx.trans_le hab
  -- the spheres are null, so `F` is continuous
  have hcont : Continuous F := Measure.continuous_measure_ball_of_measure_sphere_eq_zero
    (normSphereMeasure d) e (normSphereMeasure_metricSphere hd e)
  have h3 : F 3 = 1 := by
    have : {x : Sph d | dist x e < 3} = univ :=
      eq_univ_of_forall fun x ↦ (sphere_dist_le_two x e).trans_lt (by norm_num)
    simp only [hF, this, measure_univ]
  set S : Set ℝ := {r | F r < m}
  have h0 : (0 : ℝ) ∈ S := by
    have : {x : Sph d | dist x e < 0} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : dist x e < 0) ↦ (dist_nonneg.trans_lt hx).false
    simpa only [S, mem_ofPred_eq, hF, this, measure_empty] using hm0
  have hbdd : BddAbove S := ⟨3, fun r (hr : F r < m) ↦ le_of_not_ge fun h ↦
    (hm1.trans (h3 ▸ hmono h)).not_gt hr⟩
  set R := sSup S
  have hlow : ∀ r < R, F r < m := fun r hr ↦ by
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hr
    exact (hmono hrs.le).trans_lt hs
  have hle : F R ≤ m :=
    closure_minimal (show S ⊆ {r | F r ≤ m} from fun r (hr : F r < m) ↦ hr.le)
      (isClosed_le hcont continuous_const)
      (csSup_mem_closure ⟨0, h0⟩ hbdd)
  have hge : m ≤ F R := by
    by_contra h
    obtain ⟨r, hr, hRr⟩ := (((hcont.tendsto R).eventually_lt_const (not_le.1 h)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi R))).exists
    exact (le_csSup hbdd hr).not_gt hRr
  refine ⟨R, le_antisymm hle hge, fun r ↦ ⟨fun hr ↦ lt_of_not_ge fun h ↦ ?_, hlow r⟩⟩
  exact (hge.trans (hmono h)).not_gt hr

/-- The sphere `𝕊^0` has the two points `e`, `-e`, each of measure `1/2`. -/
theorem normSphereMeasure_zero_apply (e : Sph 0) (A : Set (Sph 0)) :
    normSphereMeasure 0 A = 1 / 2 * A.indicator 1 e + 1 / 2 * A.indicator 1 (-e) := by
  rw [normSphereMeasure_eq_uniformSphereMeasure,
    TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one (by simp) e]
  simp

/-- Every measure of a set of `𝕊^d` is the measure of a spherical cap with any given centre. -/
theorem exists_sphericalCap_measure_eq (e : Sph d) (A : Set (Sph d)) :
    ∃ r, normSphereMeasure d (sphericalCap e r) = normSphereMeasure d A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- the caps with centre `e` are `∅`, `{e}` and `𝕊^0`
    have h (r : ℝ) : normSphereMeasure 0 (sphericalCap e r) =
        1 / 2 * (Ioi 0).indicator 1 r + 1 / 2 * (Ioi Real.pi).indicator 1 r := by
      simp [normSphereMeasure_zero_apply e, indicator, mem_sphericalCap]
    have hpi := Real.pi_gt_three
    by_cases h1 : e ∈ A <;> by_cases h2 : -e ∈ A
    · exact ⟨4, by simp [h, normSphereMeasure_zero_apply e A, h1, h2, Real.pi_lt_four]⟩
    · exact ⟨1, by simp [h, normSphereMeasure_zero_apply e A, h1, h2, (by linarith : 1 ≤ Real.pi)]⟩
    · exact ⟨1, by simp [h, normSphereMeasure_zero_apply e A, h1, h2, (by linarith : 1 ≤ Real.pi)]⟩
    · exact ⟨0, by simp [h, normSphereMeasure_zero_apply e A, h1, h2, Real.pi_pos.le]⟩
  rcases eq_zero_or_pos (normSphereMeasure d A) with h0 | h0
  · have : sphericalCap e 0 = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (geoDist_nonneg e x).not_gt hx
    exact ⟨0, by rw [this, h0, measure_empty]⟩
  obtain ⟨R, hR, -⟩ := exists_normSphereMeasure_ball_eq hd e h0 prob_le_one
  have hR0 : 0 < R := by
    refine lt_of_not_ge fun h ↦ h0.ne' ?_
    rw [← hR, Metric.ball_eq_empty.2 h, measure_empty]
  rcases le_or_gt R 2 with h2 | h2
  · exact ⟨_, by rw [← ball_eq_sphericalCap hR0.le h2, hR]⟩
  · refine ⟨4, ?_⟩
    have h1 : sphericalCap e 4 = univ := sphericalCap_eq_univ e Real.pi_lt_four
    have h3 : Metric.ball e R = univ :=
      eq_univ_of_forall fun x ↦ (sphere_dist_le_two x e).trans_lt h2
    rw [h1, ← h3, hR]

end AnalysisToolkit
