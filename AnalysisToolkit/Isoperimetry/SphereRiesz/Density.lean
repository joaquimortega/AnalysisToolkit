/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Isoperimetry.SphereRiesz.Polarization
import AnalysisToolkit.Isoperimetry.SphereRiesz.Radius
import AnalysisToolkit.Measures.LocallyDoubling
import AnalysisToolkit.Sphere.Euclidean.Surface

/-!
# Polarization brings a function closer to its rearrangement

For a function `f'` that decreases with the distance to `e`, a polarization towards `e` does not
increase the `L²` distance to `f'`; if `f` is not a.e. equal to `f'` and has its distribution
function, some polarization decreases it strictly.

## Main results

* `integral_sub_sq_spherePolarize_le`, `exists_integral_sub_sq_spherePolarize_lt`.

**Provenance.** `ConcStab/Riesz/Polarization.lean` of MR4895872 (same author, Apache-2.0). The
density step adapts the one of `AnalysisToolkit.Isoperimetry.Polarization`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace AnalysisToolkit.SphereRiesz

variable {d : ℕ}

/-- A function that decreases with the distance to `e` is measurable and bounded. -/
theorem measurable_and_bounded_of_anti {e : Sph d} {f' : Sph d → ℝ}
    (hanti : ∀ x y, dist x e ≤ dist y e → f' y ≤ f' x) :
    Measurable f' ∧ ∃ B, ∀ x, ‖f' x‖ ≤ B := by
  have hfar : ∀ x, dist x e ≤ dist (-e) e := fun x ↦ by
    have h2 : dist (-e) e = 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, ← neg_add', norm_neg, ← two_smul ℝ,
        norm_smul, norm_eq_of_mem_sphere e]
      norm_num
    exact h2 ▸ sphere_dist_le_two x e
  have hlow : ∀ x, f' (-e) ≤ f' x := fun x ↦ hanti x (-e) (hfar x)
  have hup : ∀ x, f' x ≤ f' e := fun x ↦ hanti e x (by simp)
  refine ⟨?_, max ‖f' (-e)‖ ‖f' e‖, fun x ↦ abs_le_max_abs_abs (hlow x) (hup x)⟩
  set S : ℝ → Set ℝ := fun r ↦ f' '' {x | dist x e ≤ max r 0}
  have hne : ∀ r, (S r).Nonempty := fun r ↦ ⟨f' e, e, by simp, rfl⟩
  have hbdd : ∀ r, BddBelow (S r) := fun r ↦ ⟨f' (-e), forall_mem_image.2 fun x _ ↦ hlow x⟩
  have hg : Antitone fun r ↦ sInf (S r) := fun a b hab ↦
    csInf_le_csInf (hbdd b) (hne a) (image_mono fun x (hx : dist x e ≤ max a 0) ↦
      hx.trans (max_le_max hab le_rfl))
  have heq : f' = fun x ↦ sInf (S (dist x e)) := by
    funext x
    have hx : f' x ∈ S (dist x e) := ⟨x, le_max_left (dist x e) 0, rfl⟩
    refine le_antisymm (le_csInf (hne _) (forall_mem_image.2 fun y hy ↦ hanti y x ?_))
      (csInf_le (hbdd _) hx)
    exact le_of_le_of_eq hy (max_eq_left dist_nonneg)
  rw [heq]
  exact hg.measurable.comp (by fun_prop)

/-- The square of the difference of two bounded measurable functions is integrable. -/
private theorem integrable_sub_sq {a b : Sph d → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ A, ∀ x, ‖a x‖ ≤ A) (hB : ∃ B, ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun x ↦ (a x - b x) ^ 2) (normSphereMeasure d) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  refine .of_bound ((ha.sub hb).pow_const 2).aestronglyMeasurable ((A + B) ^ 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hA x) (hB x))) 2

/-- The sum of an integrable function and its reflection has twice its integral. -/
private theorem integral_two_sphereReflect (v : Sph d) {F : Sph d → ℝ}
    (hF : Integrable F (normSphereMeasure d)) :
    Integrable (fun x ↦ F x + F (sphereReflect v x)) (normSphereMeasure d) ∧
      ∫ x, F x + F (sphereReflect v x) ∂normSphereMeasure d =
        2 * ∫ x, F x ∂normSphereMeasure d := by
  have hR := measurePreserving_sphereReflect v
  have i1 : Integrable (fun x ↦ F (sphereReflect v x)) (normSphereMeasure d) :=
    hR.integrable_comp_of_integrable hF
  refine ⟨hF.add i1, ?_⟩
  rw [integral_add hF i1, integral_comp_self hR hF.1, two_mul]

/-- If `x` is on the side of `e`, its mirror image is farther from `e`. -/
private theorem anti_reflect_le {v e x : Sph d}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))
    {f' : Sph d → ℝ} (hanti : ∀ x y, dist x e ≤ dist y e → f' y ≤ f' x) :
    f' (sphereReflect v x) ≤ f' x := by
  refine hanti _ _ ?_
  have h := dist_le_dist_sphereReflect hx hv
  refine h.trans_eq ?_
  rw [← dist_sphereReflect v, sphereReflect_sphereReflect]

/-- The inequality for the squares, at a point and its mirror image. -/
private theorem two_point_sq {v e : Sph d}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))
    (f : Sph d → ℝ) {f' : Sph d → ℝ} (hanti : ∀ x y, dist x e ≤ dist y e → f' y ≤ f' x)
    (x : Sph d) :
    (spherePolarize v f x - f' x) ^ 2 +
        (spherePolarize v f (sphereReflect v x) - f' (sphereReflect v x)) ^ 2 ≤
      (f x - f' x) ^ 2 + (f (sphereReflect v x) - f' (sphereReflect v x)) ^ 2 := by
  have key : ∀ z : Sph d, 0 ≤ inner ℝ (z : EuclideanSpace ℝ (Fin (d + 1)))
      (v : EuclideanSpace ℝ (Fin (d + 1))) →
      (spherePolarize v f z - f' z) ^ 2 +
          (spherePolarize v f (sphereReflect v z) - f' (sphereReflect v z)) ^ 2 ≤
        (f z - f' z) ^ 2 + (f (sphereReflect v z) - f' (sphereReflect v z)) ^ 2 := by
    intro z hz
    have h := anti_reflect_le hv hz hanti
    rw [(spherePolarize_of_nonneg v f hz).1, (spherePolarize_of_nonneg v f hz).2]
    rcases le_total (f (sphereReflect v z)) (f z) with hab | hab
    · rw [max_eq_left hab, min_eq_right hab]
    · rw [max_eq_right hab, min_eq_left hab]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)]
  rcases le_total 0 (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1)))
    (v : EuclideanSpace ℝ (Fin (d + 1)))) with h | h
  · exact key x h
  · have h' := key (sphereReflect v x) (by rw [inner_sphereReflect]; linarith)
    rw [sphereReflect_sphereReflect] at h'
    linarith

/-- Polarization does not increase the distance to a function that decreases with the
distance to `e`, if `⟨e, v⟩ ≥ 0`. -/
theorem integral_sub_sq_spherePolarize_le {v e : Sph d}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))
    {f f' : Sph d → ℝ} (hf : Continuous f)
    (hanti : ∀ x y, dist x e ≤ dist y e → f' y ≤ f' x) :
    ∫ x, (spherePolarize v f x - f' x) ^ 2 ∂normSphereMeasure d ≤
      ∫ x, (f x - f' x) ^ 2 ∂normSphereMeasure d := by
  obtain ⟨hfsm, hfsb⟩ := measurable_and_bounded_of_anti hanti
  obtain ⟨hpm, hpb⟩ := measurable_spherePolarize v hf
  have h1 := integral_two_sphereReflect v (integrable_sub_sq hf.measurable hfsm
    (hf.bounded_above_of_compact_support (.of_compactSpace f)) hfsb)
  have h2 := integral_two_sphereReflect v (integrable_sub_sq hpm hfsm hpb hfsb)
  have h := integral_mono h2.1 h1.1 (two_point_sq hv f hanti)
  rw [h1.2, h2.2] at h
  linarith

/-- If `f` is not equal to its rearrangement, then some level separates them on two sets of
positive measure. -/
private theorem exists_level_of_not_ae_eq {f f' : Sph d → ℝ} (hf : Measurable f)
    (hfs : Measurable f')
    (heq : ∀ t, normSphereMeasure d {x | t < f' x} = normSphereMeasure d {x | t < f x})
    (hne : ¬ f =ᵐ[normSphereMeasure d] f') :
    ∃ t, normSphereMeasure d {x | f x ≤ t ∧ t < f' x} ≠ 0 ∧
      normSphereMeasure d {x | f' x ≤ t ∧ t < f x} ≠ 0 := by
  have hAB : ∀ t, normSphereMeasure d {x | f x ≤ t ∧ t < f' x} =
      normSphereMeasure d {x | f' x ≤ t ∧ t < f x} := by
    intro t
    have hF : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const hf
    have hS : MeasurableSet {x | t < f' x} := measurableSet_lt measurable_const hfs
    have e1 : {x | f x ≤ t ∧ t < f' x} = {x | t < f' x} \ {x | t < f x} := by
      ext x
      simp [and_comm]
    have e2 : {x | f' x ≤ t ∧ t < f x} = {x | t < f x} \ {x | t < f' x} := by
      ext x
      simp [and_comm]
    have h1 := measure_inter_add_sdiff (μ := normSphereMeasure d) {x | t < f' x} hF
    have h2 := measure_inter_add_sdiff (μ := normSphereMeasure d) {x | t < f x} hS
    rw [heq, ← h2, inter_comm] at h1
    rw [e1, e2]
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 h1
  by_contra h
  push Not at h
  have h0 : ∀ q : ℚ, normSphereMeasure d {x | f x ≤ q ∧ q < f' x} = 0 ∧
      normSphereMeasure d {x | f' x ≤ q ∧ q < f x} = 0 := fun q ↦ by
    by_cases hq : normSphereMeasure d {x | f x ≤ q ∧ (q : ℝ) < f' x} = 0
    · exact ⟨hq, hAB q ▸ hq⟩
    · exact absurd (hAB q ▸ h q hq) hq
  refine hne (ae_iff.2 (measure_mono_null (fun x (hx : ¬ f x = f' x) ↦ ?_)
    (measure_iUnion_null fun q : ℚ ↦ measure_union_null (h0 q).1 (h0 q).2)))
  rcases lt_or_gt_of_ne hx with hx | hx
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
    exact mem_iUnion.2 ⟨q, Or.inl ⟨h1.le, h2⟩⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
    exact mem_iUnion.2 ⟨q, Or.inr ⟨h1.le, h2⟩⟩

/-- A set of positive measure has a point of density. -/
private theorem exists_density_point [IsUnifLocDoublingMeasure (normSphereMeasure d)]
    {S : Set (Sph d)} (hS : normSphereMeasure d S ≠ 0) :
    ∃ x ∈ S, Tendsto (fun δ ↦ normSphereMeasure d (S ∩ Metric.closedBall x δ) /
      normSphereMeasure d (Metric.closedBall x δ)) (𝓝[>] 0) (𝓝 1) := by
  have : (ae ((normSphereMeasure d).restrict S)).NeBot :=
    ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  have h1 := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (normSphereMeasure d) S 1
  have h2 : ∃ᵐ x ∂(normSphereMeasure d).restrict S, x ∈ S := by
    refine fun h ↦ hS ?_
    rw [← Measure.restrict_apply_self]
    exact measure_eq_zero_iff_ae_notMem.2 h
  obtain ⟨x, hx, hxS⟩ := (h2.and_eventually h1).exists
  refine ⟨x, hx, hxS (fun _ ↦ x) id tendsto_id ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact Metric.mem_closedBall_self (by simpa using hδ.le)

/-- The area measure of `𝕊^d` is doubling. -/
private theorem isUnifLocDoublingMeasure_normSphereMeasure (d : ℕ) :
    IsUnifLocDoublingMeasure (normSphereMeasure d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (C := 2) (r₀ := 1) one_pos
      fun x r _ ↦ ?_
    rcases le_or_gt r 0 with hr | hr
    · rw [Metric.ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
      simp
    calc normSphereMeasure 0 (Metric.ball x (2 * r)) ≤ 2 * (1 / 2) := by
          rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
          exact prob_le_one
      _ ≤ _ := by
          rw [normSphereMeasure_zero_apply x, indicator_of_mem (Metric.mem_ball_self hr)]
          exact mul_le_mul_right ((mul_one _).ge.trans le_self_add) _
  obtain ⟨D, hD⟩ := exists_sphereMeasure_ball_two_mul_le hd
  refine isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (C := D) (r₀ := 1) one_pos
    fun x r _ ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
    simp
  simp only [normSphereMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  exact hD x r hr

/-- **Density step.** If all points of `A` are nearer to `e` than all points of `B`, and both sets
have positive measure, then some reflection towards `e` moves a set of positive measure of `A`
into `B`. -/
private theorem exists_reflect_density {e : Sph d} {A B : Set (Sph d)}
    (hB : MeasurableSet B) (hA0 : normSphereMeasure d A ≠ 0)
    (hB0 : normSphereMeasure d B ≠ 0) (hlt : ∀ x ∈ A, ∀ y ∈ B, dist x e < dist y e) :
    ∃ (v : Sph d) (E : Set (Sph d)),
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
      normSphereMeasure d E ≠ 0 ∧ ∀ w ∈ E,
        0 ≤ inner ℝ (w : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
          w ∈ A ∧ sphereReflect v w ∈ B := by
  have := isUnifLocDoublingMeasure_normSphereMeasure d
  set m := normSphereMeasure d
  obtain ⟨x, hx, hxd⟩ := exists_density_point hA0
  obtain ⟨y, hy, hyd⟩ := exists_density_point hB0
  have hxy := hlt x hx y hy
  obtain ⟨v, hvx, hsx, hse⟩ := exists_sphereReflect_eq (x := x) (y := y) fun h ↦ hxy.ne (by rw [h])
  refine ⟨v, ?_⟩
  have h := isReflection_sphereReflect v
  have hsnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall x δ,
      0 < inner ℝ (z : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) := by
    obtain ⟨ρ, hρ, hsρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((h.continuous.tendsto x).eventually_const_lt hsx)
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ z hz
    exact hsρ (Metric.closedBall_subset_closedBall hδ.2.le hz)
  have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  obtain ⟨δ, ⟨hsδ, h1⟩, h2⟩ := ((hsnear.and (hxd.eventually_const_lt hhalf)).and
    (hyd.eventually_const_lt hhalf)).exists
  have hpre : sphereReflect v ⁻¹' Metric.closedBall y δ = Metric.closedBall x δ := by
    rw [← hvx]
    ext z
    simp [dist_sphereReflect]
  set P := A ∩ Metric.closedBall x δ
  set Q := sphereReflect v ⁻¹' (B ∩ Metric.closedBall y δ)
  have hQm : MeasurableSet Q :=
    h.measurePreserving.measurable (hB.inter measurableSet_closedBall)
  have hmQ : m Q = m (B ∩ Metric.closedBall y δ) :=
    h.measurePreserving.measure_preimage
      (hB.inter measurableSet_closedBall).nullMeasurableSet
  have hmy : m (Metric.closedBall y δ) = m (Metric.closedBall x δ) := by
    rw [← hpre, h.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  have hQsub : Q ⊆ Metric.closedBall x δ := hpre ▸ preimage_mono inter_subset_right
  have hPQ : m (P ∩ Q) ≠ 0 := by
    intro hPQ
    have hP2 := ENNReal.mul_lt_of_lt_div h1
    have hQ2 := ENNReal.mul_lt_of_lt_div h2
    rw [hmy, ← hmQ] at hQ2
    have h3 := ENNReal.add_lt_add hP2 hQ2
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, ← measure_union_add_inter P hQm,
      hPQ, add_zero] at h3
    exact h3.not_ge (measure_mono (union_subset inter_subset_right hQsub))
  exact ⟨P ∩ Q, (hse e hxy).le, hPQ, fun w hw ↦ ⟨(hsδ w hw.1.2).le, hw.1.1, hw.2.1⟩⟩

/-- If `f` is not equal to its rearrangement `f'`, some polarization is strictly closer to `f'`. -/
theorem exists_integral_sub_sq_spherePolarize_lt {e : Sph d} {f f' : Sph d → ℝ}
    (hf : Continuous f)
    (hanti : ∀ x y, dist x e ≤ dist y e → f' y ≤ f' x)
    (heq : ∀ t, normSphereMeasure d {x | t < f' x} = normSphereMeasure d {x | t < f x})
    (hne : ¬ f =ᵐ[normSphereMeasure d] f') :
    ∃ v : Sph d,
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
      ∫ x, (spherePolarize v f x - f' x) ^ 2 ∂normSphereMeasure d <
        ∫ x, (f x - f' x) ^ 2 ∂normSphereMeasure d := by
  obtain ⟨hfsm, hfsb⟩ := measurable_and_bounded_of_anti hanti
  obtain ⟨t, hA0, hB0⟩ := exists_level_of_not_ae_eq hf.measurable hfsm heq hne
  set A := {x | f x ≤ t ∧ t < f' x}
  set B := {x | f' x ≤ t ∧ t < f x}
  have hBm : MeasurableSet B := (measurableSet_le hfsm measurable_const).inter
    (measurableSet_lt measurable_const hf.measurable)
  have hlt : ∀ x ∈ A, ∀ y ∈ B, dist x e < dist y e := fun x hx y hy ↦
    lt_of_not_ge fun h ↦ (hy.1.trans_lt hx.2).not_ge (hanti y x h)
  obtain ⟨v, E, hv, hE0, hE⟩ := exists_reflect_density hBm hA0 hB0 hlt
  refine ⟨v, hv, ?_⟩
  obtain ⟨hpm, hpb⟩ := measurable_spherePolarize v hf
  have h1 := integral_two_sphereReflect v (integrable_sub_sq hf.measurable hfsm
    (hf.bounded_above_of_compact_support (.of_compactSpace f)) hfsb)
  have h2 := integral_two_sphereReflect v (integrable_sub_sq hpm hfsm hpb hfsb)
  have hpos : 0 < ∫ x, (((f x - f' x) ^ 2 + (f (sphereReflect v x) - f' (sphereReflect v x)) ^ 2) -
      ((spherePolarize v f x - f' x) ^ 2 +
        (spherePolarize v f (sphereReflect v x) - f' (sphereReflect v x)) ^ 2))
        ∂normSphereMeasure d := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.2 (two_point_sq hv f hanti x))
      (h1.1.sub h2.1)).2 ((pos_iff_ne_zero.2 hE0).trans_le (measure_mono fun x hx ↦ ?_))
    obtain ⟨hs, hxA, hxB⟩ := hE x hx
    refine (sub_pos.2 ?_).ne'
    rw [(spherePolarize_of_nonneg v f hs).1, (spherePolarize_of_nonneg v f hs).2,
      max_eq_right (hxA.1.trans hxB.2.le), min_eq_left (hxA.1.trans hxB.2.le)]
    nlinarith [mul_pos (sub_pos.2 (hxA.1.trans_lt hxB.2)) (sub_pos.2 (hxB.1.trans_lt hxA.2))]
  rw [integral_sub h1.1 h2.1, h1.2, h2.2] at hpos
  linarith

end AnalysisToolkit.SphereRiesz
