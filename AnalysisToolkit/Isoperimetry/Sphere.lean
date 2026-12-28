/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import AnalysisToolkit.Isoperimetry.OfThickening
public import AnalysisToolkit.Isoperimetry.Polarization
public import AnalysisToolkit.Manifold.Basic
public import AnalysisToolkit.Isoperimetry.SphereArea
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Lévy's isoperimetric inequality of the sphere

`4π |A| - |A|² ≤ |∂A|²` for the open sets `A` of the unit sphere `𝕊²` of `ℝ³` with smooth boundary,
`A` neither null nor of full area, where `|A|` is the area (the sphere has area `4π`) and `|∂A|` the
length of the boundary. The reflections in great circles preserve the area, so caps have the
smallest neighbourhoods (`measure_thickening_ball_le`), and the inequality follows from the growth
of the area of a cap.

## Main results

* `isoperimetricInequality_sphere`: the inequality, for any Riemannian structure on the sphere with
  the metric induced by the inclusion, `V` being its volume. The statement uses
  Mathlib and the definitions of this library only.
* `isoperimetricInequality_sphere_roundMetric`: the same for the round metric and the Riemannian
  volume of Tau Ceti.
* `isRegularProfile_sphere`: the profile `4πx - x²` is regular on `(0, 4π)`.

**Provenance.** MR4929479, `Monotonicity/Isoperimetric/Sphere.lean`. Changes: the volume measure is
a parameter of the inequality; the regularity of the profile is a separate statement.
-/

public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold InnerProductGeometry
open scoped ContDiff ENNReal Topology Manifold RealInnerProductSpace EuclideanSpace

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The space `ℝ³`. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
private noncomputable abbrev S2 := Metric.sphere (0 : E3) 1

/-- The metric space structure of the sphere for the distance of the round Riemannian metric,
which is the angle (and not the distance of `ℝ³`). -/
@[reducible] private noncomputable def roundMetric : MetricSpace S2 :=
  letI := EMetricSpace.ofRiemannianMetric (𝓡 2) S2
  EMetricSpace.toMetricSpace fun x y ↦ by
    -- `edist` of this structure is by definition the Riemannian distance
    change Manifold.riemannianEDist (𝓡 2) x y ≠ ⊤
    rw [riemannianEDist_sphere two_ne_zero]
    exact ENNReal.ofReal_ne_top

/-- The pseudometric of `roundMetric`, to take precedence over the one of `ℝ³`. -/
@[reducible] private noncomputable def roundPseudoMetric : PseudoMetricSpace S2 :=
  roundMetric.toPseudoMetricSpace

/-- The extended pseudometric of `roundMetric`, to take precedence over the one of `ℝ³`. -/
@[reducible] private noncomputable def roundPseudoEMetric : PseudoEMetricSpace S2 :=
  roundPseudoMetric.toPseudoEMetricSpace

attribute [local instance 2000] roundMetric roundPseudoMetric roundPseudoEMetric

/-- The distance of the sphere is the angle. -/
private theorem dist_eq_angle (x y : S2) : dist x y = angle (x : E3) y := by
  -- `dist` of `roundMetric` is the real value of the Riemannian distance
  change (Manifold.riemannianEDist (𝓡 2) x y).toReal = _
  rw [riemannianEDist_sphere two_ne_zero, ENNReal.toReal_ofReal (angle_nonneg _ _)]

/-- The area of a cap of radius `r ≤ π` is `2π (1 - cos r)`. -/
private theorem measure_ball_eq (x : S2) {r : ℝ} (hr : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    riemannianVolume (𝓡 2) S2 (Metric.ball x r) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
  rw [← riemannianVolume_sphere_cap x hr hrpi]
  congr 1
  ext y
  rw [Metric.mem_ball', dist_eq_angle]
  rfl

/-- Any two points of the sphere are exchanged by the reflection in a great circle. -/
private theorem exists_isReflection_sphere (x y : S2) (_ : x ≠ y) :
    ∃ σ s, IsReflection (riemannianVolume (𝓡 2) S2) σ s ∧ σ x = y := by
  set e : E3 := x - y
  set R := (ℝ ∙ e)ᗮ.reflection
  set Φ := R.unitSphereRiemannianIsometry (n := 2) (k := 2)
  have hΦ : ∀ z : S2, (Φ z : E3) = R z := fun z ↦ by simp [Φ]
  refine ⟨Φ, fun z ↦ inner ℝ (z : E3) e, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Isometry.of_dist_eq fun z w ↦ ?_
    rw [dist_eq_angle, dist_eq_angle, hΦ, hΦ]
    exact R.toLinearIsometry.angle_map _ _
  · intro z
    apply Subtype.ext
    rw [hΦ, hΦ]
    exact Submodule.reflection_reflection _ _
  · exact Φ.measurePreserving_riemannianVolume
  · exact continuous_subtypeVal.inner continuous_const
  · intro z
    simp only [hΦ]
    exact inner_reflection_orthogonal_singleton e (z : E3)
  · intro z w hz hw
    have h1 : inner ℝ (z : E3) (R w) ≤ inner ℝ (z : E3) w :=
      inner_reflection_orthogonal_singleton_le hz hw
    rw [dist_eq_angle, dist_eq_angle, hΦ, angle, angle, R.norm_map]
    exact Real.arccos_le_arccos (div_le_div_of_nonneg_right h1 (by positivity))
  · apply Subtype.ext
    rw [hΦ]
    exact Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y])

/-- Between two unit vectors at an angle less than `π` there are unit vectors at all the
intermediate angles, on the shorter arc of great circle that joins them. -/
private theorem exists_norm_eq_one_angle_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {o y : F} (ho : ‖o‖ = 1) (hy : ‖y‖ = 1) (hπ : angle o y < Real.pi)
    {t : ℝ} (ht : t ∈ Icc 0 (angle o y)) :
    ∃ a : F, ‖a‖ = 1 ∧ angle o a = t ∧ angle a y = angle o y - t := by
  set θ := angle o y with hθ
  obtain ⟨ht0, htθ⟩ := ht
  rcases (angle_nonneg o y).eq_or_lt with h0 | h0
  · have ht' : t = 0 := le_antisymm (htθ.trans (hθ.trans h0.symm).le) ht0
    have ho0 : o ≠ 0 := norm_ne_zero_iff.1 (by simp [ho])
    exact ⟨o, ho, by rw [angle_self ho0, ht'], by rw [ht', sub_zero]⟩
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hoy : inner ℝ o y = Real.cos θ := by rw [hθ, cos_angle, ho, hy, mul_one, div_one]
  have hoo : inner ℝ o o = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ho, one_pow]
  have hyy : inner ℝ y y = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  set a : F := (Real.sin θ)⁻¹ • (Real.sin (θ - t) • o + Real.sin t • y) with ha
  have hoa : inner ℝ o a = Real.cos t := by
    rw [ha, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hoo, hoy, inv_mul_eq_iff_eq_mul₀ hsin, Real.sin_sub]
    ring
  have hay : inner ℝ a y = Real.cos (θ - t) := by
    have h := Real.sin_sub θ (θ - t)
    rw [sub_sub_cancel] at h
    rw [ha, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hyy, hoy, inv_mul_eq_iff_eq_mul₀ hsin, h]
    ring
  have haa : inner ℝ a a = (1 : ℝ) := by
    nth_rw 2 [ha]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm o a, hoa, hay, inv_mul_eq_iff_eq_mul₀ hsin, mul_one]
    have h := Real.sin_add (θ - t) t
    rw [sub_add_cancel] at h
    linear_combination -h
  have hna : ‖a‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, haa]
  have hθpi : θ ≤ Real.pi := hπ.le
  refine ⟨a, hna, ?_, ?_⟩
  · rw [angle, hoa, ho, hna, mul_one, div_one, Real.arccos_cos ht0 (htθ.trans hθpi)]
  · rw [angle, hay, hy, hna, mul_one, div_one,
      Real.arccos_cos (sub_nonneg.2 htθ) ((sub_le_self _ ht0).trans hθpi)]

/-- The neighbourhoods of a cap contain the larger cap. -/
private theorem ball_add_subset_thickening (o : S2) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (h : r + ε ≤ Real.pi) : Metric.ball o (r + ε) ⊆ Metric.thickening ε (Metric.ball o r) := by
  refine ball_add_subset_thickening_of_segments hr hε fun y hy t ht ↦ ?_
  rw [Metric.mem_ball', dist_eq_angle] at hy
  rw [dist_eq_angle] at ht
  obtain ⟨a, hna, hoa, hay⟩ := exists_norm_eq_one_angle_eq (norm_eq_of_mem_sphere o)
    (norm_eq_of_mem_sphere y) (hy.trans_le h) ht
  refine ⟨⟨a, mem_sphere_zero_iff_norm.2 hna⟩, ?_, ?_⟩
  · rw [dist_eq_angle]
    exact hoa.le
  · rw [dist_eq_angle, dist_eq_angle]
    exact hay.le

/-- `4πx - x²` is a regular profile on `(0, 4π)`; `4π` is the total area of the sphere
(`riemannianVolume_sphere_univ`). -/
theorem isRegularProfile_sphere :
    IsRegularProfile (ENNReal.ofReal (4 * Real.pi)) fun x ↦ 4 * Real.pi * x - x ^ 2 := by
  refine ⟨by fun_prop, fun x hx ↦ ?_, fun _ ↦ ?_⟩
  · have h1 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hx.2
    nlinarith [mul_pos hx.1 (sub_pos.2 h1)]
  · rw [ENNReal.toReal_ofReal (by positivity)]
    ring

/-- Lévy's isoperimetric inequality of the unit sphere, for the round metric of Tau Ceti. -/
theorem isoperimetricInequality_sphere_roundMetric :
    IsoperimetricInequality (𝓡 2)
      (riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      fun x ↦ 4 * Real.pi * x - x ^ 2 := by
  have hpi := Real.pi_pos
  have htot : riemannianVolume (𝓡 2) S2 univ = ENNReal.ofReal (4 * Real.pi) :=
    riemannianVolume_sphere_univ
  have hmass : ∀ x ∈ massInterval (riemannianVolume (𝓡 2) S2 univ), 0 < x ∧ x < 4 * Real.pi := by
    intro x hx
    rw [htot] at hx
    exact ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hx.2⟩
  have hrad : ∀ r ∈ massInterval (ENNReal.ofReal Real.pi), 0 < r ∧ r < Real.pi := fun r hr ↦
    ⟨hr.1, (ENNReal.ofReal_lt_ofReal_iff hpi).1 hr.2⟩
  refine IsoperimetricInequality.of_thickening (v := fun r ↦ 2 * Real.pi * (1 - Real.cos r))
    (v' := fun r ↦ 2 * Real.pi * Real.sin r) (R := ENNReal.ofReal Real.pi)
    (fun x hx ↦ ?_) (fun r _ ↦ ?_) (fun r hr ↦ ?_) ?_
  · obtain ⟨h0, h1⟩ := hmass x hx
    have h2 : 0 < x / (2 * Real.pi) := by positivity
    have h3 : x / (2 * Real.pi) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h4 : 0 < Real.arccos (1 - x / (2 * Real.pi)) := Real.arccos_pos.2 (by linarith)
    have h5 : Real.arccos (1 - x / (2 * Real.pi)) < Real.pi :=
      (Real.arccos_le_pi _).lt_of_ne fun h ↦ by
        have := Real.arccos_eq_pi.1 h
        linarith
    refine ⟨_, ⟨h4, (ENNReal.ofReal_lt_ofReal_iff hpi).2 h5⟩, ?_⟩
    rw [Real.cos_arccos (by linarith) (by linarith)]
    field_simp
    ring
  · exact (((Real.hasDerivAt_cos r).const_sub 1).const_mul (2 * Real.pi)).congr_deriv (by ring)
  · obtain ⟨h0, h1⟩ := hrad r hr
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0.le h1.le
    exact ⟨by positivity, by linear_combination 4 * Real.pi ^ 2 * Real.sin_sq_add_cos_sq r⟩
  · intro A _ r hr hAr
    obtain ⟨h0, h1⟩ := hrad r hr
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with ε hε
    have hrε : r + ε ≤ Real.pi := by linarith [hε.2]
    obtain ⟨o⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have h := measure_thickening_ball_le exists_isReflection_sphere A o
      (r := r) (by rw [measure_ball_eq o h0.le h1.le]; exact hAr.ge) ε
    rw [← measure_ball_eq o (add_pos h0 hε.1).le hrε]
    exact (measure_mono (ball_add_subset_thickening o h0 hε.1 hrε)).trans h

/-- **Lévy's isoperimetric inequality of the unit sphere**: `|∂A|² ≥ 4π |A| - |A|²`. The
Riemannian structure `g` is the one induced by the inclusion `ι` of the sphere in the space:
`⟪v, w⟫ = ⟪dι(v), dι(w)⟫`, and `V` is its volume. -/
theorem isoperimetricInequality_sphere
    (g : RiemannianBundle fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      TangentSpace (𝓡 2) x)
    (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x)
    (hg : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) x),
      inner ℝ v w = inner ℝ
        (mvfderiv (𝓡 2)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) x v)
        (mvfderiv (𝓡 2)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) x w))
    {V : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hV : IsRiemannianVolume 2 V) :
    IsoperimetricInequality (𝓡 2) V fun x ↦ 4 * Real.pi * x - x ^ 2 := by
  obtain rfl : g = instRiemannianBundleSphere :=
    Bundle.RiemannianBundle.ext fun x v w ↦ (hg x v w).trans (sphereRoundMetric_inner x v w).symm
  rw [hV.eq_riemannianVolume]
  exact isoperimetricInequality_sphere_roundMetric

end AnalysisToolkit.Isoperimetry
