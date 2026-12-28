/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Stereographic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The area of the round sphere in coordinates, and the area of a spherical cap

The Riemannian volume of the round unit sphere is Mathlib's surface measure `volume.toSphere`. For
the sphere `𝕊²` of `ℝ³` it is `4π` times the image of `chordalMeasure`, the measure
`dm / (π (1 + |z|²)²)` of the plane, under the inverse stereographic projection, and the spherical
cap of angular radius `r` has area `2π (1 - cos r)`.

## Main results

* `riemannianVolume_sphere_eq_toSphere`: in every dimension.
* `map_riemannianVolume_sphere_eq`: the area in stereographic coordinates.
* `riemannianVolume_sphere_univ`: the total area is `4π` (`TauCeti.riemannianTotalVolume_sphere` has
  the total volume in every dimension, as a real number).
* `riemannianVolume_sphere_cap`: the area of a cap.

**Provenance.** MR4929479, `Monotonicity/Isoperimetric/SphereArea.lean`. Changes: the spherical
measure is `chordalMeasure`, and the proofs use the stereographic projection and Archimedes' theorem
of `AnalysisToolkit.Sphere.Stereographic`; the identification with `volume.toSphere` is new.
-/

public section

open MeasureTheory Module Set Metric Bundle TauCeti TauCeti.Manifold InnerProductGeometry
open scoped ContDiff ENNReal Topology Manifold RealInnerProductSpace EuclideanSpace

namespace AnalysisToolkit.Isoperimetry

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The unit sphere of `ℝ³` (local notation). -/
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **The Riemannian volume of the round unit sphere is the surface measure** `volume.toSphere`. -/
theorem riemannianVolume_sphere_eq_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) = (volume : Measure E).toSphere := by
  have h : MeasurableEmbedding (Subtype.val : sphere (0 : E) 1 → E) :=
    .subtypeVal isClosed_sphere.measurableSet
  have hn : finrank ℝ E - 1 = n := by rw [Fact.out (p := finrank ℝ E = n + 1)]; rfl
  rw [← h.comap_map (riemannianVolume (𝓡 n) (sphere (0 : E) 1)),
    map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure,
    ← hn, euclideanHausdorffMeasure_restrict_sphere, h.comap_map]

/-- The area of the unit sphere of `ℝ³`, read in the coordinate
`x ↦ (x₀ + i x₁) / (1 - x₂)` of the stereographic projection, is `4π` times the measure
`dm / (π (1 + |z|²)²)`. -/
theorem map_riemannianVolume_sphere_eq :
    (riemannianVolume (𝓡 2) Sphere2).map
        (fun x ↦ ((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) / (1 - (x.val 2 : ℂ))) =
      ENNReal.ofReal (4 * Real.pi) • chordalMeasure := by
  set P : Sphere2 → ℂ := fun x ↦
    ((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) / (1 - (x.val 2 : ℂ)) with hP
  have hPm : Measurable P := by
    rw [hP]
    fun_prop
  have hinv : P ∘ sphereOfComplex = id := by
    funext z
    have h1 : (1 : ℂ) + (‖z‖ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
    have h2 : (1 : ℂ) - ((‖z‖ : ℂ) ^ 2 - 1) / (1 + (‖z‖ : ℂ) ^ 2) =
        2 / (1 + (‖z‖ : ℂ) ^ 2) := by
      field_simp
      ring
    simp only [hP, sphereOfComplex, Function.comp_apply, id_eq, Matrix.cons_val]
    push_cast
    rw [h2]
    field_simp
    exact Complex.re_add_im z
  have h4 : ENNReal.ofReal (4 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h : riemannianVolume (𝓡 2) Sphere2 =
      ENNReal.ofReal (4 * Real.pi) • chordalMeasure.map sphereOfComplex := by
    rw [riemannianVolume_sphere_eq_toSphere, map_sphereOfComplex_chordalMeasure, smul_smul,
      ENNReal.mul_inv_cancel h4 ENNReal.ofReal_ne_top, one_smul]
  rw [h, Measure.map_smul _ hPm.aemeasurable,
    Measure.map_map hPm continuous_sphereOfComplex.measurable, hinv, Measure.map_id]

/-- The total area of the unit sphere of `ℝ³` is `4π`. -/
theorem riemannianVolume_sphere_univ :
    riemannianVolume (𝓡 2) Sphere2 univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [riemannianVolume_sphere_eq_toSphere, toSphere_univ_fin_three]

/-- **The area of a spherical cap** of angular radius `r ∈ [0, π]` is `2π (1 - cos r)`. -/
theorem riemannianVolume_sphere_cap (o : Sphere2) {r : ℝ} (hr : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    riemannianVolume (𝓡 2) Sphere2 {x | angle (o : EuclideanSpace ℝ (Fin 3)) x < r} =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
  -- The area is invariant under reflections: move the centre to the north pole.
  let N : Sphere2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  set U := (ℝ ∙ ((o : EuclideanSpace ℝ (Fin 3)) - N))ᗮ.reflection
  have hU : U o = N := Submodule.reflection_sub (by simp)
  set f : Sphere2 → Sphere2 := Subtype.map U fun x hx ↦ by simpa using hx
  have hf : Continuous f := Continuous.subtype_map U.continuous _
  have hmap : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).map f =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [U.map_toSphere, U.measurePreserving.map_eq]
  set G : ℝ → ℝ≥0∞ := (Ioi (Real.cos r)).indicator 1 with hG
  have hGm : Measurable G := measurable_one.indicator measurableSet_Ioi
  have hcap : {x : Sphere2 | angle (o : EuclideanSpace ℝ (Fin 3)) x < r} =
      f ⁻¹' ((fun x : Sphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' Ioi (Real.cos r)) := by
    ext x
    have h2 : (f x : EuclideanSpace ℝ (Fin 3)) 2 =
        inner ℝ (o : EuclideanSpace ℝ (Fin 3)) x := by
      rw [← U.inner_map_map (o : EuclideanSpace ℝ (Fin 3)), hU]
      simp [N, f, EuclideanSpace.inner_single_left]
    have h3 : Real.cos (angle (o : EuclideanSpace ℝ (Fin 3)) x) =
        inner ℝ (o : EuclideanSpace ℝ (Fin 3)) x := by
      rw [cos_angle, norm_eq_of_mem_sphere o, norm_eq_of_mem_sphere x, mul_one, div_one]
    rw [mem_preimage, mem_preimage, mem_Ioi, mem_ofPred_eq, h2, ← h3]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hr, hrpi⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩).symm
  have hm : MeasurableSet
      ((fun x : Sphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' Ioi (Real.cos r)) :=
    measurableSet_Ioi.preimage (by fun_prop)
  have h1 : ∀ x : Sphere2, ((fun x : Sphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
      Ioi (Real.cos r)).indicator (1 : Sphere2 → ℝ≥0∞) x =
      G ((x : EuclideanSpace ℝ (Fin 3)) 2) := fun _ ↦ rfl
  have hI : Ioi (Real.cos r) ∩ Ioo (-1 : ℝ) 1 = Ioo (Real.cos r) 1 := by
    rw [inter_comm, Ioo_inter_Ioi, max_eq_right (Real.neg_one_le_cos r)]
  rw [riemannianVolume_sphere_eq_toSphere, hcap, ← Measure.map_apply hf.measurable hm, hmap,
    ← lintegral_indicator_one hm]
  simp only [h1]
  rw [lintegral_toSphere_height hGm, hG, lintegral_indicator_one measurableSet_Ioi,
    Measure.restrict_apply measurableSet_Ioi, hI, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity)]

end AnalysisToolkit.Isoperimetry
