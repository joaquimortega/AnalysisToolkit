/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Stereographic
public import AnalysisToolkit.Sphere.Euclidean.Defs

/-!
# The sphere `𝕊²` and the plane

The two descriptions of `𝕊²` in the library agree: `Sph 2` is the unit sphere of `ℝ³` of
`AnalysisToolkit.Sphere.Stereographic`, and the stereographic projection carries `chordalMeasure`
of the plane to the normalized surface measure `normSphereMeasure 2`. The chordal distance
`‖u - v‖` of `Sph 2` is twice `chordalDist` (`dist_sphereOfComplex`).

## Main results

* `sphereMeasure_two_univ`: the area of `𝕊²` is `4π`.
* `map_sphereOfComplex_eq_normSphereMeasure`.
-/

public section

open MeasureTheory Set

namespace AnalysisToolkit

/-- The area of the unit sphere of `ℝ³` is `4π`. -/
theorem sphereMeasure_two_univ : sphereMeasure 2 univ = ENNReal.ofReal (4 * Real.pi) :=
  toSphere_univ_fin_three

/-- The inverse stereographic projection carries `chordalMeasure` to the normalized surface measure
of `𝕊²`. -/
theorem map_sphereOfComplex_eq_normSphereMeasure :
    chordalMeasure.map sphereOfComplex = normSphereMeasure 2 := by
  rw [normSphereMeasure, sphereMeasure_two_univ]
  exact map_sphereOfComplex_chordalMeasure

end AnalysisToolkit
