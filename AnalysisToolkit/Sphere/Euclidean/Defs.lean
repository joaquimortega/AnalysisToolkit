/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The unit sphere of `ℝ^{d+1}`: definitions

`Sph d` is the unit sphere `𝕊^d` of `EuclideanSpace ℝ (Fin (d + 1))`. The metric that Mathlib puts
on it is the chordal one, `dist u v = ‖u - v‖`, with values in `[0, 2]`; this is twice
`chordalDist` of `AnalysisToolkit.Sphere.Chordal` (through the stereographic projection, for
`d = 2`).

## Main definitions

* `geoDist u v = arccos ⟨u, v⟩`: the geodesic distance, on the unit sphere of any real inner
  product space; `sphericalCap u r`: the points at geodesic distance `< r` from `u`.
* `sphereMeasure d`: the surface measure of `𝕊^d`, not normalized (`volume.toSphere`);
  `normSphereMeasure d`: the same divided by the area of the sphere, a probability measure.
* `restrictSphere d`: the restriction of a complex polynomial in `d + 1` variables to `𝕊^d`.
* `spherePolys d L`: the restrictions of the polynomials of degree at most `L`;
  `spherePolysDim d L` is its dimension.
* `sphericalHarmonics d l`: the restrictions of the harmonic homogeneous polynomials of degree `l`.

**Provenance.** `HarmonicEnsemble/Defs.lean` of MR3550366 and `FeketeSphere/Defs.lean` of
MR2726443 (same author, Apache-2.0). Renamed: `cap` to `sphericalCap`, `surface` to
`sphereMeasure`, `normSurface` to `normSphereMeasure`, `evalSph` to `restrictSphere`, `polySpace`
to `spherePolys`, `dimPoly` to `spherePolysDim`, `harmonicSpace` to `sphericalHarmonics`. The
geodesic distance and the caps are now on the unit sphere of any real inner product space.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace AnalysisToolkit

/-- The unit sphere `𝕊^d` of `ℝ^{d+1}`. -/
abbrev Sph (d : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The geodesic distance `arccos ⟨u, v⟩` of two points of the unit sphere: the angle between the
two vectors. -/
def geoDist (u v : sphere (0 : E) 1) : ℝ :=
  Real.arccos (inner ℝ (u : E) (v : E))

/-- The spherical cap of centre `u` and radius `r`: the points at geodesic distance `< r`. -/
def sphericalCap (u : sphere (0 : E) 1) (r : ℝ) : Set (sphere (0 : E) 1) := {v | geoDist u v < r}

end InnerProductSpace

/-- The surface measure of `𝕊^d`, of total mass the area of the sphere. -/
abbrev sphereMeasure (d : ℕ) : Measure (Sph d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- The surface measure of `𝕊^d` divided by the area of the sphere. -/
def normSphereMeasure (d : ℕ) : Measure (Sph d) := (sphereMeasure d univ)⁻¹ • sphereMeasure d

/-- The surface measure of the sphere is not zero. -/
instance neZero_sphereMeasure (d : ℕ) : NeZero (sphereMeasure d) :=
  ⟨Measure.toSphere_ne_zero _⟩

/-- The normalized surface measure is a probability measure. -/
instance isProbabilityMeasure_normSphereMeasure (d : ℕ) :
    IsProbabilityMeasure (normSphereMeasure d) := by
  unfold normSphereMeasure
  infer_instance

/-- The coordinate `u ↦ u_i` as a continuous complex function on the sphere. -/
def complexSphereCoord (d : ℕ) (i : Fin (d + 1)) : C(Sph d, ℂ) :=
  ⟨fun u ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ), by fun_prop⟩

/-- Restriction to the sphere of polynomials in `d + 1` variables with complex coefficients. -/
def restrictSphere (d : ℕ) : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] C(Sph d, ℂ) :=
  MvPolynomial.aeval (complexSphereCoord d)

/-- The restrictions to `𝕊^d` of the polynomials of degree at most `L`. -/
def spherePolys (d L : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℂ L).map (restrictSphere d).toLinearMap

/-- The spherical harmonics of degree `l`: restrictions to the sphere of the homogeneous
polynomials `p` of degree `l` that are harmonic, `∑ᵢ ∂²p/∂Xᵢ² = 0`. -/
def sphericalHarmonics (d l : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ l ⊓
    LinearMap.ker (∑ i, (MvPolynomial.pderiv i).toLinearMap ∘ₗ
      (MvPolynomial.pderiv i).toLinearMap)).map (restrictSphere d).toLinearMap

/-- The dimension of the space of the polynomials of degree at most `L` on `𝕊^d`. -/
def spherePolysDim (d L : ℕ) : ℕ := Module.finrank ℂ (spherePolys d L)

end AnalysisToolkit
