/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Complex.Measure
public import AnalysisToolkit.Sphere.Euclidean.Geodesic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Total variation and perimeter on the unit sphere

De Giorgi's total variation and perimeter on the unit sphere of a finite dimensional real inner
product space `E`, and the objects of the theorems of Bourgain–Brezis–Mironescu and Dávila on
`𝕊^d`. The measure is the normalized surface measure, `TauCeti.Probability.uniformSphereMeasure E`,
which is `normSphereMeasure d` if `E = ℝ^{d+1}`. All the energies take values in `[0, ∞]`.

## Main definitions

* `IsSphereTangent φ`: the vector field `φ` of `E` is tangent to the unit sphere at its points.
* `sphereDiv φ x`: the divergence on the sphere, `tr Dφ(x) - ⟨Dφ(x) x, x⟩`.
* `sphereTotalVariation f`: the supremum of `∫ f div φ` over the smooth tangent fields with
  `|φ| ≤ 1`; `spherePerimeter A`: the total variation of the indicator function of `A`. If `A` is a
  domain with smooth boundary, it is the area of the boundary divided by the area of the sphere.
* `IsSphereWeakGradient f G`, `sphereGradEnergy p f`: the weak gradient and `∫ |∇f|^p`.
* `sphereInteraction p ϱ f`: `∬ |f x - f y|^p / θ(x, y)^p ϱ (θ(x, y))`, with the geodesic distance.
* `IsSphereMollifier d l ϱ`: a family of radial mollifiers on `𝕊^d`.

The total variation and the perimeter depend only on the almost everywhere class of the function and
of the set (`sphereTotalVariation_congr_ae`, `spherePerimeter_congr_ae`).

**Provenance.** MR4805837, `LinearStatistics/Defs.lean` (same author, Apache-2.0). The total
variation and the perimeter are defined on the unit sphere of any space `E`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector field `φ` of `E` is tangent to the unit sphere at the points of the sphere. -/
def IsSphereTangent (φ : E → E) : Prop :=
  ∀ x : sphere (0 : E) 1, ⟪φ x, (x : E)⟫_ℝ = 0

/-- The divergence on the unit sphere of a tangent vector field: the trace of the derivative on the
tangent space, `tr Dφ(x) - ⟨Dφ(x) x, x⟩`. -/
def sphereDiv (φ : E → E) (x : sphere (0 : E) 1) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) - ⟪fderiv ℝ φ x x, (x : E)⟫_ℝ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **total variation** of a function on the unit sphere, with respect to the normalized
surface measure: the supremum of `∫ f div φ` over the smooth tangent fields with `|φ| ≤ 1`. It is
meaningful for integrable `f`. -/
def sphereTotalVariation (f : sphere (0 : E) 1 → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : E → E) (_ : ContDiff ℝ ∞ φ) (_ : IsSphereTangent φ)
    (_ : ∀ x : sphere (0 : E) 1, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x, f x * sphereDiv φ x ∂uniformSphereMeasure E)

/-- **De Giorgi's perimeter** of a subset of the unit sphere, with respect to the normalized surface
measure. It is meaningful for measurable `A`. -/
def spherePerimeter (A : Set (sphere (0 : E) 1)) : ℝ≥0∞ :=
  sphereTotalVariation (A.indicator 1)

/-- The total variation depends only on the almost everywhere class of the function. On `𝕊^d` the
measure is `normSphereMeasure d` (`normSphereMeasure_eq_uniformSphereMeasure`). -/
theorem sphereTotalVariation_congr_ae {f g : sphere (0 : E) 1 → ℝ}
    (h : f =ᵐ[uniformSphereMeasure E] g) : sphereTotalVariation f = sphereTotalVariation g := by
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    congrArg _ (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

/-- The perimeter does not change if the set is modified on a set of measure zero. On `𝕊^d` the
measure is `normSphereMeasure d` (`normSphereMeasure_eq_uniformSphereMeasure`). -/
theorem spherePerimeter_congr_ae {A B : Set (sphere (0 : E) 1)}
    (h : A =ᵐ[uniformSphereMeasure E] B) : spherePerimeter A = spherePerimeter B :=
  sphereTotalVariation_congr_ae (indicator_ae_eq_of_ae_eq_set h)

end InnerProductSpace

section Sph

variable {d : ℕ}

/-- The total variation on `𝕊^d`, with `normSphereMeasure d`. -/
theorem sphereTotalVariation_eq (f : Sph d → ℝ) :
    sphereTotalVariation f =
      ⨆ (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
        (_ : ContDiff ℝ ∞ φ) (_ : IsSphereTangent φ) (_ : ∀ x : Sph d, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x, f x * sphereDiv φ x ∂normSphereMeasure d) := by
  rw [sphereTotalVariation, ← normSphereMeasure_eq_uniformSphereMeasure]

/-- `G` is the weak gradient of `f` on the sphere: a tangent field with
`∫ f div φ = -∫ ⟨G, φ⟩` for every smooth tangent field `φ`. -/
structure IsSphereWeakGradient (f : Sph d → ℝ) (G : Sph d → EuclideanSpace ℝ (Fin (d + 1))) :
    Prop where
  /-- The function is integrable. -/
  integrable : Integrable f (normSphereMeasure d)
  /-- The gradient is integrable. -/
  integrable_gradient : Integrable G (normSphereMeasure d)
  /-- The gradient is tangent. -/
  inner_eq_zero (x : Sph d) : ⟪G x, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0
  /-- Integration by parts. -/
  integral_mul_sphereDiv (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (hφ : ContDiff ℝ ∞ φ) (ht : IsSphereTangent φ) :
    ∫ x, f x * sphereDiv φ x ∂normSphereMeasure d = -∫ x, ⟪G x, φ x⟫_ℝ ∂normSphereMeasure d

/-- The energy `∫ |∇f|^p` on the sphere, with the weak gradient; it is `∞` if `f` has none. -/
def sphereGradEnergy (p : ℝ) (f : Sph d → ℝ) : ℝ≥0∞ :=
  ⨅ (G : Sph d → EuclideanSpace ℝ (Fin (d + 1))) (_ : IsSphereWeakGradient f G),
    ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d

/-- The double integral `∬ |f x - f y|^p / θ(x, y)^p ϱ (θ(x, y))`, where `θ` is the geodesic
distance. -/
def sphereInteraction (p : ℝ) (ϱ : ℝ → ℝ≥0∞) (f : Sph d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y)
    ∂normSphereMeasure d ∂normSphereMeasure d

/-- A family of **radial mollifiers** on `𝕊^d`: measurable functions `ϱ i` of the geodesic distance
`θ` with `∫ ϱ i (θ(x, y)) dσ(x) → 1` and `∫_{θ(x, y) ≥ δ} ϱ i (θ(x, y)) dσ(x) → 0` for every
`δ > 0`. -/
structure IsSphereMollifier (d : ℕ) {ι : Type*} (l : Filter ι) (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- The total mass tends to one. -/
  tendsto_lintegral (y : Sph d) :
    Tendsto (fun i ↦ ∫⁻ x, ϱ i (geoDist x y) ∂normSphereMeasure d) l (𝓝 1)
  /-- The mass far from the centre tends to zero. -/
  tendsto_compl_cap (y : Sph d) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in {x | δ ≤ geoDist x y}, ϱ i (geoDist x y) ∂normSphereMeasure d) l
      (𝓝 0)

end Sph

end AnalysisToolkit
