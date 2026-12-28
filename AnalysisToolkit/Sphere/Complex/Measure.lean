/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Geometry.Sphere.Unitary
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# The uniform measure of the unit sphere of a complex space

The measure is Tau Ceti's `TauCeti.Probability.uniformSphereMeasure E`, the surface measure divided
by the area of the sphere. Here `E` is a finite dimensional complex inner product space, with its
real inner product.

## Main results

* `normSphereMeasure_eq_uniformSphereMeasure`: the normalized surface measure of `𝕊^d` of
  `AnalysisToolkit.Sphere.Euclidean.Defs` is the same measure.
* `map_linearIsometryEquiv_uniformSphereMeasure`: a complex linear isometry carries the uniform
  measure to the uniform measure; hence the measure is invariant under unitary maps.
* `eq_measure_univ_smul_uniformSphereMeasure_of_map_linearIsometryEquiv`: an s-finite measure on the
  sphere that is invariant under the unitary maps is its total mass times the uniform measure. Tau
  Ceti has this for the invariance under the real orthogonal group.

**Provenance.** arXiv 2603.14568, `Sphere.lean`; MR3403969, `Projective/Volume.lean`
(invariance, and the argument of uniqueness, there on the projective space).
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability

namespace AnalysisToolkit

/-- The normalized surface measure `normSphereMeasure d` of the unit sphere of `ℝ^{d+1}` is the
uniform measure `uniformSphereMeasure` of Tau Ceti. -/
theorem normSphereMeasure_eq_uniformSphereMeasure (d : ℕ) :
    normSphereMeasure d = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [uniformSphereMeasure_def, normSphereMeasure]

/-- The nonempty open subsets of the unit sphere have positive uniform measure. -/
instance isOpenPosMeasure_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (uniformSphereMeasure E).IsOpenPosMeasure := by
  rw [uniformSphereMeasure_def]
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A complex linear isometry `A : E ≃ F`, restricted to the unit spheres, carries the uniform
measure of the sphere of `E` to that of `F`. -/
theorem map_linearIsometryEquiv_uniformSphereMeasure (A : E ≃ₗᵢ[ℂ] F) :
    (uniformSphereMeasure E).map (Subtype.map A fun x hx ↦ by simpa using hx) =
      uniformSphereMeasure F := by
  let W : E ≃ₗᵢ[ℝ] F :=
    { toLinearEquiv :=
        { A.toLinearEquiv.toAddEquiv with
          map_smul' := fun c x ↦ map_real_smul A A.continuous c x }
      norm_map' := A.norm_map }
  exact W.map_uniformSphereMeasure

/-- The action of a unitary map preserves the uniform measure of the sphere. -/
theorem measurePreserving_smul_uniformSphereMeasure (A : E ≃ₗᵢ[ℂ] E) :
    MeasurePreserving (fun ζ : sphere (0 : E) 1 ↦ A • ζ) (uniformSphereMeasure E)
      (uniformSphereMeasure E) := by
  have h : (fun ζ : sphere (0 : E) 1 ↦ A • ζ) = Subtype.map A fun x hx ↦ by simpa using hx :=
    funext fun ζ ↦ Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere A ζ)
  rw [h]
  exact ⟨A.continuous.measurable.subtype_map _, map_linearIsometryEquiv_uniformSphereMeasure A⟩

/-- The uniform measure of the sphere is invariant under the unitary group. -/
instance smulInvariantMeasure_linearIsometryEquiv_uniformSphereMeasure :
    SMulInvariantMeasure (E ≃ₗᵢ[ℂ] E) (sphere (0 : E) 1) (uniformSphereMeasure E) :=
  ⟨fun A _ hs ↦ (measurePreserving_smul_uniformSphereMeasure A).measure_preimage
    hs.nullMeasurableSet⟩

end Isometry

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness of the invariant measure.** An s-finite measure on the unit sphere of a complex
space that is invariant under all unitary maps is its total mass times the uniform measure.

The invariance is asked in the form `ν.map (A • ·) = ν`. From an instance
`SMulInvariantMeasure (E ≃ₗᵢ[ℂ] E) (sphere (0 : E) 1) ν` it is obtained as
`fun A ↦ Measure.ext fun s hs ↦ by rw [Measure.map_apply (measurable_const_smul A) hs,
SMulInvariantMeasure.measure_preimage_smul A hs]`. -/
theorem eq_measure_univ_smul_uniformSphereMeasure_of_map_linearIsometryEquiv
    (ν : Measure (sphere (0 : E) 1)) [SFinite ν]
    (hν : ∀ A : E ≃ₗᵢ[ℂ] E, ν.map (fun ζ ↦ A • ζ) = ν) :
    ν = ν univ • uniformSphereMeasure E := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ _
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hS | ⟨⟨x⟩⟩
  · simp [Measure.eq_zero_of_isEmpty ν]
  have : Nontrivial E := ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  let _ : MeasurableSpace (unitary (E →L[ℂ] E)) := borel _
  have : BorelSpace (unitary (E →L[ℂ] E)) := ⟨rfl⟩
  -- both `ν` and the uniform measure are multiples of the law of a random unitary image of `x`
  have key (ρ : Measure (sphere (0 : E) 1)) [SFinite ρ]
      (hρ : ∀ A : E ≃ₗᵢ[ℂ] E, ρ.map (fun ζ ↦ A • ζ) = ρ) :
      ρ = ρ univ • (TauCeti.haarProb (unitary (E →L[ℂ] E))).map (· • x) := by
    have : SMulInvariantMeasure (unitary (E →L[ℂ] E)) (sphere (0 : E) 1) ρ := by
      refine ⟨fun U s hs ↦ ?_⟩
      have hU : (U • · : sphere (0 : E) 1 → sphere (0 : E) 1) =
          fun ζ ↦ Unitary.linearIsometryEquiv U • ζ :=
        funext fun ζ ↦ (Unitary.linearIsometryEquiv_smul_unitSphere U ζ).symm
      have hm : Measurable fun ζ : sphere (0 : E) 1 ↦ Unitary.linearIsometryEquiv U • ζ :=
        (continuous_const_smul _).measurable
      rw [hU, ← Measure.map_apply hm hs, hρ]
    exact eq_measure_univ_smul_map_smul_const _ ρ x
  have hσ := key (uniformSphereMeasure E) fun A ↦
    (measurePreserving_smul_uniformSphereMeasure A).map_eq
  rw [measure_univ, one_smul] at hσ
  rw [hσ]
  exact key ν hν

end Uniqueness

end AnalysisToolkit
