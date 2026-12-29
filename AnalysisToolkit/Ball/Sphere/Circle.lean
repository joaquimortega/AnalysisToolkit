/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Complex.Measure

/-!
# Invariance of the sphere under the multiplication by unimodular numbers

## Main results

* `integral_uniformSphereMeasure_comp_smul`, `lintegral_uniformSphereMeasure_comp_smul`,
  `uniformSphereMeasure_preimage_smul`: for `|c| = 1` the map `ζ ↦ c ζ` preserves the uniform
  probability measure of the unit sphere of a complex space.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The multiplication by a unimodular `c`, as a unitary map that preserves the sphere. -/
private theorem exists_linearIsometryEquiv_eq_smul {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ A : E ≃ₗᵢ[ℂ] E, ∀ ζ : sphere (0 : E) 1,
      ((A • ζ : sphere (0 : E) 1) : E) = c • (ζ : E) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  let A : E ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv := LinearEquiv.smulOfUnit (R := ℂ) (M := E) (Units.mk0 c hc0)
      norm_map' := fun z ↦ by
        -- the underlying map is the multiplication by `c`
        change ‖c • z‖ = ‖z‖
        rw [norm_smul, hc, one_mul] }
  refine ⟨A, fun ζ ↦ ?_⟩
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  rfl

/-- `∫ f(c ζ) dσ(ζ) = ∫ f dσ` for `|c| = 1`. -/
theorem integral_uniformSphereMeasure_comp_smul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {c : ℂ} (hc : ‖c‖ = 1) (f : E → G) :
    ∫ ζ : sphere (0 : E) 1, f (c • (ζ : E)) ∂uniformSphereMeasure E =
      ∫ ζ : sphere (0 : E) 1, f ζ ∂uniformSphereMeasure E := by
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_eq_smul (E := E) hc
  simp_rw [← hA]
  exact (measurePreserving_smul_uniformSphereMeasure A).integral_comp
    (measurableEmbedding_const_smul A) fun ζ ↦ f ζ

/-- `∫⁻ f(c ζ) dσ(ζ) = ∫⁻ f dσ` for `|c| = 1`, for every function `f`. -/
theorem lintegral_uniformSphereMeasure_comp_smul {c : ℂ} (hc : ‖c‖ = 1) (f : E → ℝ≥0∞) :
    ∫⁻ ζ : sphere (0 : E) 1, f (c • (ζ : E)) ∂uniformSphereMeasure E =
      ∫⁻ ζ : sphere (0 : E) 1, f ζ ∂uniformSphereMeasure E := by
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_eq_smul (E := E) hc
  simp_rw [← hA]
  exact (measurePreserving_smul_uniformSphereMeasure A).lintegral_comp_emb
    (measurableEmbedding_const_smul A) fun ζ ↦ f ζ

/-- The sets `{ζ | P (c ζ)}` and `{ζ | P ζ}` of the sphere have the same measure for `|c| = 1`. -/
theorem uniformSphereMeasure_preimage_smul {c : ℂ} (hc : ‖c‖ = 1) {P : E → Prop}
    (hP : MeasurableSet {z | P z}) :
    uniformSphereMeasure E {ζ : sphere (0 : E) 1 | P (c • (ζ : E))} =
      uniformSphereMeasure E {ζ : sphere (0 : E) 1 | P ζ} := by
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_eq_smul (E := E) hc
  have h : MeasurableSet {ζ : sphere (0 : E) 1 | P ζ} := measurable_subtypeVal hP
  rw [← (measurePreserving_smul_uniformSphereMeasure A).measure_preimage h.nullMeasurableSet]
  simp only [preimage_ofPred_eq, hA]

end AnalysisToolkit
