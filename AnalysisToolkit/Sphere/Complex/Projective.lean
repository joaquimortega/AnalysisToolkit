/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Complex.AffineChart
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.MeasureTheory.Group.Action
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# The invariant probability measure of `ℂℙⁿ`

`ℂℙⁿ` is Tau Ceti's `TauCeti.ComplexProjectiveSpace n`, the unit sphere of `ℂ^{n+1}` modulo the
circle, with the action of the unitary group and its Borel σ-algebra. Mathlib's model is
`Projectivization ℂ (Fin (n + 1) → ℂ)`; Tau Ceti identifies the two in
`TauCeti.Topology.ComplexProjectiveSpace.Projectivization`.

## Main definitions and results

* `projectiveMeasure n`: the image of the uniform probability measure of the sphere. It is a
  probability measure, positive on nonempty open sets and invariant under `U(n + 1)`.
* `eq_measure_univ_smul_projectiveMeasure`: an s-finite measure on `ℂℙⁿ` invariant under
  `U(n + 1)` is its total mass times `projectiveMeasure n`.
* `map_mk_affineUnitVector_fubiniStudyMeasure`: in the affine chart `z ↦ [1 : z]` the measure is
  `fubiniStudyMeasure n`; hence `lintegral_projectiveMeasure`, `integral_projectiveMeasure`, and for
  functions on the sphere invariant under the circle
  `integral_uniformSphereMeasure_eq_integral_fubiniStudyMeasure`.

The charts of `ℂℙⁿ` are in Tau Ceti's `TauCeti.Topology.ComplexProjectiveSpace.Charts` (not compiled
in the package store).

**Provenance.** MR3403969, `Projective/Volume.lean` (invariance and uniqueness, there on
`Projectivization`); the transfer to the chart from arXiv 2603.14568.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability Matrix
open scoped ENNReal

namespace AnalysisToolkit

variable (n : ℕ)

/-- The Borel σ-algebra of `ℂℙⁿ`. -/
instance instMeasurableSpaceComplexProjectiveSpace :
    MeasurableSpace (ComplexProjectiveSpace n) := borel _

/-- The σ-algebra of `ℂℙⁿ` is the Borel one. -/
instance instBorelSpaceComplexProjectiveSpace : BorelSpace (ComplexProjectiveSpace n) := ⟨rfl⟩

/-- The invariant probability measure of `ℂℙⁿ`: the image of the uniform probability measure of
the unit sphere of `ℂ^{n+1}` by the quotient map. -/
def projectiveMeasure : Measure (ComplexProjectiveSpace n) :=
  (uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).map (ComplexProjectiveSpace.mk n)

/-- `projectiveMeasure n` is a probability measure. -/
instance isProbabilityMeasure_projectiveMeasure :
    IsProbabilityMeasure (projectiveMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff
    (ComplexProjectiveSpace.continuous_mk n).aemeasurable).2 inferInstance

/-- The nonempty open subsets of `ℂℙⁿ` have positive measure. -/
instance isOpenPosMeasure_projectiveMeasure : (projectiveMeasure n).IsOpenPosMeasure :=
  (ComplexProjectiveSpace.continuous_mk n).isOpenPosMeasure_map
    (ComplexProjectiveSpace.mk_surjective n)

/-- `projectiveMeasure n` is invariant under the unitary group. -/
instance smulInvariantMeasure_projectiveMeasure :
    SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)
      (projectiveMeasure n) := by
  refine ⟨fun A s hs ↦ ?_⟩
  have hmk := (ComplexProjectiveSpace.continuous_mk n).measurable
  have hpre : ComplexProjectiveSpace.mk n ⁻¹' ((A • ·) ⁻¹' s) =
      (fun ζ ↦ UnitaryGroup.toLinearIsometryEquiv A • ζ) ⁻¹'
        (ComplexProjectiveSpace.mk n ⁻¹' s) := by
    ext ζ
    simp
  rw [projectiveMeasure, Measure.map_apply hmk (measurable_const_smul A hs),
    Measure.map_apply hmk hs, hpre]
  exact (measurePreserving_smul_uniformSphereMeasure _).measure_preimage
    (hmk hs).nullMeasurableSet

/-- **Uniqueness of the invariant measure of `ℂℙⁿ`**: an s-finite measure invariant under the
unitary group is its total mass times `projectiveMeasure n`.

From the form `∀ A, ν.map (A • ·) = ν` of the invariance the instance is
`⟨fun A s hs ↦ by rw [← Measure.map_apply (measurable_const_smul A) hs, h A]⟩`. -/
theorem eq_measure_univ_smul_projectiveMeasure (ν : Measure (ComplexProjectiveSpace n))
    [SFinite ν]
    [SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) ν] :
    ν = ν univ • projectiveMeasure n := by
  let _ : MeasurableSpace (unitaryGroup (Fin (n + 1)) ℂ) := borel _
  have : BorelSpace (unitaryGroup (Fin (n + 1)) ℂ) := ⟨rfl⟩
  set x := ComplexProjectiveSpace.basePoint n
  have hμ := eq_measure_univ_smul_map_smul_const
    (haarProb (unitaryGroup (Fin (n + 1)) ℂ)) (projectiveMeasure n) x
  rw [measure_univ, one_smul] at hμ
  rw [hμ]
  exact eq_measure_univ_smul_map_smul_const _ ν x

/-- **The measure of `ℂℙⁿ` in the affine chart** `z ↦ [1 : z]` is the Fubini–Study measure
`n!/πⁿ (1 + ‖z‖²)^(-(n+1)) dz`. -/
theorem map_mk_affineUnitVector_fubiniStudyMeasure :
    (fubiniStudyMeasure n).map (fun z ↦ ComplexProjectiveSpace.mk n (affineUnitVector z)) =
      projectiveMeasure n := by
  have hmk := (ComplexProjectiveSpace.continuous_mk n).measurable
  ext s hs
  have h := lintegral_uniformSphereMeasure_eq_lintegral_fubiniStudyMeasure (d := n)
    (f := fun ζ ↦ s.indicator 1 (ComplexProjectiveSpace.mk n ζ))
    ((measurable_one.indicator hs).comp hmk)
    fun c ζ ↦ congrArg (s.indicator 1) (ComplexProjectiveSpace.mk_circle_smul n c ζ)
  have hm : Measurable fun z ↦ ComplexProjectiveSpace.mk n (affineUnitVector z) :=
    hmk.comp continuous_affineUnitVector.measurable
  rw [projectiveMeasure, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) hm,
    lintegral_map (measurable_one.indicator hs) hmk, h]

/-- Integrals on `ℂℙⁿ` in the affine chart. -/
theorem lintegral_projectiveMeasure {g : ComplexProjectiveSpace n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂projectiveMeasure n =
      ∫⁻ z, g (ComplexProjectiveSpace.mk n (affineUnitVector z)) ∂fubiniStudyMeasure n := by
  have hm : Measurable fun z ↦ ComplexProjectiveSpace.mk n (affineUnitVector z) :=
    (ComplexProjectiveSpace.continuous_mk n).measurable.comp
      continuous_affineUnitVector.measurable
  rw [← map_mk_affineUnitVector_fubiniStudyMeasure, lintegral_map hg hm]

/-- Bochner integrals on `ℂℙⁿ` in the affine chart. -/
theorem integral_projectiveMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ComplexProjectiveSpace n → F} (hg : AEStronglyMeasurable g (projectiveMeasure n)) :
    ∫ p, g p ∂projectiveMeasure n =
      ∫ z, g (ComplexProjectiveSpace.mk n (affineUnitVector z)) ∂fubiniStudyMeasure n := by
  have hm : Measurable fun z ↦ ComplexProjectiveSpace.mk n (affineUnitVector z) :=
    (ComplexProjectiveSpace.continuous_mk n).measurable.comp
      continuous_affineUnitVector.measurable
  rw [← map_mk_affineUnitVector_fubiniStudyMeasure] at hg ⊢
  exact integral_map hm.aemeasurable hg

variable {n}

/-- **The change of variables to the affine chart** for the Bochner integral of a function on the
unit sphere of `ℂ^{n+1}` that is invariant under the circle. -/
theorem integral_uniformSphereMeasure_eq_integral_fubiniStudyMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → F} (hf : StronglyMeasurable f)
    (hinv : ∀ (c : Circle) ζ, f (c • ζ) = f ζ) :
    ∫ ζ, f ζ ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1))) =
      ∫ z, f (affineUnitVector z) ∂fubiniStudyMeasure n := by
  -- `f` is a strongly measurable function `g` on `ℂℙⁿ`
  let g : ComplexProjectiveSpace n → F :=
    fun p ↦ f (Function.surjInv (ComplexProjectiveSpace.mk_surjective n) p)
  have hg : ∀ ζ, g (ComplexProjectiveSpace.mk n ζ) = f ζ := fun ζ ↦ by
    obtain ⟨c, hc⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff_exists_circle_smul n _ _).1
      (Function.surjInv_eq (ComplexProjectiveSpace.mk_surjective n)
        (ComplexProjectiveSpace.mk n ζ))
    exact (congrArg f hc).symm.trans (hinv c ζ)
  have hgm : StronglyMeasurable g := by
    borelize F
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨fun s hs ↦ ?_,
      hf.isSeparable_range.mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)⟩
    have hb := (ComplexProjectiveSpace.continuous_mk n).map_eq_borel
      (ComplexProjectiveSpace.mk_surjective n)
    change MeasurableSet[borel _] _
    rw [← hb]
    change MeasurableSet (ComplexProjectiveSpace.mk n ⁻¹' (g ⁻¹' s))
    have : ComplexProjectiveSpace.mk n ⁻¹' (g ⁻¹' s) = f ⁻¹' s := by ext ζ; simp [hg]
    rw [this]
    exact hf.measurable hs
  have h := integral_projectiveMeasure n hgm.aestronglyMeasurable
  rw [projectiveMeasure, integral_map (ComplexProjectiveSpace.continuous_mk n).aemeasurable
    hgm.aestronglyMeasurable] at h
  simpa only [hg] using h

end AnalysisToolkit
