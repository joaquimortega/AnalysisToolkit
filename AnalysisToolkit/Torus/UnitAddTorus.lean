/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Fourier
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# The torus of circles and Mathlib's additive torus

The Fourier coefficients of this library are functions on `Circle` and `ι → Circle`; Mathlib's are
functions on `AddCircle T` and, for finitely many variables, on `UnitAddTorus d`. The coefficients
correspond under `AddCircle.toCircle`.

## Main results

* `AnalysisToolkit.Torus.fourierCoeff_comp_toCircle`: the Fourier coefficients on `AddCircle T`.
* `AnalysisToolkit.Torus.measurePreserving_toCircle_pi`,
  `AnalysisToolkit.Torus.mFourierCoeff_comp_toCircle`: the same for `UnitAddTorus d`.

**Provenance.** Written for this library; no source in a paper.
-/

open MeasureTheory
open scoped ComplexConjugate

public section

namespace AnalysisToolkit.Torus

/-- The Fourier coefficients on `AddCircle T` of `g ∘ AddCircle.toCircle` are the integrals of
`w ^ (-n) * g w` over the circle. -/
theorem fourierCoeff_comp_toCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ} [Fact (0 < T)] (g : Circle → E) (n : ℤ) :
    AddCircle.fourierCoeff (T := T) (g ∘ AddCircle.toCircle) n =
      ∫ w, (w : ℂ) ^ (-n) • g w ∂haarC := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  have he : MeasurableEmbedding (AddCircle.toCircle : AddCircle T → Circle) := by
    have h := (AddCircle.homeomorphCircle hT).measurableEmbedding
    rwa [funext (AddCircle.homeomorphCircle_apply hT)] at h
  rw [← (measurePreserving_toCircle T).integral_comp he]
  unfold AddCircle.fourierCoeff
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
    Circle.coe_zpow]

variable {d : Type*} [Fintype d]

/-- The map `t ↦ (e^{2πi t_j})_j` from `UnitAddTorus d` to `d → Circle` maps the volume to the Haar
probability measure. -/
theorem measurePreserving_toCircle_pi :
    MeasurePreserving (fun (t : UnitAddTorus d) (j : d) ↦ AddCircle.toCircle (t j)) volume
      (haarT d) := by
  have h : MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle) volume haarC := by
    rw [← TauCeti.UnitAddCircle.haarAddCircle_eq_volume]
    exact measurePreserving_toCircle 1
  have : IsProbabilityMeasure haarC := inferInstance
  rw [haarT_eq_pi]
  exact measurePreserving_pi _ _ fun _ ↦ h

/-- Mathlib's monomial `UnitAddTorus.mFourier` is the monomial `mono` at the corresponding point of
`d → Circle`. -/
theorem mono_toCircle_eq_mFourier (n : d → ℤ) (t : UnitAddTorus d) :
    mono (Finsupp.equivFunOnFinite.symm n) (fun j ↦ AddCircle.toCircle (t j)) =
      UnitAddTorus.mFourier n t := by
  rw [mono, Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Finsupp.coe_equivFunOnFinite_symm, AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
      Circle.coe_zpow]

/-- Mathlib's Fourier coefficients on `UnitAddTorus d` are the coefficients `coeff` on
`d → Circle`. -/
theorem mFourierCoeff_comp_toCircle (f : (d → Circle) → ℂ) (n : d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t : UnitAddTorus d ↦ f fun j ↦ AddCircle.toCircle (t j)) n =
      coeff f (Finsupp.equivFunOnFinite.symm n) := by
  have he : MeasurableEmbedding
      (fun (t : UnitAddTorus d) (j : d) ↦ AddCircle.toCircle (t j)) := by
    have h := (Homeomorph.piCongrRight fun _ : d ↦
      AddCircle.homeomorphCircle (one_ne_zero' ℝ)).measurableEmbedding
    convert h using 1
    funext t j
    simp [AddCircle.homeomorphCircle_apply]
  have h := measurePreserving_toCircle_pi.integral_comp he
    fun z ↦ f z * conj (mono (Finsupp.equivFunOnFinite.symm n) z)
  refine Eq.trans ?_ h
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [mono_toCircle_eq_mFourier, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]

end AnalysisToolkit.Torus
