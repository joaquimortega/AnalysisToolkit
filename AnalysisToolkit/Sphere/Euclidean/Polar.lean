/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radius and direction are independent

## Main results

* `lintegral_comp_norm_mul_comp_direction`: in a Euclidean space, the integral of the product of a
  function of the norm and a function of the direction `h / ‖h‖` is the product of the integral of
  the first and the mean of the second over the unit sphere, for the uniform probability measure
  `TauCeti.Probability.uniformSphereMeasure`.

Integrals in polar coordinates without the product structure are
`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`.

**Provenance.** MR4805837, `LinearStatistics/Constants.lean` (same author, Apache-2.0).
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The norm and the direction of a vector are independent for a radial weight:
`∫ g(|h|) F(h/|h|) dh = (∫ g(|h|) dh) (∫ F dσ)`, also if the integral of the weight is infinite.
For a finite radial measure see `TauCeti.Probability.map_sphereDirection_prod_norm_withDensity`.
In dimension `0` this can fail, because the sphere is empty and the right side is `0`. -/
theorem lintegral_comp_norm_mul_comp_direction [Nontrivial E] {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h : E, g ‖h‖ * F (‖h‖⁻¹ • h) =
      (∫⁻ h : E, g ‖h‖) * ∫⁻ ξ : Metric.sphere (0 : E) 1, F ξ ∂uniformSphereMeasure E := by
  set S := (volume : Measure E).toSphere
  have key (F : E → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ h : E, g ‖h‖ * F (‖h‖⁻¹ • h) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * g r) *
          ∫⁻ ξ : Metric.sphere (0 : E) 1, F ξ ∂S := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp [norm_smul, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', mul_assoc]
  have h1 := key 1 measurable_const
  simp only [Pi.one_apply, mul_one, lintegral_const, one_mul] at h1
  have hS0 : S univ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [key F hF, h1, uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul, mul_assoc,
    ← mul_assoc (S univ), ENNReal.mul_inv_cancel hS0 (measure_ne_top _ _), one_mul]

end AnalysisToolkit
