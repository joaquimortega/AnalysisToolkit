/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.Lebesgue.WeightedArea

/-!
# Bergman spaces of the unit disc: definitions

## Main definitions

* `AnalysisToolkit.bergmanMeasure α`: the measure `(α+1)/π (1-|z|²)^α dA(z)` on the unit disc,
  `dA` the Lebesgue measure; a probability measure for `α > -1`.
* `AnalysisToolkit.bergmanNorm p α f`: the `L^p` seminorm of `f` for `bergmanMeasure α`.
* `AnalysisToolkit.MemBergman p α f`: `f` belongs to the Bergman space `A^p_α` of the disc.

**Provenance.** `ContractiveHardy/Defs.lean` of MR3858278, `ContractiveBergman/Defs.lean` of
MR3885157 and `MZPolynomials/Defs.lean` of MR4289270 (same author, Apache-2.0). The sources have
three normalizations; here it is the one of the textbooks.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal Real

namespace AnalysisToolkit

/-- The measure `dA_α(z) = (α+1)/π (1-|z|²)^α dA(z)` of the unit disc, `dA` the Lebesgue measure.
It is a probability measure for `α > -1`, and `α = 0` is the normalized area of the disc. For
`α ≤ -1` the density is not positive and the measure is `0`
(`bergmanMeasure_of_le_neg_one`).

Authors who write the Bergman spaces `A^p_β`, `β > 1`, with the measure
`(β-1)/π (1-|z|²)^(β-2) dA`, or with `(β-1) (1-|z|²)^β` times the invariant measure
`dA / (π (1-|z|²)²)`, have `α = β - 2`: see `bergmanMeasure_sub_two` and
`bergmanMeasure_eq_withDensity_hyperbolicArea`. These measures are not the Bergman measures
`N_k⁻¹ B_k μ` of `AnalysisToolkit.Pluripotential`. -/
def bergmanMeasure (α : ℝ) : Measure ℂ :=
  TauCeti.weightedAreaMeasure (ball (0 : ℂ) 1) fun z ↦ (α + 1) / π * (1 - ‖z‖ ^ 2) ^ α

/-- The norm (a quasi-norm if `p < 1`) of the Bergman space `A^p_α` of the unit disc: the `L^p`
seminorm of `f` for `bergmanMeasure α`.

For `α ≤ -1` the measure is `0` and so is the norm; the convention `A^p_{-1} = H^p` of some authors
is not used, see `tendsto_bergmanNorm_nhdsGT_neg_one`. For `p = ∞` and `α > -1` it is the supremum
in the disc if `f` is continuous there (`bergmanNorm_top`); for `p = 0` it is `0` if `f` is
measurable. -/
def bergmanNorm (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  eLpNorm f p (bergmanMeasure α)

/-- `f` belongs to the Bergman space `A^p_α` of the unit disc: it is holomorphic in the disc and
its norm is finite. For `α ≤ -1` this only says that `f` is holomorphic. -/
structure MemBergman (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) : Prop where
  /-- `f` is holomorphic in the disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The norm is finite. -/
  bergmanNorm_lt_top : bergmanNorm p α f < ∞

end AnalysisToolkit
