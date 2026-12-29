/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Hardy spaces of the unit disc: definitions

The unit disc is `ball (0 : ℂ) 1`. The unit circle with the normalized measure `dθ / 2π` is
`UnitAddCircle = ℝ / ℤ` with `AddCircle.haarAddCircle`; the point `t` is `e^{2πit}`, which is
`AddCircle.toCircle t`.

## Main definitions

* `AnalysisToolkit.hardyNorm p f`: the supremum over `0 < r < 1` of the `L^p` norms of `f` on the
  circles of radius `r`, for `p : ℝ≥0∞`. It is a quasi-norm if `p < 1`, and it has values in
  `ℝ≥0∞`.
* `AnalysisToolkit.MemHardy p f`: `f` is holomorphic in the disc and `hardyNorm p f < ∞`.
* `AnalysisToolkit.radialLimit f t`: the limit of `f (r e^{2πit})` as `r → 1⁻`.

The Taylor coefficients are `AnalysisToolkit.taylorCoeff` of `AnalysisToolkit.Disc.TaylorCoeff`.

Functions on the disc are functions `ℂ → ℂ`. The Hardy spaces of the torus,
`AnalysisToolkit.Torus.MemHardy`, are another object: functions on `𝕋^ι` with a condition on the
Fourier coefficients. Tau Ceti's `TauCeti.HardySpace` is the case `p = 2` seen on the circle, a
closed subspace of `L²`; see `AnalysisToolkit.hardyNorm_two_diskFunction`.

**Provenance.** `ContractiveHardy/Defs.lean` of MR3858278 (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal

namespace AnalysisToolkit

/-- The norm (a quasi-norm if `p < 1`) of the Hardy space `H^p` of the unit disc: the supremum over
`0 < r < 1` of the `L^p` norms, for `dθ / 2π`, on the circles of radius `r`.

For `p = ∞` and `f` holomorphic in the disc it is the supremum of `|f|`
(`hardyNorm_top`). For `p = 0` the norm of a function continuous in the disc is `0`. The
norm is meant for holomorphic functions: for others it can vanish although `f ≠ 0`, as for the
indicator function of `{0}`. -/
def hardyNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle

/-- `f` belongs to the Hardy space `H^p` of the unit disc: `f` is holomorphic in the disc and
`hardyNorm p f < ∞`. For `p = ∞` these are the bounded holomorphic functions; for `p = 0` the
condition is just holomorphy. This is not `AnalysisToolkit.Torus.MemHardy`, which is a property of
functions on the torus. -/
structure MemHardy (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop where
  /-- `f` is holomorphic in the disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The norm is finite. -/
  hardyNorm_lt_top : hardyNorm p f < ∞

/-- The radial limit of a function of the disc at the point `t` of the circle: the limit of
`f (r e^{2πit})` as `r → 1⁻`, and a junk value if the limit does not exist. -/
def radialLimit (f : ℂ → ℂ) (t : UnitAddCircle) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) fun r ↦ f (r * toCircle t)

end AnalysisToolkit
