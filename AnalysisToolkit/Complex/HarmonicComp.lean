/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Harmonic functions composed with holomorphic ones

If `u` is harmonic on `ℂ`, with values in a real normed space, and `g` is holomorphic, then
`u ∘ g` is harmonic.

## Main results

* `InnerProductSpace.HarmonicAt.comp_analyticAt`: at a point.
* `InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd`: on a set.

**Provenance.** The real-valued statement is in the formalizations of MR2439653 and MR3251742;
here it follows from Tau Ceti's `TauCeti.laplacian_comp_eq_norm_deriv_sq_smul`
(`Δ (u ∘ g) = ‖g'‖² Δu ∘ g`, for values in a real normed space).
-/

public section

open Filter Set
open scoped Topology

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E} {g : ℂ → ℂ}

/-- If `u` is harmonic at `g z` and `g` is holomorphic at `z`, then `u ∘ g` is harmonic at `z`. -/
theorem HarmonicAt.comp_analyticAt {z : ℂ} (hu : HarmonicAt u (g z)) (hg : AnalyticAt ℂ g z) :
    HarmonicAt (u ∘ g) z := by
  refine ⟨hu.1.comp z (hg.contDiffAt.restrict_scalars ℝ), ?_⟩
  filter_upwards [hg.continuousAt.eventually hu.eventually, hg.eventually_analyticAt]
    with w huw hgw
  rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul huw.1 hgw.contDiffAt, huw.2.self_of_nhds]
  simp

/-- If `u` is harmonic on a neighbourhood of `t` and `g` is holomorphic on a neighbourhood of `s`
and maps `s` to `t`, then `u ∘ g` is harmonic on a neighbourhood of `s`. -/
theorem HarmonicOnNhd.comp_analyticOnNhd {s t : Set ℂ} (hu : HarmonicOnNhd u t)
    (hg : AnalyticOnNhd ℂ g s) (hst : MapsTo g s t) : HarmonicOnNhd (u ∘ g) s :=
  fun z hz ↦ (hu _ (hst hz)).comp_analyticAt (hg z hz)

end InnerProductSpace
