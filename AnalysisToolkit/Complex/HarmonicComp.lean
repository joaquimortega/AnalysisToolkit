/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Harmonic functions composed with holomorphic ones

If `u` is harmonic on `ℂ`, with values in a real normed space, and `g` is holomorphic, then
`u ∘ g` is harmonic.

## Main results

* `InnerProductSpace.HarmonicAt.comp_analyticAt`: at a point.
* `InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd`: on a set.

**Provenance.** The real-valued statement is in the formalizations of MR2439653 and MR3251742;
here it follows from `AnalysisToolkit.ddbar_comp_of_analyticAt`, and vector values are new.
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
  have hc : ContDiffAt ℝ 2 (u ∘ g) w := huw.1.comp w (hgw.contDiffAt.restrict_scalars ℝ)
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦ ?_
  have hlu : ContDiffAt ℝ 2 (l ∘ u) (g w) := huw.1.continuousLinearMap_comp l
  have h0 : Laplacian.laplacian (l ∘ u) (g w) = 0 := by
    rw [huw.1.laplacian_CLM_comp_left, Function.comp_apply, huw.2.self_of_nhds, Pi.zero_apply,
      map_zero]
  rw [AnalysisToolkit.laplacian_eq_four_mul_ddbar] at h0
  rw [← Function.comp_apply (f := l), ← hc.laplacian_CLM_comp_left,
    AnalysisToolkit.laplacian_eq_four_mul_ddbar,
    show l ∘ u ∘ g = fun x ↦ (l ∘ u) (g x) from rfl,
    AnalysisToolkit.ddbar_comp_of_analyticAt hlu hgw, ← mul_assoc, h0, zero_mul]

/-- If `u` is harmonic on a neighbourhood of `t` and `g` is holomorphic on a neighbourhood of `s`
and maps `s` to `t`, then `u ∘ g` is harmonic on a neighbourhood of `s`. -/
theorem HarmonicOnNhd.comp_analyticOnNhd {s t : Set ℂ} (hu : HarmonicOnNhd u t)
    (hg : AnalyticOnNhd ℂ g s) (hst : MapsTo g s t) : HarmonicOnNhd (u ∘ g) s :=
  fun z hz ↦ (hu _ (hst hz)).comp_analyticAt (hg z hz)

end InnerProductSpace
