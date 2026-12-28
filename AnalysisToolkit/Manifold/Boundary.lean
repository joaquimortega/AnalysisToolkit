/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Hypersurface measure, smooth boundaries and isoperimetric inequalities

The notions needed to state an isoperimetric inequality on a Riemannian manifold. This file imports
only Mathlib.

## Main definitions

* `AnalysisToolkit.RiemannianManifold.hypersurfaceMeasure I M`: the `(n - 1)`-dimensional Hausdorff
  measure of the Riemannian distance of a manifold of dimension `n`, normalized as in Euclidean
  space (`MeasureTheory.Measure.euclideanHausdorffMeasure`).
* `AnalysisToolkit.RiemannianManifold.HasSmoothBoundary I A`: the set `A` is locally `{ρ < 0}` near
  its boundary, `ρ` smooth with `dρ ≠ 0`.
* `AnalysisToolkit.RiemannianManifold.IsoperimetricInequality I V h`: `h (V A) ≤ |∂A|²` for the open
  relatively compact `A` with smooth boundary and `0 < V A < V univ`. The measure `V` of the sets is
  a parameter; the regularity of `h` is not part of the definition.

The perimeter is squared: in the Euclidean plane `h x = 4 π x`.

**Provenance.** MR4929479, `Monotonicity/Defs.lean`. The volume measure is now a parameter of the
inequality, and the hypotheses on `h` that were fields of it form the separate predicate
`AnalysisToolkit.RiemannianManifold.IsRegularProfile`.
-/

@[expose] public section

open MeasureTheory Module Set Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The `(n - 1)`-dimensional Hausdorff measure of the Riemannian distance on a manifold modelled on
a space of dimension `n`, normalized as in Euclidean space (so that on a smooth hypersurface it is
the Riemannian area; this identity is not proved here). For `n = 1` it is the counting measure. For
`n = 0` the truncated subtraction gives the counting measure too. -/
noncomputable def hypersurfaceMeasure [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] : Measure M :=
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  μHE[finrank ℝ E - 1]

variable {M}

/-- The set `A` (usually open) has smooth boundary: every point `p` of its frontier has an open
neighbourhood `W` and a function `ρ`, smooth on `W`, with `ρ p = 0`, `dρ p ≠ 0` and
`A ∩ W = {x ∈ W | ρ x < 0}`. So `A` lies on one side of its boundary (slits and punctures are
excluded); a set with empty frontier satisfies the condition. -/
def HasSmoothBoundary (A : Set M) : Prop :=
  ∀ p ∈ frontier A, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ρ : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ ρ W ∧
    ρ p = 0 ∧ mfderiv I 𝓘(ℝ) ρ p ≠ 0 ∧ A ∩ W = {x ∈ W | ρ x < 0}

/-- **The isoperimetric inequality** `h (V A) ≤ |∂A|²`: it holds for every open set `A` with compact
closure and smooth boundary such that `0 < V A < V univ`. The measure `V` is meant to be the
Riemannian volume, and the boundary is measured by `hypersurfaceMeasure`. For instance
`h x = 4 π x` in the Euclidean plane. Nothing is asked of `h`; see `IsRegularProfile`.

A union of components has empty frontier. So if `M` has a compact component that is not all of `M`,
the inequality forces `h ≤ 0` at its volume and cannot hold with a positive profile. -/
def IsoperimetricInequality [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] (V : Measure M) (h : ℝ → ℝ) : Prop :=
  ∀ A : Set M, IsOpen A → IsCompact (closure A) → HasSmoothBoundary I A → 0 < V A → V A < V univ →
    ENNReal.ofReal (h (V A).toReal) ≤ hypersurfaceMeasure I M (frontier A) ^ 2

variable {I} in
omit [FiniteDimensional ℝ E] in
/-- The isoperimetric inequality for a set whose volume, as a real number, is positive and less than
the total volume. -/
theorem IsoperimetricInequality.le_sq [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] {V : Measure M} {h : ℝ → ℝ}
    (hiso : IsoperimetricInequality I V h) {A : Set M} (hA : IsOpen A)
    (hAc : IsCompact (closure A)) (hAs : HasSmoothBoundary I A)
    (hm : 0 < (V A).toReal ∧ ENNReal.ofReal (V A).toReal < V univ) :
    ENNReal.ofReal (h (V A).toReal) ≤ hypersurfaceMeasure I M (frontier A) ^ 2 := by
  obtain ⟨h0, h1⟩ := hm
  have h2 := ENNReal.toReal_pos_iff.1 h0
  rw [ENNReal.ofReal_toReal h2.2.ne] at h1
  exact hiso A hA hAc hAs h2.1 h1

end AnalysisToolkit.RiemannianManifold
