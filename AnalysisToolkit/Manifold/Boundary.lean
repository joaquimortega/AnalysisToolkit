/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Hypersurface measure and smooth boundaries
-/

@[expose] public section

open MeasureTheory Module Set Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The `(n - 1)`-dimensional Hausdorff measure on a Riemannian manifold of dimension `n`, for the
Riemannian distance. It is normalized as in Euclidean space: on a smooth hypersurface it is the
Riemannian area. For `n = 1` it is the counting measure, and for `n = 2` the length. It is used only
for `n ≥ 1`. -/
noncomputable def hypersurfaceMeasure [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] : Measure M :=
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  μHE[finrank ℝ E - 1]

variable {M}

/-- The open set `A` has smooth boundary: near every point `p` of its boundary, `A` is the set where
`ρ < 0`, for a smooth function `ρ` with `ρ(p) = 0` and `dρ(p) ≠ 0`. -/
def HasSmoothBoundary (A : Set M) : Prop :=
  ∀ p ∈ frontier A, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ρ : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ ρ W ∧
    ρ p = 0 ∧ mfderiv I 𝓘(ℝ) ρ p ≠ 0 ∧ A ∩ W = {x ∈ W | ρ x < 0}

/-- **The isoperimetric inequality** `h(|A|) ≤ |∂A|²` with respect to the measure `V`, meant for the
Riemannian volume: it holds for the open sets `A` with compact closure and smooth boundary,
`0 < |A| < |M|`. The boundary is measured by `hypersurfaceMeasure`. For instance `h x = 4πx` in the
Euclidean plane. -/
def IsoperimetricInequality [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] (V : Measure M) (h : ℝ → ℝ) : Prop :=
  ∀ A : Set M, IsOpen A → IsCompact (closure A) → HasSmoothBoundary I A → 0 < V A → V A < V univ →
    ENNReal.ofReal (h (V A).toReal) ≤ hypersurfaceMeasure I M (frontier A) ^ 2

end AnalysisToolkit.RiemannianManifold
