/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Boundary

/-!
# Neighbourhoods for the Riemannian distance

If the distance of a manifold is already the distance of its Riemannian metric, then the
neighbourhoods of a set for the distance `EMetricSpace.ofRiemannianMetric` are the usual ones. The
statements about `AnalysisToolkit.RiemannianManifold.hypersurfaceMeasure` use the latter distance.

## Main results

* `thickening_ofRiemannianMetric`.

**Provenance.** MR4929479, `Monotonicity/Isoperimetric/Thickening.lean`. Change: docstrings.
-/

@[expose] public section

open Bundle
open scoped ContDiff Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- In a manifold whose distance is the Riemannian distance, the neighbourhoods for the distance
`EMetricSpace.ofRiemannianMetric` of the Riemannian metric are the usual neighbourhoods. -/
theorem thickening_ofRiemannianMetric (ε : ℝ) (A : Set M) :
    @Metric.thickening M (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace ε A =
      Metric.thickening ε A := by
  have h : (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace =
      (inferInstance : PseudoEMetricSpace M) :=
    PseudoEMetricSpace.ext <| by
      ext x y
      exact (IsRiemannianManifold.out x y).symm
  rw [h]

end AnalysisToolkit.Isoperimetry
