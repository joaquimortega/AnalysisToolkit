/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.Weyl
public import AnalysisToolkit.Manifold.Spectral.Propagation
public import AnalysisToolkit.Manifold.BallVolume

/-!
# The spectral system of a compact Riemannian manifold is localized

The eigenfunctions of the Laplacian on a nonempty compact connected Riemannian manifold without
boundary, of dimension `m ≥ 1`, form a localized spectral system (`SpectralSystem.IsLocalized`):
balls have volume `c₀ r^m (1 + o(1))`, the local Weyl law holds, the reproducing kernels are bounded
below on the diagonal, and the kernels of smooth even multipliers decay faster than any power, with
a Lipschitz version.

## Main results

* `SpectralSystem.IsLaplace.isLocalized`.

**Provenance.** `BeurlingLandau/Manifold/Localized.lean` of MR2956935 (same author, Apache-2.0).
-/

public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

variable [Nonempty M]

/-- The eigenfunctions of the Laplacian form a localized spectral system. -/
theorem SpectralSystem.IsLaplace.isLocalized {S : SpectralSystem M (riemannianVolume I M)}
    (h : S.IsLaplace I)
    (hm : 1 ≤ finrank ℝ E) : S.IsLocalized (finrank ℝ E) := by
  obtain ⟨c, hc, hprop⟩ := h.exists_hasPropagation
  refine ⟨⟨_, ENNReal.toReal_pos (Metric.measure_ball_pos volume
      (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) one_pos).ne' measure_ball_lt_top.ne,
    fun _ hη ↦ exists_abs_volume_real_ball_sub_le I M hη⟩, ?_, h.diag_pos,
    fun H hH N ↦ kernel_decay_of_propagation hc h.complete hprop h.hasSupBound hH N,
    fun H hH N ↦ kernel_lipschitz_of_propagation hc h.complete hprop h.hasSupBound
      h.hasLipschitzBound hH N⟩
  refine ⟨(4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) /
    Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1), ?_, fun η hη ↦ h.weyl hm hη⟩
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))

end AnalysisToolkit.Spectral
