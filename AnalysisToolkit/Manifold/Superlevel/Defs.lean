/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Hausdorff
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Superlevel sets of a function with `Δu ≥ -c`: definitions

## Main definitions

* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible I u U τ c`: `u` is `C²` on the open set
  `U`, its superlevel sets above the level `τ` are compact, and `Δu ≥ -c` above `τ`.
* `AnalysisToolkit.RiemannianManifold.HasNondegenerateCriticalPointsOn I u U`: the critical
  points of `u` in `U` are nondegenerate.
* `AnalysisToolkit.RiemannianManifold.superlevelVolume V u U t`: the distribution function
  `V {x ∈ U | t ≤ u x}`.

The Laplacian is Tau Ceti's `TauCeti.Manifold.laplaceBeltrami`.

**Provenance.** MR4929479, `Monotonicity/Defs.lean`. The measure in `superlevelVolume` is now a
parameter; the isoperimetric definitions are in `AnalysisToolkit.Manifold.Boundary` and
`AnalysisToolkit.Manifold.Superlevel.ODE`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The assumptions on `u`** in the comparison theorems for its superlevel sets, on an open set
`U` and above a level `τ ∈ [-∞, ∞]`: `u` is of class `C²` on `U`, the sets `{x ∈ U | t ≤ u x}` are
compact for `t > τ`, and `-c ≤ Δu` at the points of `U` where `u > τ`. For a function on the whole
of a compact manifold take `U = univ` and `τ = ⊥`. -/
structure IsSuperlevelAdmissible [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (U : Set M) (τ : EReal) (c : ℝ) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) 2 u U
  isCompact : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x}
  le_laplacian : ∀ x ∈ U, τ < u x → -c ≤ laplaceBeltrami I u x

/-- Every critical point of `u` in `U` is nondegenerate
(`TauCeti.Manifold.IsManifoldNondegenerateCriticalPoint`): the second half of Tau Ceti's
`TauCeti.Manifold.IsMorseOn`. Differentiability of `u` is not part of this predicate; it is used for
functions of class `C²`. -/
def HasNondegenerateCriticalPointsOn (u : M → ℝ) (U : Set M) : Prop :=
  ∀ x ∈ U, mfderiv I 𝓘(ℝ) u x = 0 → IsManifoldNondegenerateCriticalPoint I u x

/-- **The distribution function** `μ(t) = V {x ∈ U | t ≤ u x}` of `u` on `U` for the measure `V`, as
a real number: it is `0` where this measure is infinite. -/
noncomputable def superlevelVolume {X : Type*} [MeasurableSpace X] (V : Measure X) (u : X → ℝ)
    (U : Set X) (t : ℝ) : ℝ :=
  (V {x ∈ U | t ≤ u x}).toReal

end AnalysisToolkit.RiemannianManifold
