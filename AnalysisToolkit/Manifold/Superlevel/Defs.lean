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
# Isoperimetric inequalities and superlevel sets: definitions
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable {M}

/-- **The assumptions on `u`**, on an open set `U` and above a level `τ ∈ [-∞, ∞]`: `u` is of class
`C²` on `U`, the sets `{x ∈ U | u(x) ≥ t}` are compact for `t > τ`, and `Δu ≥ -c` where `u > τ`.
In Theorems 1.1, 1.2 and 1.3 of the paper `U = M` and `τ = -∞`. Remark 1.4 is the case
`U = {u > -∞}`, and Remark 2.1 the case of a finite `τ`. -/
structure IsSuperlevelAdmissible [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (U : Set M) (τ : EReal) (c : ℝ) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) 2 u U
  isCompact : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x}
  le_laplacian : ∀ x ∈ U, τ < u x → -c ≤ laplaceBeltrami I u x

/-- `u` is a Morse function on `U`: its critical points in `U` are nondegenerate. The function is
only of class `C²`, as in the paper. -/
def IsMorseC2On (u : M → ℝ) (U : Set M) : Prop :=
  ∀ x ∈ U, mfderiv I 𝓘(ℝ) u x = 0 → IsManifoldNondegenerateCriticalPoint I u x

/-- **The distribution function** `μ(t) = V {x ∈ U | t ≤ u x}`, as a real number (it is `0` where the
measure is infinite). -/
noncomputable def superlevelVolume {X : Type*} [MeasurableSpace X] (V : Measure X) (u : X → ℝ)
    (U : Set X) (t : ℝ) : ℝ :=
  (V {x ∈ U | t ≤ u x}).toReal

/-- A Riemannian structure on a vector bundle is determined by its inner products. -/
theorem riemannianBundle_ext {B : Type*} {V : B → Type*} [∀ b, TopologicalSpace (V b)]
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] (g g' : RiemannianBundle V)
    (h : ∀ b (v w : V b), g.g.inner b v w = g'.g.inner b v w) : g = g' := by
  obtain ⟨⟨i, _, _, _⟩⟩ := g
  obtain ⟨⟨i', _, _, _⟩⟩ := g'
  obtain rfl : i = i' := by
    funext b
    ext v w
    exact h b v w
  rfl

end AnalysisToolkit.RiemannianManifold
