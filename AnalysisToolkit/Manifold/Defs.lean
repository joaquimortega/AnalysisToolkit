/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Volume, gradient and Laplacian on Riemannian manifolds

Definitions on a manifold `M` of dimension `d` without boundary, modelled on
`EuclideanSpace ℝ (Fin d)`, whose tangent spaces carry a Riemannian metric. They use Mathlib only,
so that a self-contained statement file can copy this file. `AnalysisToolkit.Manifold.Basic` proves
that they agree with the notions of Tau Ceti.

## Main definitions

* `metricMatrix`: the matrix `g_ij` of the metric in the coordinates of a chart.
* `IsRiemannianVolume`: in every preferred chart `chartAt α`, the measure is `√det(g_ij) dy` (not
  normalized).
* `gradient`, `laplacian`: `grad φ` and `Δ φ = div (grad φ)` (the sign for which `-Δ` is
  nonnegative on compact manifolds).
* `IsLaplaceEigenfunction`: smooth `φ` with `-Δ φ = lam φ`.
* `IsLaplaceEigenbasis`: orthonormal basis of `L²(V)` of real eigenfunctions, ordered by eigenvalue.

The scoped instance `isContMDiffRiemannianBundle_one` says that a smooth metric is `C¹`. Mathlib
derives this too, but its instance search tries other regularities first and can exceed the default
limit.

**Provenance.** `VasersteinUncertainty/ManifoldDefs.lean` of MR4224354, copied also in
`LinearStatistics/ManifoldDefs.lean` of MR4805837 (same author, Apache-2.0). Changes: the instance
is scoped, the field `neg_laplaceBeltrami` is now `neg_laplacian`, docstrings extended.
-/

@[expose] public noncomputable section

open MeasureTheory Bundle
open scoped ENNReal Manifold ContDiff

namespace AnalysisToolkit.RiemannianManifold

section Volume

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The matrix `g_ij = ⟪∂_i, ∂_j⟫` of the metric in the coordinates of the preferred chart at `α`,
at the point of coordinates `y`: the Gram matrix of the images of the standard basis vectors under
the derivative of the inverse chart at `y`. It is meaningful for `y` in the target of the chart. -/
def metricMatrix (α : M) (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gram ℝ fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) α).symm y
    (EuclideanSpace.single i (1 : ℝ))

/-- `V` is the volume of the metric, as a measure (not normalized): every measurable set `s` inside
the domain of the preferred chart at `α` has measure `∫ √det(g_ij) dy` over its image in the
coordinates, where `dy` is the Lebesgue measure of `EuclideanSpace ℝ (Fin d)`. If `M` is Lindelöf
(for instance second countable) and has its Borel σ-algebra, this determines `V`, see
`IsRiemannianVolume.eq_riemannianVolume`; without these assumptions it may not. -/
def IsRiemannianVolume [MeasurableSpace M] (V : Measure M) : Prop :=
  ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) α).source →
    V s = ∫⁻ y in extChartAt (𝓡 d) α '' s, ENNReal.ofReal √(metricMatrix d α y).det

end Volume

section Laplace

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A smooth Riemannian metric is of class `C¹`. The instance is scoped: it is active inside the
namespace `AnalysisToolkit.RiemannianManifold`, or after
`open scoped AnalysisToolkit.RiemannianManifold`. -/
scoped instance isContMDiffRiemannianBundle_one :
    IsContMDiffRiemannianBundle (𝓡 d) 1 (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The gradient of the real function `φ` at `x`: the tangent vector whose scalar product with each
tangent vector `v` is the derivative of `φ` at `x` in the direction `v`. It is `0` if `φ` is not
differentiable at `x`. -/
def gradient (φ : M → ℝ) (x : M) : TangentSpace (𝓡 d) x :=
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 d) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 d) x)
  (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 d) x)).symm (mvfderiv (𝓡 d) φ x)

/-- The Laplace–Beltrami operator `Δ φ = div (grad φ)` of a real function `φ`, where the divergence
of a vector field is the trace of its Levi-Civita covariant derivative. With this sign, `Δ` is the
sum of the second derivatives on `ℝ^d`, and the eigenvalues of `-Δ` on a compact manifold are
nonnegative (`IsLaplaceEigenfunction.nonneg`). It is meaningful where the vector field `grad φ` is
differentiable, for instance if `φ` is `C²` near `x`; it is `0` where that field is not
differentiable. -/
def laplacian (φ : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace (𝓡 d) x)
    (CovariantDerivative.leviCivitaConnection (𝓡 d) M (gradient d φ) x).toLinearMap

/-- `φ` is a smooth real function on `M` with `-Δ φ = lam φ` at every point. The zero function is
not excluded. -/
structure IsLaplaceEigenfunction (φ : M → ℝ) (lam : ℝ) : Prop where
  /-- `φ` is smooth. -/
  contMDiff : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ
  /-- The equation `-Δφ = lam φ`. -/
  neg_laplacian : ∀ x, -laplacian d φ x = lam * φ x

/-- The real functions `φ₀, φ₁, …` are an orthonormal basis of `L²(V)` consisting of eigenfunctions,
`-Δφ_i = lam_i φ_i`, with `0 = lam₀ < lam₁ ≤ lam₂ ≤ ⋯`. It is meant for a compact connected manifold
of dimension `d ≥ 1` with its volume `V`, where it exists (`exists_isLaplaceEigenbasis`), or with a
multiple of `V`, as the normalized volume. It cannot hold if `d = 0` or `M` is empty, and on a
compact Hausdorff manifold with its volume the inequality `0 < lam₁` forces `M` to be connected
(`IsLaplaceEigenbasis.preconnectedSpace`). On a manifold that is not compact, `lam` may depend on
the basis (boundary conditions). -/
structure IsLaplaceEigenbasis [MeasurableSpace M] (V : Measure M) (φ : ℕ → M → ℝ) (lam : ℕ → ℝ) :
    Prop where
  /-- Every `φ_i` is an eigenfunction. -/
  eigenfunction : ∀ i, IsLaplaceEigenfunction d (φ i) (lam i)
  /-- The functions are orthonormal. -/
  orthonormal : ∀ i j, ∫ x, φ i x * φ j x ∂V = if i = j then 1 else 0
  /-- The system is complete in `L²(V)`. -/
  complete : ∀ g : M → ℝ, MemLp g 2 V → (∀ i, ∫ x, g x * φ i x ∂V = 0) → g =ᵐ[V] 0
  /-- `lam₀ = 0`. -/
  lam_zero : lam 0 = 0
  /-- `lam₁ > 0`. -/
  lam_one_pos : 0 < lam 1
  /-- The eigenvalues are in increasing order. -/
  monotone : Monotone lam

end Laplace

end AnalysisToolkit.RiemannianManifold
