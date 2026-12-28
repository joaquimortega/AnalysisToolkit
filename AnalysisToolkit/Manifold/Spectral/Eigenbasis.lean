/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Eigenbasis
public import AnalysisToolkit.Manifold.Spectral.Laplace

/-!
# The spectral system of an orthonormal basis of eigenfunctions

This file connects the two descriptions of the spectrum of the Laplacian of a compact Riemannian
manifold: `RiemannianManifold.IsLaplaceEigenbasis d V φ lam`, a basis of `L²(V)` indexed by `ℕ`
with `-Δφ_i = lam_i φ_i`, stated with Mathlib only, and `Spectral.SpectralSystem`, whose
frequencies are the square roots `√lam_i` of the eigenvalues.

## Main definitions and results

* `RiemannianManifold.IsLaplaceEigenbasis.spectralSystem`: the spectral system of an eigenbasis
  for the volume `V` of the metric (`IsRiemannianVolume d V`).
* `RiemannianManifold.IsLaplaceEigenbasis.isComplete_spectralSystem`,
  `RiemannianManifold.IsLaplaceEigenbasis.isLaplace_spectralSystem`: it is complete and consists of
  eigenfunctions of the Laplacian, so all the results on `SpectralSystem.IsLaplace` apply to it.

The measure of the spectral system is Tau Ceti's `riemannianVolume`, which is equal to `V`. That the
kernels do not depend on the basis is `SpectralSystem.IsLaplace.multiplierKernel_eq`.

**Provenance.** MR4224354, `VasersteinUncertainty/KernelEstimate.lean`, and MR4805837,
`LinearStatistics/ManifoldElementary.lean` (same author, Apache-2.0), where the three declarations
are private. Changes: they are public, the volume is any `V` with `IsRiemannianVolume d V`, and the
proofs use the finiteness of the spectrum and Parseval's identity of the library.
-/

@[expose] public noncomputable section

open MeasureTheory Bundle TauCeti
open scoped ContDiff Manifold AnalysisToolkit.RiemannianManifold

namespace AnalysisToolkit.RiemannianManifold.IsLaplaceEigenbasis

open Spectral

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}

/-- The spectral system of an orthonormal basis of eigenfunctions for the volume of the metric:
the index type is `ℕ`, the functions are the `φ_i` and the frequencies are `√lam_i`. -/
def spectralSystem (h : IsLaplaceEigenbasis d V φ lam) (hV : IsRiemannianVolume d V) :
    SpectralSystem M (riemannianVolume (𝓡 d) M) where
  ι := ℕ
  φ := φ
  freq i := √(lam i)
  continuous_φ i := (h.eigenfunction i).contMDiff.continuous
  freq_nonneg _ := Real.sqrt_nonneg _
  finite_le L := (h.finite_setOf_le (L ^ 2)).subset fun _ hi ↦ (Real.sqrt_le_iff.1 hi).2
  integral_mul i j := by
    rw [← hV.eq_riemannianVolume, h.orthonormal i j]
    congr

/-- Parseval's identity for the spectral system of an eigenbasis. -/
theorem isComplete_spectralSystem (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) : (h.spectralSystem hV).IsComplete := by
  intro f hf
  have key : HasSum (fun i ↦ (∫ x, f x * φ i x ∂riemannianVolume (𝓡 d) M) ^ 2)
      (∫ x, f x ^ 2 ∂riemannianVolume (𝓡 d) M) := by
    rw [← hV.eq_riemannianVolume] at hf ⊢
    exact h.hasSum_sq_integral_mul hf
  exact key

/-- The spectral system of an eigenbasis consists of eigenfunctions of the Laplacian and is
complete. -/
theorem isLaplace_spectralSystem (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) : (h.spectralSystem hV).IsLaplace (𝓡 d) where
  contMDiff i := (h.eigenfunction i).contMDiff
  laplaceBeltrami_eq i x := by
    -- the frequencies of `spectralSystem` are `√(lam i)` and its functions `φ i`
    change _ = -√(lam i) ^ 2 * φ i x
    rw [Real.sq_sqrt (h.lam_nonneg i)]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  complete := h.isComplete_spectralSystem hV

end AnalysisToolkit.RiemannianManifold.IsLaplaceEigenbasis
