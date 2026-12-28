/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Spectral systems

A *spectral system* on a space `M` with a measure `μ` is an orthonormal family `φ i` of continuous
real functions with frequencies `freq i ≥ 0`, finitely many of them below each bound. The model is
given by the eigenfunctions of the Laplacian of a compact Riemannian manifold,
`Δ φ_i = -freq_i² φ_i`: the frequency is the square root of the eigenvalue. The spectral analysis
that does not use differential geometry is stated for spectral systems.

## Main definitions

* `SpectralSystem M μ`: the family, with `∫ φ_i φ_j dμ = δ_ij`.
* `SpectralSystem.idx L`: the indices with `freq i ≤ L`.
* `SpectralSystem.bandlimited L`: the span of the `φ i`, `freq i ≤ L`.
* `SpectralSystem.multiplierKernel H L`: the kernel `∑_{freq i ≤ L} H(freq i / L) φ_i(z) φ_i(w)`.
  The sum stops at `L`: it is the whole kernel of `H(√(-Δ) / L)` if `H x = 0` for `1 ≤ |x|`.
* `SpectralSystem.reproducingKernel L`: the kernel `∑_{freq i ≤ L} φ_i(z) φ_i(w)`.
* `IsMultiplier H`: `H` is smooth, even, and vanishes for `1 ≤ |x|`.
* `SpectralSystem.IsLocalized m`: the four facts of spectral geometry in dimension `m` (volume of
  small balls, local Weyl law, decay and Lipschitz bound of the kernels of multipliers) and the
  positivity of `reproducingKernel L` on the diagonal. The eigenfunctions of a compact Riemannian
  manifold have these properties (`AnalysisToolkit.Manifold.Spectral.Localized`).

**Provenance.** MR2956935, `BeurlingLandau/System.lean` (same author, Apache-2.0). Changes: names of
the library, the frequencies are the field `freq`, the definitions that need only a topology do not
ask for a metric.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace AnalysisToolkit.Spectral

/-- An orthonormal family of continuous real functions on `M` with frequencies `freq i ≥ 0`,
finitely many of them below each bound. -/
structure SpectralSystem (M : Type*) [TopologicalSpace M] [MeasurableSpace M] (μ : Measure M) where
  /-- The index type of the orthonormal family. -/
  ι : Type*
  /-- The functions `φ_i`. -/
  φ : ι → M → ℝ
  /-- The frequencies, the square roots of the eigenvalues in the case of the Laplacian. -/
  freq : ι → ℝ
  /-- The functions are continuous. -/
  continuous_φ : ∀ i, Continuous (φ i)
  /-- The frequencies are nonnegative. -/
  freq_nonneg : ∀ i, 0 ≤ freq i
  /-- Only finitely many frequencies are below a given bound. -/
  finite_le : ∀ L : ℝ, {i | freq i ≤ L}.Finite
  /-- The functions are orthonormal for `μ`. -/
  integral_mul : ∀ i j, ∫ x, φ i x * φ j x ∂μ = open Classical in if i = j then 1 else 0

/-- A multiplier: a function that is smooth, even and vanishes outside `(-1, 1)`. -/
structure IsMultiplier (H : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ H
  /-- The function is even. -/
  even : ∀ x, H (-x) = H x
  /-- The function vanishes for `1 ≤ |x|`. -/
  eq_zero : ∀ x, 1 ≤ |x| → H x = 0

namespace SpectralSystem

section Topological

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] {μ : Measure M}
  (S : SpectralSystem M μ)

/-- The indices have decidable equality, by choice. -/
noncomputable instance instDecidableEqι : DecidableEq S.ι := Classical.decEq _

/-- The finite set of the indices with `freq i ≤ L`. -/
noncomputable def idx (L : ℝ) : Finset S.ι := (S.finite_le L).toFinset

/-- The space of the functions of frequency at most `L`: the span of the `φ_i`, `freq i ≤ L`. -/
def bandlimited (L : ℝ) : Submodule ℝ (M → ℝ) := Submodule.span ℝ (S.φ '' {i | S.freq i ≤ L})

/-- The kernel `∑_{freq i ≤ L} H(freq i / L) φ_i(z) φ_i(w)`. -/
noncomputable def multiplierKernel (H : ℝ → ℝ) (L : ℝ) (z w : M) : ℝ :=
  ∑ i ∈ S.idx L, H (S.freq i / L) * S.φ i z * S.φ i w

/-- The reproducing kernel `∑_{freq i ≤ L} φ_i(z) φ_i(w)` of `bandlimited L`. -/
noncomputable def reproducingKernel (L : ℝ) (z w : M) : ℝ := ∑ i ∈ S.idx L, S.φ i z * S.φ i w

end Topological

/-- The facts of spectral geometry in dimension `m`: the volume of small balls, the local Weyl law,
positivity on the diagonal, and the decay and the Lipschitz bound of the kernels of multipliers. -/
structure IsLocalized {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] {μ : Measure M}
    (S : SpectralSystem M μ) (m : ℕ) : Prop where
  /-- Balls of radius `r` have measure `c₀ r^m (1 + o(1))`, uniformly in the centre. -/
  volume_ball : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∀ z : M,
    |μ.real (Metric.ball z r) - c₀ * r ^ m| ≤ η * r ^ m
  /-- The local Weyl law `reproducingKernel L z z = κ L^m + o(L^m)`, uniformly in `z`. -/
  weyl : ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
    |S.reproducingKernel L z z - κ * L ^ m| ≤ η * L ^ m
  /-- The reproducing kernels are bounded below on the diagonal, as they are if the constants have
  frequency `0`. -/
  diag_pos : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 ≤ L → ∀ z : M, c ≤ S.reproducingKernel L z z
  /-- The kernel of a multiplier decays faster than any power. -/
  kernel_decay : ∀ H : ℝ → ℝ, IsMultiplier H → ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ z w : M,
    |S.multiplierKernel H L z w| ≤ C * L ^ m / (1 + L * dist z w) ^ N
  /-- The Lipschitz version of the decay, at distances at most `1 / L`. -/
  kernel_lipschitz : ∀ H : ℝ → ℝ, IsMultiplier H → ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ z z' w : M,
    dist z z' ≤ 1 / L →
    |S.multiplierKernel H L z w - S.multiplierKernel H L z' w| ≤
      C * L ^ m * (L * dist z z') / (1 + L * dist z w) ^ N

end SpectralSystem

end AnalysisToolkit.Spectral
