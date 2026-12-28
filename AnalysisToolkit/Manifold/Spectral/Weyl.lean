/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.HeatDiagonal
public import AnalysisToolkit.Special.TauberianKaramata

/-!
# The local Weyl law

On a compact Riemannian manifold without boundary of dimension `m ≥ 1`,
`∑_{λ_i ≤ L} φ_i(z)² = κ L^m + o(L^m)`, `κ = (4π)^{-m/2} / Γ(m/2 + 1)`, uniformly in `z`. It follows
from the heat kernel on the diagonal by Karamata's Tauberian theorem.

## Main results

* `SpectralSystem.IsLaplace.weyl`.

**Provenance.** Last part of `BeurlingLandau/Manifold/Weyl.lean` of MR2956935 (same author,
Apache-2.0).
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
  [MeasurableSpace M] [BorelSpace M]

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- **The local Weyl law**: `∑_{λ_i ≤ L} φ_i(z)² = κ L^m + o(L^m)` as `L → ∞`, uniformly in `z`,
where `m ≥ 1` is the dimension and `κ = (4π)^{-m/2} / Γ(m/2 + 1)`. -/
theorem SpectralSystem.IsLaplace.weyl (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {η : ℝ}
    (hη : 0 < η) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
      |S.reproducingKernel L z z - (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) / Real.Gamma
        ((finrank ℝ E : ℝ) / 2 + 1) *
        L ^ finrank ℝ E| ≤ η * L ^ finrank ℝ E := by
  have hfin : ∀ X : ℝ, {i | S.freq i ^ 2 ≤ X}.Finite := fun X ↦
    (S.finite_le (√X)).subset fun i hi ↦ Real.le_sqrt_of_sq_le hi
  have hγ : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨X₀, -, H⟩ := karamata_tauberian_uniform (Y := M) (a := fun y i ↦ S.φ i y ^ 2)
    (x := fun i ↦ S.freq i ^ 2) (fun y i ↦ sq_nonneg _) (fun i ↦ sq_nonneg _) hfin
    (κ := (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2)) hγ
    (fun y t ht ↦ h.summable_heat y ht) (fun η hη ↦ h.heat_diagonal hη) η hη
  refine ⟨max 1 X₀, lt_max_of_lt_left one_pos, fun L hL z ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hX : X₀ ≤ L ^ 2 := ((le_max_right _ _).trans hL).trans (le_self_pow₀ hL1 two_ne_zero)
  have hpow : (L ^ 2) ^ ((finrank ℝ E : ℝ) / 2) = L ^ finrank ℝ E := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL0, ← Real.rpow_natCast L (finrank ℝ E)]
    congr 1
    push_cast
    ring
  have hidx : (hfin (L ^ 2)).toFinset = S.idx L := by
    ext i
    rw [Set.Finite.mem_toFinset, S.mem_idx]
    exact pow_le_pow_iff_left₀ (S.freq_nonneg i) hL0 two_ne_zero
  have h1 := H (L ^ 2) hX z
  rw [hidx, hpow] at h1
  simpa only [SpectralSystem.reproducingKernel, ← pow_two] using h1

end AnalysisToolkit.Spectral
