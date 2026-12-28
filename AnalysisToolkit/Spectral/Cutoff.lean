/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Spectral.Basic

/-!
# Cut-off multipliers and the transforms of multipliers

A cut-off function `β` of parameter `ε` is an even smooth function with `0 ≤ β ≤ 1`, equal to `1`
on `[-(1 - ε), 1 - ε]`, vanishing outside `(-1, 1)` and decreasing on `[0, ∞)`. For a spectral
system `S`, `S.transform H L f` is the function `∫ S.multiplierKernel H L z w f w`, the image of `f`
by `H(√(-Δ) / L)` in the case of the Laplacian.

## Main results

* `exists_isCutoff`: cut-off functions exist for `0 < ε < 1`.
* `SpectralSystem.transform_eq_sum`: the transform multiplies the `i`-th coefficient by
  `H(freq i / L)`.
* `SpectralSystem.transform_two_mul`: the transform of a cut-off of parameter `1/2` at level `2 L`
  is the identity on `bandlimited L`.
* `SpectralSystem.reproducingKernel_le_multiplierKernel` and
  `SpectralSystem.multiplierKernel_le_reproducingKernel`: the diagonal of the kernel of a cut-off
  is between those of the reproducing kernels at levels `L (1 - ε)` and `L`.

## Implementation notes

The cut-off is `β(x) = smoothTransition ((1 - x²) / (1 - (1 - ε)²))`.

**Provenance.** MR2956935, `BeurlingLandau/Basics.lean` (same author, Apache-2.0). Changes: names of
the library, weaker assumptions on the space.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace AnalysisToolkit.Spectral

/-- A cut-off function of parameter `ε`: a multiplier with values in `[0, 1]`, equal to `1` for
`|x| ≤ 1 - ε` and decreasing on `[0, ∞)`. -/
structure IsCutoff (ε : ℝ) (β : ℝ → ℝ) : Prop extends IsMultiplier β where
  /-- The function is nonnegative. -/
  nonneg : ∀ x, 0 ≤ β x
  /-- The function is at most `1`. -/
  le_one : ∀ x, β x ≤ 1
  /-- The function is `1` on `[-(1 - ε), 1 - ε]`. -/
  eq_one : ∀ x, |x| ≤ 1 - ε → β x = 1
  /-- The function decreases on `[0, ∞)`. -/
  antitone : AntitoneOn β (Set.Ici 0)

/-- Cut-off functions exist for `0 < ε < 1`. -/
theorem exists_isCutoff {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ β, IsCutoff ε β := by
  have hd : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
  refine ⟨fun x ↦ Real.smoothTransition ((1 - x ^ 2) / (1 - (1 - ε) ^ 2)),
    { contDiff := Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
      even := fun x ↦ by simp only [neg_sq]
      eq_zero := fun x hx ↦ ?_
      nonneg := fun x ↦ Real.smoothTransition.nonneg _
      le_one := fun x ↦ Real.smoothTransition.le_one _
      eq_one := fun x hx ↦ ?_
      antitone := ?_ }⟩
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have : 1 ≤ x ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hx
    linarith
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
    have : x ^ 2 ≤ (1 - ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    linarith
  · intro x hx y _ hxy
    have hx0 : 0 ≤ x := hx
    exact Real.smoothTransition.monotone (by gcongr)

/-- The parameter of a cut-off function is positive. -/
theorem IsCutoff.pos {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) : 0 < ε := by
  by_contra h0
  have h1 := h.eq_one 1 (by rw [abs_one]; linarith)
  rw [h.eq_zero 1 (by rw [abs_one])] at h1
  exact zero_ne_one h1

/-- The square of a cut-off function is a cut-off function. -/
theorem IsCutoff.sq {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) : IsCutoff ε (fun x ↦ β x ^ 2) := by
  exact
    { contDiff := h.contDiff.pow 2
      even := fun x ↦ by simp only [h.even]
      eq_zero := fun x hx ↦ by simp [h.eq_zero x hx]
      nonneg := fun x ↦ sq_nonneg _
      le_one := fun x ↦ pow_le_one₀ (h.nonneg x) (h.le_one x)
      eq_one := fun x hx ↦ by simp [h.eq_one x hx]
      antitone := fun _ hx y hy hxy ↦ pow_le_pow_left₀ (h.nonneg y) (h.antitone hx hy hxy) 2 }

/-- Products of multipliers are multipliers. -/
theorem IsMultiplier.mul {H G : ℝ → ℝ} (h : IsMultiplier H) (h' : IsMultiplier G) :
    IsMultiplier (fun x ↦ H x * G x) := by
  exact
    { contDiff := h.contDiff.mul h'.contDiff
      even := fun x ↦ by simp only [h.even, h'.even]
      eq_zero := fun x hx ↦ by simp [h.eq_zero x hx] }

/-- A cut-off function is bounded by `1` in absolute value. -/
theorem IsCutoff.abs_le_one {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) (x : ℝ) : |β x| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg x)]
  exact h.le_one x

namespace SpectralSystem

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ] (S : SpectralSystem M μ)

/-- The transform with kernel `S.multiplierKernel H L`. -/
noncomputable def transform (H : ℝ → ℝ) (L : ℝ) (f : M → ℝ) (z : M) : ℝ :=
  ∫ w, S.multiplierKernel H L z w * f w ∂μ

omit [IsFiniteMeasure μ] in
/-- The transform multiplies the `i`-th coefficient by `H(freq i / L)`. -/
theorem transform_eq_sum (H : ℝ → ℝ) (L : ℝ) {f : M → ℝ} (hf : Integrable f μ) (z : M) :
    S.transform H L f z = ∑ i ∈ S.idx L, H (S.freq i / L) * S.coef f i * S.φ i z := by
  refine (S.integral_sum_mul_eq_sum_coef (S.idx L) (fun i ↦ H (S.freq i / L) * S.φ i z) hf).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coef]; ring

omit [IsFiniteMeasure μ] in
/-- The transforms take values in `bandlimited L`. -/
theorem transform_mem_bandlimited (H : ℝ → ℝ) (L : ℝ) {f : M → ℝ} (hf : Integrable f μ) :
    S.transform H L f ∈ S.bandlimited L := by
  have e : S.transform H L f =
      fun z ↦ ∑ i ∈ S.idx L, H (S.freq i / L) * S.coef f i * S.φ i z :=
    funext fun z ↦ S.transform_eq_sum H L hf z
  rw [e]
  exact S.sum_mem_bandlimited fun i ↦ H (S.freq i / L) * S.coef f i

/-- The transform of a cut-off function of parameter `1/2` at level `2 L` is the identity on
`bandlimited L`. -/
theorem transform_two_mul {β : ℝ → ℝ} (hβ : IsCutoff (1 / 2) β) {L : ℝ} (hL : 0 < L) {f : M → ℝ}
    (hf : f ∈ S.bandlimited L) (z : M) : f z = ∫ w, S.multiplierKernel β (2 * L) z w * f w ∂μ := by
  have hi : Integrable f μ := (S.continuous_of_mem_bandlimited hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsub : S.idx L ⊆ S.idx (2 * L) := fun i h ↦
    S.mem_idx.2 (le_trans (S.mem_idx.1 h) (by linarith))
  change f z = S.transform β (2 * L) f z
  rw [S.transform_eq_sum β (2 * L) hi z, S.eq_sum_coef hf z, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i h ↦ ?_
    have h1 : β (S.freq i / (2 * L)) = 1 := by
      refine hβ.eq_one _ ?_
      rw [abs_of_nonneg (div_nonneg (S.freq_nonneg i) (by linarith)),
        div_le_iff₀ (by linarith)]
      linarith [S.mem_idx.1 h]
    rw [h1, one_mul]
  · intro i _ h
    rw [S.coef_eq_zero_of_mem_bandlimited hf (fun h' ↦ h (S.mem_idx.2 h')), mul_zero, zero_mul]

/-- A transform with `|H| ≤ 1` does not increase the norm on `bandlimited L`. -/
theorem integral_transform_sq_le {H : ℝ → ℝ} (h : ∀ x, |H x| ≤ 1) (L : ℝ) {f : M → ℝ}
    (hf : f ∈ S.bandlimited L) : ∫ x, S.transform H L f x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  have hi : Integrable f μ := (S.continuous_of_mem_bandlimited hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have e : S.transform H L f =
      fun z ↦ ∑ i ∈ S.idx L, H (S.freq i / L) * S.coef f i * S.φ i z :=
    funext fun z ↦ S.transform_eq_sum H L hi z
  rw [e, S.integral_sq_sum L fun i ↦ H (S.freq i / L) * S.coef f i, S.integral_sq_eq_sum hf]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  exact (sq_le_one_iff_abs_le_one _).2 (h _)

omit [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] in
/-- `reproducingKernel (L (1 - ε)) z z` is at most the diagonal of the kernel of a cut-off of
parameter `ε` at level `L`. -/
theorem reproducingKernel_le_multiplierKernel {ε L : ℝ} (hL : 0 < L) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) (z : M) :
    S.reproducingKernel (L * (1 - ε)) z z ≤ S.multiplierKernel β L z z := by
  have hε := hβ.pos
  have hsub : S.idx (L * (1 - ε)) ⊆ S.idx L := fun i h ↦
    S.mem_idx.2 (le_trans (S.mem_idx.1 h) (by nlinarith))
  have e : S.reproducingKernel (L * (1 - ε)) z z =
      ∑ i ∈ S.idx (L * (1 - ε)), β (S.freq i / L) * S.φ i z * S.φ i z := by
    refine Finset.sum_congr rfl fun i h ↦ ?_
    have h1 : β (S.freq i / L) = 1 := by
      refine hβ.eq_one _ ?_
      rw [abs_of_nonneg (div_nonneg (S.freq_nonneg i) hL.le), div_le_iff₀ hL, mul_comm]
      exact S.mem_idx.1 h
    rw [h1, one_mul]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (hβ.nonneg _) (mul_self_nonneg _)

omit [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] in
/-- The diagonal of the kernel of a cut-off is at most `reproducingKernel L z z`. -/
theorem multiplierKernel_le_reproducingKernel {ε L : ℝ} {β : ℝ → ℝ} (hβ : IsCutoff ε β) (z : M) :
    S.multiplierKernel β L z z ≤ S.reproducingKernel L z z := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_self_nonneg _) (hβ.le_one _)

end SpectralSystem

end AnalysisToolkit.Spectral
