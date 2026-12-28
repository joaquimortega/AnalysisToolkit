/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Spectral.System

/-!
# Band-limited functions of a spectral system and their kernels

For a spectral system `S`, the space `S.bandlimited L` is finite dimensional with orthonormal basis
`φ i`, `freq i ≤ L`, and `S.reproducingKernel L` is its reproducing kernel. Neither the space nor
the measure need be finite: the functions `φ i` are in `L²(μ)` since `∫ φ_i² = 1`.

## Main results

* `SpectralSystem.memLp_φ`, `SpectralSystem.memLp_of_mem_bandlimited`: these functions are in `L²`.
* `SpectralSystem.finrank_bandlimited`: the dimension is the number of frequencies at most `L`.
* `SpectralSystem.eq_sum_coef`, `SpectralSystem.integral_sq_eq_sum`: the expansion and Parseval's
  identity in `bandlimited L`, with the coefficients `SpectralSystem.coef f i = ∫ f φ_i`.
* `SpectralSystem.reproducing`: `f z = ∫ reproducingKernel L z w f w`.
* `SpectralSystem.integral_reproducingKernel_diag`, `SpectralSystem.integral_reproducingKernel_sq`,
  `SpectralSystem.integral_multiplierKernel_sq`: integrals of the kernels.

**Provenance.** MR2956935, `BeurlingLandau/Basics.lean` (same author, Apache-2.0). Changes: names of
the library, no assumption on the measure, and none on the space besides that its open sets are
measurable; the cut-off functions are in `AnalysisToolkit.Spectral.Cutoff`.
-/

@[expose] public section

open MeasureTheory Module
open scoped Topology

namespace AnalysisToolkit.Spectral

namespace SpectralSystem

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] {μ : Measure M}
  (S : SpectralSystem M μ)

/-- Membership in the set of the indices with `freq i ≤ L`. -/
@[simp] theorem mem_idx {L : ℝ} {i : S.ι} : i ∈ S.idx L ↔ S.freq i ≤ L := by
  exact (S.finite_le L).mem_toFinset

/-- The spaces `bandlimited L` increase with `L`. -/
theorem bandlimited_mono {L L' : ℝ} (h : L ≤ L') : S.bandlimited L ≤ S.bandlimited L' := by
  exact Submodule.span_mono (Set.image_mono fun i (hi : S.freq i ≤ L) ↦ le_trans hi h)

/-- `φ i` belongs to `bandlimited L` if `freq i ≤ L`. -/
theorem φ_mem_bandlimited {L : ℝ} {i : S.ι} (h : S.freq i ≤ L) : S.φ i ∈ S.bandlimited L := by
  exact Submodule.subset_span ⟨i, h, rfl⟩

/-- The functions of `bandlimited L` are continuous. -/
theorem continuous_of_mem_bandlimited {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, _, rfl⟩ := hx
    exact S.continuous_φ i
  | zero => exact continuous_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

/-- The space `bandlimited L` is finite dimensional. -/
instance finiteDimensional_bandlimited (L : ℝ) : FiniteDimensional ℝ (S.bandlimited L) := by
  exact FiniteDimensional.span_of_finite ℝ ((S.finite_le L).image S.φ)

/-- The integral of a combination of the `φ j` against `f` is the combination of the integrals
`∫ f φ_j`. The products `f φ_j` are integrable if `f` is in `L²(μ)` (`integrable_mul_φ`), or if it
is integrable and the space is compact (`integrable_mul_φ_of_integrable`). -/
theorem integral_sum_mul_eq_sum_coef (s : Finset S.ι) (a : S.ι → ℝ) {f : M → ℝ}
    (hf : ∀ j ∈ s, Integrable (fun x ↦ f x * S.φ j x) μ) :
    ∫ x, (∑ j ∈ s, a j * S.φ j x) * f x ∂μ = ∑ j ∈ s, a j * ∫ x, f x * S.φ j x ∂μ := by
  have e : ∀ x, (∑ j ∈ s, a j * S.φ j x) * f x = ∑ j ∈ s, a j * (f x * S.φ j x) := fun x ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun j hj ↦ (hf j hj).const_mul _]
  simp only [integral_const_mul]

/-- The functions of `bandlimited L` are combinations of the `φ j`, `freq j ≤ L`. -/
private theorem exists_eq_sum {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) :
    ∃ c : S.ι → ℝ, ∀ z, f z = ∑ j ∈ S.idx L, c j * S.φ j z := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨fun j ↦ if j = i then 1 else 0, fun z ↦ ?_⟩
    simp [show S.freq i ≤ L from hi]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, fun z ↦ by simp [hc z, hd z, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨a • c, fun z ↦ by simp [hc z, Finset.mul_sum, mul_assoc]⟩

/-- Combinations of the `φ j`, `freq j ≤ L`, belong to `bandlimited L`. -/
theorem sum_mem_bandlimited {L : ℝ} (c : S.ι → ℝ) :
    (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) ∈ S.bandlimited L := by
  have e : (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) = ∑ j ∈ S.idx L, c j • S.φ j := by
    ext z
    simp
  rw [e]
  exact Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (S.φ_mem_bandlimited (S.mem_idx.1 hj))

/-- The Fourier coefficient `⟨f, φ_i⟩`. -/
noncomputable def coef (f : M → ℝ) (i : S.ι) : ℝ := ∫ x, f x * S.φ i x ∂μ

/-- The kernels of multipliers are continuous. -/
theorem continuous_multiplierKernel (H : ℝ → ℝ) (L : ℝ) :
    Continuous (fun p : M × M ↦ S.multiplierKernel H L p.1 p.2) := by
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul ((S.continuous_φ i).comp continuous_fst)).mul
      ((S.continuous_φ i).comp continuous_snd)

/-- The kernels of multipliers are symmetric. -/
theorem multiplierKernel_comm (H : ℝ → ℝ) (L : ℝ) (z w : M) :
    S.multiplierKernel H L z w = S.multiplierKernel H L w z := by
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The kernels of multipliers belong to `bandlimited L` as functions of the second variable. -/
theorem multiplierKernel_mem_bandlimited (H : ℝ → ℝ) (L : ℝ) (z : M) :
    S.multiplierKernel H L z ∈ S.bandlimited L := by
  exact S.sum_mem_bandlimited fun i ↦ H (S.freq i / L) * S.φ i z

/-- The functions `reproducingKernel L z` belong to `bandlimited L`. -/
theorem reproducingKernel_mem_bandlimited (L : ℝ) (z : M) :
    S.reproducingKernel L z ∈ S.bandlimited L :=
  S.sum_mem_bandlimited fun i ↦ S.φ i z

/-- `reproducingKernel L z` is continuous. -/
theorem continuous_reproducingKernel (L : ℝ) (z : M) : Continuous (S.reproducingKernel L z) :=
  S.continuous_of_mem_bandlimited (S.reproducingKernel_mem_bandlimited L z)

/-- The kernels of multipliers are continuous in the second variable. -/
theorem continuous_multiplierKernel_right (H : ℝ → ℝ) (L : ℝ) (z : M) :
    Continuous (S.multiplierKernel H L z) :=
  S.continuous_of_mem_bandlimited (S.multiplierKernel_mem_bandlimited H L z)

/-- The diagonal `reproducingKernel L z z` increases with `L`. -/
theorem reproducingKernel_mono {L L' : ℝ} (h : L ≤ L') (z : M) :
    S.reproducingKernel L z z ≤ S.reproducingKernel L' z z := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ mul_self_nonneg _
  exact S.mem_idx.2 (le_trans (S.mem_idx.1 hi) h)

/-! ### Integrals -/

variable [OpensMeasurableSpace M]

omit S in
/-- The functions `φ i` are in `L²(μ)`, since `∫ φ_i² = 1`. -/
theorem memLp_φ {S : SpectralSystem M μ} (i : S.ι) : MemLp (S.φ i) 2 μ := by
  refine (memLp_two_iff_integrable_sq (S.continuous_φ i).measurable.aestronglyMeasurable).2 ?_
  by_contra h
  have h1 := S.integral_mul i i
  simp only [← sq, integral_undef h, ite_true] at h1
  exact zero_ne_one h1

omit S in
/-- The product of an `L²` function with `φ i` is integrable. -/
theorem integrable_mul_φ {S : SpectralSystem M μ} {f : M → ℝ} (hf : MemLp f 2 μ) (i : S.ι) :
    Integrable (fun x ↦ f x * S.φ i x) μ :=
  hf.integrable_mul (memLp_φ i)

omit S in
/-- On a compact space the product of an integrable function with `φ i` is integrable. -/
theorem integrable_mul_φ_of_integrable [CompactSpace M] {S : SpectralSystem M μ} {f : M → ℝ}
    (hf : Integrable f μ) (i : S.ι) : Integrable (fun x ↦ f x * S.φ i x) μ := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace (S.φ i)).exists_bound_of_continuous
    (S.continuous_φ i)
  exact hf.mul_bdd (S.continuous_φ i).measurable.aestronglyMeasurable (ae_of_all _ hC)

/-- The functions of `bandlimited L` are in `L²(μ)`. -/
theorem memLp_of_mem_bandlimited {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) :
    MemLp f 2 μ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, _, rfl⟩ := hx
    exact memLp_φ i
  | zero => exact MemLp.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

/-- Orthonormality for a combination of the `φ_j`. -/
private theorem integral_sum_φ_mul (s : Finset S.ι) (c : S.ι → ℝ) (i : S.ι) :
    ∫ x, (∑ j ∈ s, c j * S.φ j x) * S.φ i x ∂μ = if i ∈ s then c i else 0 := by
  rw [S.integral_sum_mul_eq_sum_coef s c fun j _ ↦ integrable_mul_φ (memLp_φ i) j]
  simp only [S.integral_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- The dimension of `bandlimited L` is the number of the frequencies at most `L`. -/
theorem finrank_bandlimited (L : ℝ) : finrank ℝ (S.bandlimited L) = (S.idx L).card := by
  have hs : (S.idx L : Set S.ι) = {i | S.freq i ≤ L} := by
    ext
    simp
  have hli : LinearIndepOn ℝ S.φ (S.idx L : Set S.ι) := by
    rw [linearIndepOn_finset_iff]
    intro c hc i hi
    have e : ∀ x, ∑ j ∈ S.idx L, c j * S.φ j x = 0 := fun x ↦ by
      simpa using congrFun hc x
    have := S.integral_sum_φ_mul (S.idx L) c i
    simpa [e, hi, eq_comm] using this
  rw [bandlimited, ← hs, Set.image_eq_range, finrank_span_eq_card hli.linearIndependent]
  simp

/-- A function of `bandlimited L` is the sum of its Fourier series up to `L`. -/
theorem eq_sum_coef {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) (z : M) :
    f z = ∑ i ∈ S.idx L, S.coef f i * S.φ i z := by
  obtain ⟨c, hc⟩ := S.exists_eq_sum hf
  have e : f = fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z := funext hc
  rw [hc z]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coef, e, S.integral_sum_φ_mul, ite_eq_left hi]

/-- The Fourier coefficients of a combination of the `φ_j`. -/
theorem coef_sum {L : ℝ} (c : S.ι → ℝ) (i : S.ι) :
    S.coef (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) i = if S.freq i ≤ L then c i else 0 := by
  simp only [coef, S.integral_sum_φ_mul, mem_idx]

/-- Parseval's identity in `bandlimited L`. -/
theorem integral_sq_eq_sum {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) :
    ∫ x, f x ^ 2 ∂μ = ∑ i ∈ S.idx L, S.coef f i ^ 2 := by
  have e : ∀ x, f x ^ 2 = ∑ i ∈ S.idx L, S.coef f i * (f x * S.φ i x) := fun x ↦ by
    rw [sq]
    refine (congrArg (f x * ·) (S.eq_sum_coef hf x)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hi : ∀ i, Integrable (fun x ↦ f x * S.φ i x) μ :=
    integrable_mul_φ (S.memLp_of_mem_bandlimited hf)
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ (hi i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, sq]
  rfl

/-- The coefficients of `f ∈ bandlimited L` vanish for `L < freq i`. -/
theorem coef_eq_zero_of_mem_bandlimited {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) {i : S.ι}
    (hi : ¬ S.freq i ≤ L) :
    S.coef (μ := μ) f i = 0 := by
  obtain ⟨c, hc⟩ := S.exists_eq_sum hf
  rw [show f = fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z from funext hc, S.coef_sum, ite_eq_right hi]

/-- Parseval's identity for a finite combination of the `φ j`. -/
theorem integral_sq_sum (s : Finset S.ι) (a : S.ι → ℝ) :
    ∫ x, (∑ j ∈ s, a j * S.φ j x) ^ 2 ∂μ = ∑ j ∈ s, a j ^ 2 := by
  have hf : MemLp (fun x ↦ ∑ j ∈ s, a j * S.φ j x) 2 μ :=
    memLp_finsetSum s fun j _ ↦ (memLp_φ j).const_mul (a j)
  simp only [sq]
  rw [S.integral_sum_mul_eq_sum_coef s a fun j _ ↦ integrable_mul_φ hf j]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [S.integral_sum_φ_mul, ite_eq_left hj]

/-- `reproducingKernel L` is the reproducing kernel of `bandlimited L`. -/
theorem reproducing {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) (z : M) :
    f z = ∫ w, S.reproducingKernel L z w * f w ∂μ := by
  refine (S.eq_sum_coef hf z).trans (Eq.trans ?_ (S.integral_sum_mul_eq_sum_coef
    (S.idx L) (fun i ↦ S.φ i z) fun i _ ↦
      integrable_mul_φ (S.memLp_of_mem_bandlimited hf) i).symm)
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The integral of the diagonal of `reproducingKernel L` is the dimension of `bandlimited L`. -/
theorem integral_reproducingKernel_diag (L : ℝ) :
    ∫ z, S.reproducingKernel L z z ∂μ = finrank ℝ (S.bandlimited L) := by
  have hi : ∀ i, Integrable (fun x ↦ S.φ i x * S.φ i x) μ := fun i ↦ integrable_mul_φ (memLp_φ i) i
  simp only [reproducingKernel]
  rw [integral_finsetSum _ fun i _ ↦ hi i, S.finrank_bandlimited]
  simp [S.integral_mul]

/-- `∫ K(z, w)² dμ(w) = K(z, z)` for the reproducing kernel `K` of `bandlimited L`. -/
theorem integral_reproducingKernel_sq (L : ℝ) (z : M) :
    ∫ w, S.reproducingKernel L z w ^ 2 ∂μ = S.reproducingKernel L z z := by
  refine (S.integral_sq_sum (S.idx L) fun i ↦ S.φ i z).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ sq _

/-- The squared norm of the kernel of `H` at `z` is the diagonal of the kernel of `H²`. -/
theorem integral_multiplierKernel_sq (H : ℝ → ℝ) (L : ℝ) (z : M) :
    ∫ w, S.multiplierKernel H L z w ^ 2 ∂μ = S.multiplierKernel (fun x ↦ H x ^ 2) L z z := by
  refine (S.integral_sq_sum (S.idx L) fun i ↦ H (S.freq i / L) * S.φ i z).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- On a compact space the diagonal of `reproducingKernel L` is integrable for every finite
measure. -/
theorem integrable_reproducingKernel_diag [CompactSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    (L : ℝ) : Integrable (fun z ↦ S.reproducingKernel L z z) ν :=
  (continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).mul (S.continuous_φ i)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Products of functions of `bandlimited L` are integrable. -/
theorem integrable_mul_of_mem_bandlimited (L : ℝ) :
    ∀ f ∈ S.bandlimited L, ∀ g ∈ S.bandlimited L, Integrable (fun x ↦ f x * g x) μ :=
  fun _ hf _ hg ↦
    (S.memLp_of_mem_bandlimited hf).integrable_mul (S.memLp_of_mem_bandlimited hg)

/-- A function of `bandlimited L` with `∫ f² ≤ 0` vanishes everywhere. -/
theorem eq_zero_of_integral_sq_nonpos {L : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L)
    (h : ∫ x, f x ^ 2 ∂μ ≤ 0) : f = 0 := by
  have h1 : ∑ i ∈ S.idx L, S.coef (μ := μ) f i ^ 2 = 0 := by
    rw [← S.integral_sq_eq_sum hf]
    exact le_antisymm h (integral_nonneg fun y ↦ sq_nonneg _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h1
  funext z
  rw [S.eq_sum_coef hf z, Finset.sum_eq_zero fun i hi ↦ ?_]
  · rfl
  · rw [pow_eq_zero_iff two_ne_zero |>.1 (h2 i hi), zero_mul]

end SpectralSystem

end AnalysisToolkit.Spectral
