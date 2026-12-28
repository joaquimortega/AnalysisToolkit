/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Spectral.Basic

/-!
# Complete spectral systems and the properties of their band-limited functions

A spectral system is *complete* if the `φ i` are an orthonormal basis of `L²(μ)`. This file defines
completeness and the three properties of a spectral system from which the decay of the kernels of
multipliers follows, and proves the consequences of completeness.

## Main definitions

* `SpectralSystem.IsComplete`: Parseval's identity `∑ ⟨f, φ_i⟩² = ∫ f²`.
* `SpectralSystem.HasPropagation c`: the operators `cos (t √(-Δ))` have speed at most `c`.
* `SpectralSystem.HasSupBound m`: `f(x)² ≤ C L^m ‖f‖²` for `f ∈ bandlimited L`, `1 ≤ L`.
* `SpectralSystem.HasLipschitzBound m`: `(f x - f y)² ≤ C L^(m+2) d(x, y)² ‖f‖²`.

## Main results

* `SpectralSystem.IsComplete.hasSum_mul`: `∑ ⟨f, φ_i⟩ ⟨v, φ_i⟩ = ∫ f v`.
* `SpectralSystem.IsComplete.exists_multiplier`: a bounded sequence of multipliers acts on `L²(μ)`.
* `SpectralSystem.HasSupBound.diag_le`: `reproducingKernel L z z ≤ C L^m`.

**Provenance.** MR2956935, `BeurlingLandau/Kernel.lean`, in the version of MR3010851 (same author,
Apache-2.0). Changes: names of the library, pseudometric space instead of metric space.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AnalysisToolkit.Spectral

namespace SpectralSystem

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] {μ : Measure M}
  (S : SpectralSystem M μ)

/-- The functions `φ i` are a basis of `L²(μ)`: Parseval's identity holds. -/
def IsComplete : Prop := ∀ f : M → ℝ, MemLp f 2 μ →
    HasSum (fun i ↦ S.coef f i ^ 2) (∫ x, f x ^ 2 ∂μ)

/-- The operators `cos (t √(-Δ))` have propagation speed at most `c`: if the supports of `f` and `v`
are at distance at least `r > c |t|`, then `∑ cos (t freq_i) ⟨f, φ_i⟩ ⟨v, φ_i⟩ = 0`. -/
def HasPropagation (c : ℝ) : Prop :=
  ∀ f v : M → ℝ, MemLp f 2 μ → MemLp v 2 μ → ∀ t r : ℝ, c * |t| < r →
    (∀ x y, f x ≠ 0 → v y ≠ 0 → r ≤ dist x y) →
      ∑' i, Real.cos (t * S.freq i) * S.coef f i * S.coef v i = 0

/-- `f(x)² ≤ C L^m ‖f‖₂²` for `f ∈ bandlimited L` and `1 ≤ L`. -/
def HasSupBound (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x,
    f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ

/-- `(f x - f y)² ≤ C L^{m+2} d(x, y)² ‖f‖₂²` for `f ∈ bandlimited L` and `1 ≤ L`. -/
def HasLipschitzBound (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x y,
    (f x - f y) ^ 2 ≤ C * L ^ (m + 2) * dist x y ^ 2 * ∫ z, f z ^ 2 ∂μ

variable {S} [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ]

/-- The functions `φ i` are in `L²(μ)`. -/
theorem memLp_φ (i : S.ι) : MemLp (S.φ i) 2 μ :=
  (S.continuous_φ i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The product of an `L²` function with `φ i` is integrable. -/
theorem integrable_mul_φ {f : M → ℝ} (hf : MemLp f 2 μ) (i : S.ι) :
    Integrable (fun x ↦ f x * S.φ i x) μ :=
  hf.integrable_mul (memLp_φ i)

omit [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] in
/-- The coefficients of almost everywhere equal functions agree. -/
theorem coef_congr {f g : M → ℝ} (h : f =ᵐ[μ] g) (i : S.ι) : S.coef f i = S.coef g i :=
  integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- The coefficient of a difference of two functions of `L²` is the difference. -/
theorem coef_sub {f g : M → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (i : S.ι) :
    S.coef (f - g) i = S.coef f i - S.coef g i := by
  unfold coef
  rw [← integral_sub (integrable_mul_φ hf i) (integrable_mul_φ hg i)]
  simp only [Pi.sub_apply, sub_mul]

/-- Parseval's identity for a scalar product, by polarization. -/
theorem IsComplete.hasSum_mul (h : S.IsComplete) {f v : M → ℝ} (hf : MemLp f 2 μ)
    (hv : MemLp v 2 μ) :
    HasSum (fun i ↦ S.coef f i * S.coef v i) (∫ x, f x * v x ∂μ) := by
  have h1 := h (f + v) (hf.add hv)
  have h2 := h (f - v) (hf.sub hv)
  have hadd : ∀ i, S.coef (f + v) i = S.coef f i + S.coef v i := by
    intro i
    unfold coef
    rw [← integral_add (integrable_mul_φ hf i) (integrable_mul_φ hv i)]
    simp only [Pi.add_apply, add_mul]
  have h3 := (h1.sub h2).div_const 4
  have e1 : (fun i ↦ (S.coef (f + v) i ^ 2 - S.coef (f - v) i ^ 2) / 4)
      = fun i ↦ S.coef f i * S.coef v i := by
    funext i
    rw [hadd, coef_sub hf hv]
    ring
  have e2 : ((∫ x, (f + v) x ^ 2 ∂μ) - ∫ x, (f - v) x ^ 2 ∂μ) / 4 = ∫ x, f x * v x ∂μ := by
    rw [← integral_sub (hf.add hv).integrable_sq (hf.sub hv).integrable_sq,
      ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rwa [e1, e2] at h3

/-- By the Riesz–Fischer theorem a bounded sequence `a` acts on `L²(μ)`: for `f ∈ L²` there is
`U ∈ L²` with coefficients `a i ⟨f, φ_i⟩`. -/
theorem IsComplete.exists_multiplier (h : S.IsComplete) {f : M → ℝ} (hf : MemLp f 2 μ) {a : S.ι → ℝ}
    {A : ℝ} (ha : ∀ i, |a i| ≤ A) :
    ∃ U : M → ℝ, MemLp U 2 μ ∧ ∀ i, S.coef U i = a i * S.coef f i := by
  set e : S.ι → Lp ℝ 2 μ := fun i ↦ (memLp_φ i).toLp (S.φ i) with he
  have hinner : ∀ (U : Lp ℝ 2 μ) (i : S.ι), inner ℝ (e i) U = S.coef U i := by
    intro U i
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_φ (S := S) i).coeFn_toLp] with x hx
    simp only [he, hx, RCLike.inner_apply, conj_trivial]
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    have : S.coef (e j) i = ∫ x, S.φ j x * S.φ i x ∂μ :=
      coef_congr (memLp_φ (S := S) j).coeFn_toLp i
    rw [this, S.integral_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have hsq : Summable fun i ↦ ‖a i * S.coef f i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) (fun i ↦ ?_)
      ((h f hf).summable.mul_left (A ^ 2))
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have hs : Summable fun i ↦ (a i * S.coef f i) • e i := by
    have := (horth.orthogonalFamily.summable_iff_norm_sq_summable
      (fun i ↦ a i * S.coef f i)).2 hsq
    simpa only [LinearIsometry.toSpanSingleton_apply] using this
  set U : Lp ℝ 2 μ := ∑' i, (a i * S.coef f i) • e i with hU
  refine ⟨U, Lp.memLp U, fun j ↦ ?_⟩
  rw [← hinner]
  have h1 := (hs.hasSum.mapL (innerSL ℝ (e j)))
  simp only [innerSL_apply_apply, inner_smul_right] at h1
  rw [← hU] at h1
  refine h1.unique ?_
  have h2 : ∀ i, i ≠ j → a i * S.coef f i * inner ℝ (e j) (e i) = 0 := by
    intro i hij
    rw [horth.inner_eq_zero (Ne.symm hij), mul_zero]
  have h3 := hasSum_single j h2
  rwa [real_inner_self_eq_norm_sq, horth.norm_eq_one, one_pow, mul_one] at h3

/-- The sup bound gives `reproducingKernel L z z ≤ C L^m`. -/
theorem HasSupBound.diag_le {m : ℕ} (h : S.HasSupBound m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z, S.reproducingKernel L z z ≤ C * L ^ m := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun L hL z ↦ ?_⟩
  have h1 := hb L hL _ (S.reproducingKernel_mem_bandlimited L z) z
  rw [S.integral_reproducingKernel_sq] at h1
  have h0 : 0 ≤ S.reproducingKernel L z z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hCL : 0 ≤ C * L ^ m := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  rcases h0.eq_or_lt with h2 | h2
  · rwa [← h2]
  · rw [sq] at h1
    exact le_of_mul_le_mul_right h1 h2

end SpectralSystem

end AnalysisToolkit.Spectral
