/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Spectral.Parseval
public import AnalysisToolkit.Spectral.Localizer
public import AnalysisToolkit.Spectral.Summation

/-!
# Smoothed normalised indicators of small balls

The estimates of a kernel `∑ H(freq i / L) φ_i(z) φ_i(w)` are obtained as limits of estimates of
the pairings of the normalised indicators of small balls around `z` and `w`. This file has the
ingredients for a complete spectral system with finite propagation speed.

## Main definitions and results

* `SpectralSystem.normalizedIndicator μ z r`: the indicator of `B(z, r)` divided by its measure.
* `SpectralSystem.tendsto_sum_coef_normalizedIndicator`: the pairings tend to the kernel.
* `SpectralSystem.sum_coef_normalizedIndicator_le`,
  `SpectralSystem.sum_coef_normalizedIndicator_sub_le`: bounds of the coefficients below `Λ`
  from the sup bound and the Lipschitz bound.
* `SpectralSystem.IsComplete.exists_localized_smoothing`: `Φ(√(-Δ) / L)` applied to a normalised
  indicator is supported in a ball of radius `2 c / L + 2 r`.
* `SpectralSystem.IsComplete.exists_integral_sq_le`: the `L²` norm of such a smoothed function.
* `SpectralSystem.IsComplete.abs_tsum_le_of_hasPropagation`: a pairing of `G(√(-Δ) / L) X` with `Y`
  for functions with far apart supports only sees the large times of the cosine transform of `G`.

## Implementation notes

The bound of the coefficients of a normalised indicator is proved by testing against functions of
`bandlimited Λ`, not by Jensen's inequality.

**Provenance.** MR2956935, `BeurlingLandau/Kernel.lean`, in the version of MR3010851 (same author,
Apache-2.0). Changes: names of the library, the lemmas that were private are public, pseudometric
space instead of metric space, two long proofs are divided.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace AnalysisToolkit.Spectral

namespace SpectralSystem

variable {M : Type*} [PseudoMetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ}

/-- If `f ↦ ⟨f, w⟩` is bounded by `D ‖f‖₂` on `E_Λ`, the coefficients of `w` below `Λ` have square
sum at most `D²`. -/
private theorem sum_coef_sq_le {w : M → ℝ} (hw : MemLp w 2 μ) {Λ D : ℝ}
    (h : ∀ f ∈ S.bandlimited Λ, |∫ x, f x * w x ∂μ| ≤ D * Real.sqrt (∫ x, f x ^ 2 ∂μ))
    {F : Finset S.ι} (hF : ∀ i ∈ F, S.freq i ≤ Λ) : ∑ i ∈ F, S.coef w i ^ 2 ≤ D ^ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s := F) (t := S.idx Λ)
    (fun i hi ↦ (S.mem_idx).2 (hF i hi)) fun i _ _ ↦ sq_nonneg _).trans ?_
  set f : M → ℝ := fun z ↦ ∑ j ∈ S.idx Λ, S.coef w j * S.φ j z with hf
  set T : ℝ := ∑ i ∈ S.idx Λ, S.coef w i ^ 2
  have hfE : f ∈ S.bandlimited Λ := S.sum_mem_bandlimited _
  have h1 : ∫ x, f x * w x ∂μ = T := by
    have : ∀ x, f x * w x = ∑ j ∈ S.idx Λ, S.coef w j * (w x * S.φ j x) := by
      intro x
      rw [hf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [this]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_φ hw j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, sq]
    rfl
  have h2 : ∫ x, f x ^ 2 ∂μ = T := by
    rw [S.integral_sq_eq_sum hfE]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hf, S.coef_sum, ite_eq_left ((S.mem_idx).1 hj)]
  have h3 := h f hfE
  rw [h1, h2] at h3
  have h4 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [abs_of_nonneg h4] at h3
  have h5 := Real.sq_sqrt h4
  have h6 := Real.sqrt_nonneg T
  rcases h6.eq_or_lt with h7 | h7
  · rw [← h5, ← h7, zero_pow two_ne_zero]
    exact sq_nonneg D
  · have h8 : Real.sqrt T ≤ D := by
      refine le_of_mul_le_mul_right ?_ h7
      rw [← sq, h5]
      exact h3
    rw [← h5]
    exact pow_le_pow_left₀ h6 h8 2

/-- The indicator of the ball `B(z, r)` divided by the measure of the ball. -/
noncomputable def normalizedIndicator (μ : Measure M) (z : M) (r : ℝ) : M → ℝ :=
  (Metric.ball z r).indicator fun _ ↦ (μ.real (Metric.ball z r))⁻¹

omit [CompactSpace M] in
/-- The normalised indicator of a ball is in `L²(μ)`. -/
theorem memLp_normalizedIndicator (z : M) (r : ℝ) : MemLp (normalizedIndicator μ z r) 2 μ :=
  memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))

omit [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] in
/-- The normalised indicator of `B(z, r)` vanishes outside the ball. -/
private theorem dist_lt_of_normalizedIndicator_ne_zero {z x : M} {r : ℝ}
    (h : normalizedIndicator μ z r x ≠ 0) : dist z x < r := by
  have := Set.mem_of_indicator_ne_zero h
  rwa [Metric.mem_ball'] at this

omit [CompactSpace M] [IsFiniteMeasure μ] in
/-- The pairing with the normalised indicator of a ball is the average over the ball. -/
theorem integral_mul_normalizedIndicator (f : M → ℝ) (z : M) (r : ℝ) :
    ∫ x, f x * normalizedIndicator μ z r x ∂μ = ⨍ x in Metric.ball z r, f x ∂μ := by
  have : (fun x ↦ f x * normalizedIndicator μ z r x)
      = (Metric.ball z r).indicator fun x ↦ (μ.real (Metric.ball z r))⁻¹ * f x := by
    funext x
    by_cases hx : x ∈ Metric.ball z r
    · simp only [normalizedIndicator, Set.indicator_of_mem hx, mul_comm]
    · simp only [normalizedIndicator, Set.indicator_of_notMem hx, mul_zero]
  rw [this, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul,
    setAverage_eq, smul_eq_mul]

variable [μ.IsOpenPosMeasure]

omit [CompactSpace M] [OpensMeasurableSpace M] in
/-- Balls have positive measure. -/
private theorem measureReal_ball_pos (z : M) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (Metric.ball z r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ z hr).ne' (measure_ne_top _ _)

/-- The average over a ball of a continuous function is as close to `a` as the function is on the
ball. -/
private theorem abs_average_sub_le {f : M → ℝ} (hf : Continuous f) (z : M) {r : ℝ} (hr : 0 < r)
    {a D : ℝ} (h : ∀ x ∈ Metric.ball z r, |f x - a| ≤ D) :
    |(⨍ x in Metric.ball z r, f x ∂μ) - a| ≤ D := by
  have hpos := measureReal_ball_pos (μ := μ) z hr
  have hint : IntegrableOn f (Metric.ball z r) μ :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have e : (⨍ x in Metric.ball z r, f x ∂μ) - a
      = (μ.real (Metric.ball z r))⁻¹ * ∫ x in Metric.ball z r, (f x - a) ∂μ := by
    rw [integral_sub hint (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
      setAverage_eq, smul_eq_mul, smul_eq_mul]
    field_simp
  have h1 : ‖∫ x in Metric.ball z r, (f x - a) ∂μ‖ ≤ D * μ.real (Metric.ball z r) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ h x hx
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_comm _ D]
  exact h1

/-- The coefficients of the normalised indicators of small balls tend to the values of `φ i`. -/
private theorem tendsto_coef_normalizedIndicator (z : M) (i : S.ι) :
    Tendsto (fun n : ℕ ↦ S.coef (normalizedIndicator μ z (1 / n)) i) atTop (𝓝 (S.φ i z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (S.continuous_φ i) z (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnδ : 1 / (n : ℝ) < δ := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hn₀
    exact_mod_cast hn
  have e : S.coef (normalizedIndicator μ z (1 / n)) i =
      ⨍ x in Metric.ball z (1 / n), S.φ i x ∂μ := by
    rw [← integral_mul_normalizedIndicator]
    unfold coef
    simp only [mul_comm]
  rw [e, Real.dist_eq]
  refine lt_of_le_of_lt (abs_average_sub_le (S.continuous_φ i) z (by positivity)
    (D := ε / 2) fun x hx ↦ ?_) (half_lt_self hε)
  have := h x ((Metric.mem_ball.1 hx).trans hnδ)
  rw [Real.dist_eq] at this
  exact this.le

/-- The kernel of a multiplier is the limit of the pairings of the coefficients of the normalised
indicators of the balls of radius `1 / n`. -/
theorem tendsto_sum_coef_normalizedIndicator (H : ℝ → ℝ) (L : ℝ) (z w : M) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ S.idx L, H (S.freq i / L) *
      S.coef (normalizedIndicator μ z (1 / n)) i * S.coef (normalizedIndicator μ w (1 / n)) i) atTop
      (𝓝 (S.multiplierKernel H L z w)) :=
  tendsto_finsetSum _ fun i _ ↦
    ((tendsto_coef_normalizedIndicator z i).const_mul _).mul (tendsto_coef_normalizedIndicator w i)

/-- With the sup bound of constant `C`, the coefficients of frequency at most `Λ` of a normalised
indicator have square sum at most `C Λ^m`. -/
theorem sum_coef_normalizedIndicator_le {m : ℕ} {C : ℝ} (hC : 0 < C)
    (hsup : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ)
    (z : M) {r : ℝ} (hr : 0 < r) {Λ : ℝ} (hΛ : 1 ≤ Λ) {F : Finset S.ι}
    (hF : ∀ i ∈ F, S.freq i ≤ Λ) :
    ∑ i ∈ F, S.coef (normalizedIndicator μ z r) i ^ 2 ≤ C * Λ ^ m := by
  have h0 : 0 ≤ C * Λ ^ m := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  refine (sum_coef_sq_le (memLp_normalizedIndicator z r) (fun f hf ↦ ?_)
    hF).trans_eq (Real.sq_sqrt h0)
  rw [integral_mul_normalizedIndicator, ← Real.sqrt_mul h0]
  have := abs_average_sub_le (μ := μ) (S.continuous_of_mem_bandlimited hf) z hr (a := 0)
    (D := Real.sqrt (C * Λ ^ m * ∫ y, f y ^ 2 ∂μ)) fun x _ ↦ by
    rw [sub_zero]
    exact Real.abs_le_sqrt (hsup Λ hΛ f hf x)
  rwa [sub_zero] at this

/-- With the Lipschitz bound of constant `C`, the coefficients of frequency at most `Λ` of the
difference of the normalised indicators of two balls of radius `r` have square sum at most
`C Λ^{m+2} (d(z, z') + 2 r)²`. -/
theorem sum_coef_normalizedIndicator_sub_le {m : ℕ} {C : ℝ} (hC : 0 < C)
    (hlip : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x y,
      (f x - f y) ^ 2 ≤ C * L ^ (m + 2) * dist x y ^ 2 * ∫ z, f z ^ 2 ∂μ)
    (z z' : M) {r : ℝ} (hr : 0 < r) {Λ : ℝ} (hΛ : 1 ≤ Λ) {F : Finset S.ι}
    (hF : ∀ i ∈ F, S.freq i ≤ Λ) :
    ∑ i ∈ F, S.coef (normalizedIndicator μ z r - normalizedIndicator μ z' r) i ^ 2
      ≤ C * Λ ^ (m + 2) * (dist z z' + 2 * r) ^ 2 := by
  set δ : ℝ := dist z z' + 2 * r
  have h0 : 0 ≤ C * Λ ^ (m + 2) := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  have h0' : 0 ≤ C * Λ ^ (m + 2) * δ ^ 2 := mul_nonneg h0 (sq_nonneg _)
  refine (sum_coef_sq_le ((memLp_normalizedIndicator z r).sub (memLp_normalizedIndicator z' r))
    (fun f hf ↦ ?_) hF).trans_eq (Real.sq_sqrt h0')
  have hfc := S.continuous_of_mem_bandlimited hf
  have hf2 : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : ∀ y, Integrable (fun x ↦ f x * normalizedIndicator μ y r x) μ :=
    fun y ↦ hf2.integrable_mul (memLp_normalizedIndicator y r)
  have e : ∫ x, f x * (normalizedIndicator μ z r - normalizedIndicator μ z' r) x ∂μ
      = (⨍ x in Metric.ball z r, f x ∂μ) - ⨍ x in Metric.ball z' r, f x ∂μ := by
    rw [← integral_mul_normalizedIndicator, ← integral_mul_normalizedIndicator,
      ← integral_sub (hi z) (hi z')]
    simp only [Pi.sub_apply, mul_sub]
  rw [e, ← Real.sqrt_mul h0']
  set D : ℝ := Real.sqrt (C * Λ ^ (m + 2) * δ ^ 2 * ∫ y, f y ^ 2 ∂μ)
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
  have hxy : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z' r, |f x - f y| ≤ D := by
    intro x hx y hy
    refine Real.abs_le_sqrt ((hlip Λ hΛ f hf x y).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h0) hI
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h1 := dist_triangle4 x z z' y
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_ball'] at hy
    linarith
  refine abs_average_sub_le hfc z hr fun x hx ↦ ?_
  rw [abs_sub_comm]
  exact abs_average_sub_le hfc z' hr fun y hy ↦ by
    rw [abs_sub_comm]
    exact hxy x hx y hy

/-- Exchange of a sum and an integral against cosines. -/
private theorem tsum_mul_integral_cos {ι : Type*} {p x : ι → ℝ} (hp : Summable fun i ↦ |p i|)
    {g : ℝ → ℝ} (hg : Integrable g) :
    ∑' i, p i * ∫ t, g t * Real.cos (t * x i) = ∫ t, g t * ∑' i, Real.cos (t * x i) * p i := by
  have hsupp : (Function.support p).Countable := by
    have e : Function.support (fun i ↦ |p i|) = Function.support p := by
      ext i
      simp only [Function.mem_support, ne_eq, abs_eq_zero]
    exact e ▸ hp.countable_support
  have := hsupp.to_subtype
  have h1 : ∑' i : Function.support p, p i * ∫ t, g t * Real.cos (t * x i)
      = ∑' i, p i * ∫ t, g t * Real.cos (t * x i) :=
    tsum_subtype_eq_of_support_subset (f := fun i ↦ p i * ∫ t, g t * Real.cos (t * x i))
      (Function.support_mul_subset_left _ _)
  have h2 : ∀ t : ℝ, ∑' i : Function.support p, Real.cos (t * x i) * p i
      = ∑' i, Real.cos (t * x i) * p i := fun t ↦
    tsum_subtype_eq_of_support_subset (f := fun i ↦ Real.cos (t * x i) * p i)
      (Function.support_mul_subset_right _ _)
  rw [← h1]
  simp only [← h2, ← tsum_mul_left, ← integral_const_mul]
  have hb : ∀ (i : Function.support p) (t : ℝ),
      ‖g t * (Real.cos (t * x i) * p i)‖ ≤ ‖g t‖ * |p i| := by
    intro i t
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos _), Real.norm_eq_abs (p i)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have hi : ∀ i : Function.support p,
      Integrable (fun t ↦ g t * (Real.cos (t * x i) * p i)) := by
    intro i
    refine Integrable.mono' (hg.norm.mul_const |p i|)
      (hg.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall (hb i))
  rw [← integral_tsum_of_summable_integral_norm hi]
  · refine tsum_congr fun i ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    ring
  · refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun t ↦ norm_nonneg _) (fun i ↦ ?_)
      ((hp.comp_injective Subtype.val_injective).mul_left (∫ t, ‖g t‖))
    rw [Function.comp_apply, ← integral_mul_const]
    exact integral_mono (hi i).norm (hg.norm.mul_const _) (hb i)

omit [μ.IsOpenPosMeasure] in
/-- `Φ(√(-Δ) / L)` applied to the normalised indicator of `B(z, r)` is supported in the ball of
radius `2 c / L + 2 r` around `z`, where `c` is a bound of the propagation speed. -/
theorem IsComplete.exists_localized_smoothing (hcomp : S.IsComplete) {c : ℝ} (hc : 0 < c)
    (hprop : S.HasPropagation c) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ) {L : ℝ} (hL : 0 < L)
    (z : M) {r : ℝ} (hr : 0 < r) :
    ∃ X : M → ℝ, MemLp X 2 μ ∧
      (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef (normalizedIndicator μ z r) i) ∧
      ∀ x, X x ≠ 0 → dist z x < 2 * c / L + 2 * r := by
  obtain ⟨A, -, hΦb⟩ := hΦ.decay 0
  have hΦb' : ∀ i, |Φ (S.freq i / L)| ≤ A := fun i ↦ by
    have := hΦb (S.freq i / L)
    rwa [pow_zero, div_one] at this
  set u : M → ℝ := normalizedIndicator μ z r
  have huL : MemLp u 2 μ := memLp_normalizedIndicator z r
  obtain ⟨U, hU, hUc⟩ := hcomp.exists_multiplier huL hΦb'
  set ρ : ℝ := 2 * c / L + 2 * r
  set B : Set M := Metric.ball z ρ with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  set v : M → ℝ := Bᶜ.indicator U with hv
  have hvL : MemLp v 2 μ := hU.indicator hBm.compl.nullMeasurableSet
  have hηi : Integrable η := by
    refine hΦ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ hΦ.eq_zero t ?_)
    by_contra hlt
    exact ht (abs_le.1 (not_le.1 hlt).le)
  set p : S.ι → ℝ := fun i ↦ S.coef u i * S.coef v i with hp
  have hps : Summable fun i ↦ |p i| := (hcomp.hasSum_mul huL hvL).summable.abs
  have hzero : ∫ x, U x * v x ∂μ = 0 := by
    rw [← (hcomp.hasSum_mul hU hvL).tsum_eq]
    have e : ∀ i, S.coef U i * S.coef v i = p i * ∫ t, η t * Real.cos (t * (S.freq i / L)) := by
      intro i
      rw [← hΦ.eq_integral, hUc, hp]
      ring
    simp only [e]
    rw [tsum_mul_integral_cos hps hηi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    rcases le_or_gt 1 |t| with ht | ht
    · simp only [hΦ.eq_zero t ht, zero_mul, Pi.zero_apply]
    have hρr : c * |t / L| < ρ - r := by
      rw [abs_div, abs_of_pos hL]
      have h1 : c * (|t| / L) ≤ c / L := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le ht.le) hL.le
      have h2 : c / L < 2 * c / L := div_lt_div_of_pos_right (by linarith) hL
      linarith
    have h0 := hprop u v huL hvL (t / L) (ρ - r) hρr fun x y hx hy ↦ by
      have h1 := dist_lt_of_normalizedIndicator_ne_zero hx
      have h2 : y ∈ Bᶜ := Set.mem_of_indicator_ne_zero hy
      rw [Set.mem_compl_iff, hB, Metric.mem_ball', not_lt] at h2
      have h3 := dist_triangle z x y
      linarith
    have e2 : ∑' i, Real.cos (t * (S.freq i / L)) * p i = 0 := by
      rw [← h0]
      refine tsum_congr fun i ↦ ?_
      rw [hp, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
    simp only [e2, mul_zero, Pi.zero_apply]
  have hae : ∀ᵐ x ∂μ, x ∉ B → U x = 0 := by
    have e : (fun x ↦ U x * v x) = fun x ↦ v x ^ 2 := by
      funext x
      by_cases hx : x ∈ Bᶜ
      · simp only [hv, Set.indicator_of_mem hx, sq]
      · simp only [hv, Set.indicator_of_notMem hx, mul_zero, zero_pow two_ne_zero]
    rw [e, integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (v x)) hvL.integrable_sq] at hzero
    filter_upwards [hzero] with x hx hxB
    have : v x = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
    rwa [hv, Set.indicator_of_mem (show x ∈ Bᶜ from hxB)] at this
  have haeq : B.indicator U =ᵐ[μ] U := by
    filter_upwards [hae] with x hx
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hx h]
  refine ⟨B.indicator U, hU.indicator hBm.nullMeasurableSet, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [coef_congr haeq, hUc]
  · have := Set.mem_of_indicator_ne_zero hx
    rwa [hB, Metric.mem_ball'] at this

omit [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- If the coefficients of `w` of frequency at most `Λ` have square sum at most `B Λ^p`, the
function with coefficients `Φ(freq i / L) ⟨w, φ_i⟩` has square norm at most `C B L^p`, with `C`
depending only on the localizer and on `p`. -/
theorem IsComplete.exists_integral_sq_le (hcomp : S.IsComplete) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ)
    (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L B : ℝ), 1 ≤ L → 0 ≤ B → ∀ (w X : M → ℝ), MemLp X 2 μ →
      (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef w i) →
      (∀ Λ : ℝ, 1 ≤ Λ → ∀ F : Finset S.ι, (∀ i ∈ F, S.freq i ≤ Λ) →
        ∑ i ∈ F, S.coef w i ^ 2 ≤ B * Λ ^ p) →
      ∫ x, X x ^ 2 ∂μ ≤ C * B * L ^ p := by
  obtain ⟨C₁, hC₁, hsw⟩ := exists_sum_weight_le p
  obtain ⟨A, hA, hΦb⟩ := hΦ.decay (p + 2)
  refine ⟨C₁ * A ^ 2, mul_pos hC₁ (pow_pos hA _), fun L B hL hB w X hX hXc hw ↦ ?_⟩
  have hW : ∀ t : ℝ, 0 ≤ t → 0 ≤ Φ t ^ 2 ∧ Φ t ^ 2 ≤ A ^ 2 / (1 + t) ^ (p + 2) := by
    intro t ht
    refine ⟨sq_nonneg _, ?_⟩
    have h1 := hΦb t
    rw [abs_of_nonneg ht] at h1
    have h2 : (1 : ℝ) ≤ (1 + t) ^ (p + 2) := one_le_pow₀ (by linarith)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow] at h3
    refine h3.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
    exact le_self_pow₀ h2 two_ne_zero
  rw [← (hcomp X hX).tsum_eq]
  refine (hcomp X hX).summable.tsum_le_of_sum_le fun F ↦ ?_
  have h1 := hsw S.freq (fun i ↦ S.coef w i ^ 2) (A ^ 2) B (fun t ↦ Φ t ^ 2) S.freq_nonneg
    (fun i ↦ sq_nonneg _) (sq_nonneg _) hB hw hW L hL 0 le_rfl F fun i _ ↦ by
      rw [zero_mul]; exact S.freq_nonneg i
  rw [add_zero, div_one] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
  rw [hXc, mul_pow]

omit [μ.IsOpenPosMeasure] in
/-- If `G` is the cosine transform of `g` and `X`, `Y` are supported near `z` and `w`, the sum
`∑ G(freq i / L) ⟨X, φ_i⟩ ⟨Y, φ_i⟩` only sees the times `T ≤ |t|`, where `c T / L` is at most the
distance of the supports. -/
theorem IsComplete.abs_tsum_le_of_hasPropagation (hcomp : S.IsComplete) {c : ℝ} (hc : 0 < c)
    (hprop : S.HasPropagation c) {g G : ℝ → ℝ} (hg : Integrable g)
    (hG : ∀ x, G x = ∫ t, g t * Real.cos (t * x)) {L : ℝ} (hL : 0 < L) {z w : M} {X Y : M → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {ρ₁ ρ₂ : ℝ} (hXs : ∀ x, X x ≠ 0 → dist z x < ρ₁)
    (hYs : ∀ y, Y y ≠ 0 → dist w y < ρ₂) {P α : ℝ} (hα : 0 < α)
    (hXn : ∫ x, X x ^ 2 ∂μ ≤ P * α ^ 2) (hYn : ∫ x, Y x ^ 2 ∂μ ≤ P) {T : ℝ}
    (hT : c * T / L ≤ dist z w - ρ₁ - ρ₂) :
    |∑' i, G (S.freq i / L) * (S.coef X i * S.coef Y i)|
      ≤ P * α * ∫ t in {t | T ≤ |t|}, |g t| := by
  set p : S.ι → ℝ := fun i ↦ S.coef X i * S.coef Y i with hp
  have hps : Summable fun i ↦ |p i| := (hcomp.hasSum_mul hX hY).summable.abs
  have hsum : ∑' i, |p i| ≤ P * α := by
    have h1 := ((hcomp X hX).div_const α).add ((hcomp Y hY).mul_left α)
    have h2 := h1.div_const 2
    have h3 : ∑' i, |p i| ≤ ((∫ x, X x ^ 2 ∂μ) / α + α * ∫ x, Y x ^ 2 ∂μ) / 2 := by
      refine hasSum_le (fun i ↦ ?_) hps.hasSum h2
      have h4 : 0 ≤ (|S.coef X i| - α * |S.coef Y i|) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
      have h5 : (|S.coef X i| - α * |S.coef Y i|) ^ 2 / α
          = S.coef X i ^ 2 / α + α * S.coef Y i ^ 2 - 2 * (|S.coef X i| * |S.coef Y i|) := by
        rw [← sq_abs (S.coef X i), ← sq_abs (S.coef Y i)]
        field_simp
        ring
      rw [hp, abs_mul]
      linarith
    refine h3.trans ?_
    have h6 : (∫ x, X x ^ 2 ∂μ) / α ≤ P * α := by
      rw [div_le_iff₀ hα]
      linarith [show P * α * α = P * α ^ 2 by ring]
    have h7 := mul_le_mul_of_nonneg_left hYn hα.le
    linarith [mul_comm P α]
  have e : ∑' i, G (S.freq i / L) * p i = ∫ t, g t * ∑' i, Real.cos (t * (S.freq i / L)) * p i := by
    rw [← tsum_mul_integral_cos hps hg]
    exact tsum_congr fun i ↦ by rw [hG, mul_comm]
  set s : Set ℝ := {t | T ≤ |t|}
  have hsm : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
  have hb : ‖∫ t, g t * ∑' i, Real.cos (t * (S.freq i / L)) * p i‖
      ≤ ∫ t, s.indicator (fun t ↦ P * α * |g t|) t := by
    refine norm_integral_le_of_norm_le ((hg.abs.const_mul _).indicator hsm)
      (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht, norm_mul, Real.norm_eq_abs, mul_comm (P * α)]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum) (abs_nonneg _)
      refine tsum_of_norm_bounded hps.hasSum fun i ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [Set.indicator_of_notMem ht]
      have ht' : |t| < T := not_le.1 ht
      have hr : c * |t / L| < dist z w - ρ₁ - ρ₂ := by
        refine lt_of_lt_of_le ?_ hT
        rw [abs_div, abs_of_pos hL, mul_div_assoc']
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht' hc) hL
      have h0 := hprop X Y hX hY (t / L) _ hr fun x y hx hy ↦ by
        have h1 := hXs x hx
        have h2 := hYs y hy
        have h3 := dist_triangle4 z x y w
        rw [dist_comm y w] at h3
        linarith
      have e2 : ∑' i, Real.cos (t * (S.freq i / L)) * p i = 0 := by
        rw [← h0]
        refine tsum_congr fun i ↦ ?_
        rw [hp, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
      rw [e2, mul_zero, norm_zero]
  rw [e, ← Real.norm_eq_abs]
  refine hb.trans_eq ?_
  rw [integral_indicator hsm, integral_const_mul]

end SpectralSystem

end AnalysisToolkit.Spectral
