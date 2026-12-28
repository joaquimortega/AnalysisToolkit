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
Apache-2.0). Changes: names of the library, the lemmas that were private are public, a pseudometric
space instead of a compact metric space and any measure instead of a finite one, two long proofs are
divided.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace AnalysisToolkit.Spectral

namespace SpectralSystem

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] {μ : Measure M}

/-- The indicator of the ball `B(z, r)` divided by the measure of the ball; it is `0` if this
measure is `0` or infinite. -/
noncomputable def normalizedIndicator (μ : Measure M) (z : M) (r : ℝ) : M → ℝ :=
  (Metric.ball z r).indicator fun _ ↦ (μ.real (Metric.ball z r))⁻¹

/-- The normalised indicator of `B(z, r)` vanishes outside the ball. -/
private theorem dist_lt_of_normalizedIndicator_ne_zero {z x : M} {r : ℝ}
    (h : normalizedIndicator μ z r x ≠ 0) : dist z x < r := by
  have := Set.mem_of_indicator_ne_zero h
  rwa [Metric.mem_ball'] at this

/-- The normalised indicator of a ball whose measure is `0` or infinite is `0`. -/
private theorem normalizedIndicator_eq_zero {z : M} {r : ℝ}
    (h : μ.real (Metric.ball z r) = 0) : normalizedIndicator μ z r = 0 := by
  funext x
  simp [normalizedIndicator, h]

/-- The average over a ball of a function of `L²` is as close to `a` as the function is on the
ball. -/
private theorem abs_average_sub_le {f : M → ℝ} (hf : MemLp f 2 μ) {z : M} {r : ℝ}
    (h0 : μ.real (Metric.ball z r) ≠ 0) {a D : ℝ} (h : ∀ x ∈ Metric.ball z r, |f x - a| ≤ D) :
    |(⨍ x in Metric.ball z r, f x ∂μ) - a| ≤ D := by
  have hpos : 0 < μ.real (Metric.ball z r) := lt_of_le_of_ne measureReal_nonneg h0.symm
  have hfin : μ (Metric.ball z r) ≠ ⊤ := fun h ↦ h0 (by simp [Measure.real, h])
  have hint : IntegrableOn f (Metric.ball z r) μ := by
    have : IsFiniteMeasure (μ.restrict (Metric.ball z r)) := ⟨by simpa using hfin.lt_top⟩
    exact (hf.restrict _).integrable one_le_two
  have e : (⨍ x in Metric.ball z r, f x ∂μ) - a
      = (μ.real (Metric.ball z r))⁻¹ * ∫ x in Metric.ball z r, (f x - a) ∂μ := by
    rw [integral_sub hint (integrableOn_const hfin), setIntegral_const,
      setAverage_eq, smul_eq_mul, smul_eq_mul]
    field_simp
  have h1 : ‖∫ x in Metric.ball z r, (f x - a) ∂μ‖ ≤ D * μ.real (Metric.ball z r) :=
    norm_setIntegral_le_of_norm_le_const hfin.lt_top fun x hx ↦ h x hx
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_comm _ D]
  exact h1

/-- A function of `L²` is small somewhere on every set of infinite measure. -/
private theorem exists_abs_lt_of_measure_eq_top {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 ν) {B : Set X} (hB : ν B = ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ B, |f x| < ε := by
  by_contra hcon
  push Not at hcon
  have h1 := hf.integrable_sq.measure_ge_lt_top (pow_pos hε 2)
  refine h1.ne (top_le_iff.1 (hB ▸ measure_mono fun x hx ↦ ?_))
  change ε ^ 2 ≤ f x ^ 2
  rw [← sq_abs (f x)]
  exact pow_le_pow_left₀ hε.le (hcon x hx) 2

variable [OpensMeasurableSpace M]

/-- The normalised indicator of a ball is in `L²(μ)`. -/
theorem memLp_normalizedIndicator (z : M) (r : ℝ) : MemLp (normalizedIndicator μ z r) 2 μ := by
  refine memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet _ ?_
  rcases eq_or_ne (μ (Metric.ball z r)) ⊤ with h | h
  exacts [Or.inl (by simp [Measure.real, h]), Or.inr h]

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

variable {S : SpectralSystem M μ}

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

/-- The coefficients of the normalised indicators of small balls tend to the values of `φ i`. If the
small balls around `z` have infinite measure, both are `0`, since `φ i` is in `L²(μ)`. -/
private theorem tendsto_coef_normalizedIndicator [μ.IsOpenPosMeasure] (z : M) (i : S.ι) :
    Tendsto (fun n : ℕ ↦ S.coef (normalizedIndicator μ z (1 / n)) i) atTop (𝓝 (S.φ i z)) := by
  have hcoef (r : ℝ) :
      S.coef (normalizedIndicator μ z r) i = ⨍ x in Metric.ball z r, S.φ i x ∂μ := by
    rw [← integral_mul_normalizedIndicator]
    unfold coef
    simp only [mul_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (S.continuous_φ i) z (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnδ : 1 / (n : ℝ) < δ := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hn₀
    exact_mod_cast hn
  have hr : (0 : ℝ) < 1 / n := by positivity
  have hnear : ∀ x ∈ Metric.ball z (1 / n), |S.φ i x - S.φ i z| ≤ ε / 2 := fun x hx ↦
    (h x ((Metric.mem_ball.1 hx).trans hnδ)).le
  rcases eq_or_ne (μ.real (Metric.ball z (1 / n))) 0 with h0 | h0
  · have htop : μ (Metric.ball z (1 / n)) = ⊤ :=
      ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_left (Metric.measure_ball_pos μ z hr).ne'
    have hz : |S.φ i z| < ε := by
      obtain ⟨x, hx, hxε⟩ := exists_abs_lt_of_measure_eq_top (memLp_φ i) htop (half_pos hε)
      have h1 := abs_sub_abs_le_abs_sub (S.φ i z) (S.φ i x)
      rw [abs_sub_comm] at h1
      linarith [hnear x hx]
    rw [normalizedIndicator_eq_zero h0, Real.dist_eq]
    simpa [coef] using hz
  · rw [hcoef, Real.dist_eq]
    exact (abs_average_sub_le (memLp_φ i) h0 hnear).trans_lt (half_lt_self hε)

/-- The kernel of a multiplier is the limit of the pairings of the coefficients of the normalised
indicators of the balls of radius `1 / n`. -/
theorem tendsto_sum_coef_normalizedIndicator [μ.IsOpenPosMeasure] (H : ℝ → ℝ) (L : ℝ) (z w : M) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ S.idx L, H (S.freq i / L) *
      S.coef (normalizedIndicator μ z (1 / n)) i * S.coef (normalizedIndicator μ w (1 / n)) i) atTop
      (𝓝 (S.multiplierKernel H L z w)) :=
  tendsto_finsetSum _ fun i _ ↦
    ((tendsto_coef_normalizedIndicator z i).const_mul _).mul (tendsto_coef_normalizedIndicator w i)

/-- With the sup bound of constant `C`, the coefficients of frequency at most `Λ` of a normalised
indicator have square sum at most `C Λ^m`. -/
theorem sum_coef_normalizedIndicator_le {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hsup : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ)
    (z : M) (r : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) {F : Finset S.ι} (hF : ∀ i ∈ F, S.freq i ≤ Λ) :
    ∑ i ∈ F, S.coef (normalizedIndicator μ z r) i ^ 2 ≤ C * Λ ^ m := by
  have h0 : 0 ≤ C * Λ ^ m := mul_nonneg hC (pow_nonneg (by linarith) _)
  rcases eq_or_ne (μ.real (Metric.ball z r)) 0 with hB | hB
  · simpa [normalizedIndicator_eq_zero hB, coef] using h0
  refine (sum_coef_sq_le (memLp_normalizedIndicator z r) (fun f hf ↦ ?_)
    hF).trans_eq (Real.sq_sqrt h0)
  rw [integral_mul_normalizedIndicator, ← Real.sqrt_mul h0]
  have := abs_average_sub_le (S.memLp_of_mem_bandlimited hf) hB (a := 0)
    (D := Real.sqrt (C * Λ ^ m * ∫ y, f y ^ 2 ∂μ)) fun x _ ↦ by
    rw [sub_zero]
    exact Real.abs_le_sqrt (hsup Λ hΛ f hf x)
  rwa [sub_zero] at this

omit [OpensMeasurableSpace M] in
/-- The averages of a function of `L²` over two balls of the same radius differ at most by `D` if
the values of the function on the two balls do. The average over a ball of infinite measure is `0`.
-/
private theorem abs_average_sub_average_le [μ.IsOpenPosMeasure] {f : M → ℝ} (hf : MemLp f 2 μ)
    {z z' : M} {r : ℝ} (hr : 0 < r) {D : ℝ}
    (h : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z' r, |f x - f y| ≤ D) :
    |(⨍ x in Metric.ball z r, f x ∂μ) - ⨍ x in Metric.ball z' r, f x ∂μ| ≤ D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans
    (h z (Metric.mem_ball_self hr) z' (Metric.mem_ball_self hr))
  have htop (w : M) (hw : μ.real (Metric.ball w r) = 0) : μ (Metric.ball w r) = ⊤ :=
    ((ENNReal.toReal_eq_zero_iff _).1 hw).resolve_left (Metric.measure_ball_pos μ w hr).ne'
  have hzero (w : M) (hw : μ.real (Metric.ball w r) = 0) : ⨍ x in Metric.ball w r, f x ∂μ = 0 := by
    rw [setAverage_eq, hw, inv_zero, zero_smul]
  -- a function which is near to its values on a ball of infinite measure is small
  have key {w w' : M} (hw : μ.real (Metric.ball w r) = 0)
      (h : ∀ x ∈ Metric.ball w r, ∀ y ∈ Metric.ball w' r, |f x - f y| ≤ D) :
      |⨍ x in Metric.ball w' r, f x ∂μ| ≤ D := by
    rcases eq_or_ne (μ.real (Metric.ball w' r)) 0 with hw' | hw'
    · rwa [hzero w' hw', abs_zero]
    · have := abs_average_sub_le hf hw' (a := 0) (D := D) fun y hy ↦ by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨x, hx, hxε⟩ := exists_abs_lt_of_measure_eq_top hf (htop w hw) hε
        have h1 := abs_sub_abs_le_abs_sub (f y) (f x)
        rw [abs_sub_comm] at h1
        rw [sub_zero]
        linarith [h x hx y hy]
      rwa [sub_zero] at this
  rcases eq_or_ne (μ.real (Metric.ball z r)) 0 with hz | hz
  · rw [hzero z hz, zero_sub, abs_neg]
    exact key hz h
  rcases eq_or_ne (μ.real (Metric.ball z' r)) 0 with hz' | hz'
  · rw [hzero z' hz', sub_zero]
    exact key hz' fun x hx y hy ↦ by rw [abs_sub_comm]; exact h y hy x hx
  refine abs_average_sub_le hf hz fun x hx ↦ ?_
  rw [abs_sub_comm]
  exact abs_average_sub_le hf hz' fun y hy ↦ by
    rw [abs_sub_comm]
    exact h x hx y hy

/-- With the Lipschitz bound of constant `C`, the coefficients of frequency at most `Λ` of the
difference of the normalised indicators of two balls of radius `r` have square sum at most
`C Λ^{m+2} (d(z, z') + 2 r)²`. -/
theorem sum_coef_normalizedIndicator_sub_le [μ.IsOpenPosMeasure] {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x y,
      (f x - f y) ^ 2 ≤ C * L ^ (m + 2) * dist x y ^ 2 * ∫ z, f z ^ 2 ∂μ)
    (z z' : M) (r : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) {F : Finset S.ι} (hF : ∀ i ∈ F, S.freq i ≤ Λ) :
    ∑ i ∈ F, S.coef (normalizedIndicator μ z r - normalizedIndicator μ z' r) i ^ 2
      ≤ C * Λ ^ (m + 2) * (dist z z' + 2 * r) ^ 2 := by
  set δ : ℝ := dist z z' + 2 * r
  have h0 : 0 ≤ C * Λ ^ (m + 2) := mul_nonneg hC (pow_nonneg (by linarith) _)
  have h0' : 0 ≤ C * Λ ^ (m + 2) * δ ^ 2 := mul_nonneg h0 (sq_nonneg _)
  rcases le_or_gt r 0 with hr | hr
  · have hB (w : M) : normalizedIndicator μ w r = 0 :=
      normalizedIndicator_eq_zero (by simp [Metric.ball_eq_empty.2 hr])
    simpa [hB, coef] using h0'
  refine (sum_coef_sq_le ((memLp_normalizedIndicator z r).sub (memLp_normalizedIndicator z' r))
    (fun f hf ↦ ?_) hF).trans_eq (Real.sq_sqrt h0')
  have hf2 : MemLp f 2 μ := S.memLp_of_mem_bandlimited hf
  have hi : ∀ y, Integrable (fun x ↦ f x * normalizedIndicator μ y r x) μ :=
    fun y ↦ hf2.integrable_mul (memLp_normalizedIndicator y r)
  have e : ∫ x, f x * (normalizedIndicator μ z r - normalizedIndicator μ z' r) x ∂μ
      = (⨍ x in Metric.ball z r, f x ∂μ) - ⨍ x in Metric.ball z' r, f x ∂μ := by
    rw [← integral_mul_normalizedIndicator, ← integral_mul_normalizedIndicator,
      ← integral_sub (hi z) (hi z')]
    simp only [Pi.sub_apply, mul_sub]
  rw [e, ← Real.sqrt_mul h0']
  refine abs_average_sub_average_le hf2 hr fun x hx y hy ↦ ?_
  refine Real.abs_le_sqrt ((hlip Λ hΛ f hf x y).trans ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h0)
    (integral_nonneg fun y ↦ sq_nonneg _)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  have h1 := dist_triangle4 x z z' y
  rw [Metric.mem_ball] at hx
  rw [Metric.mem_ball'] at hy
  linarith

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

/-- `Φ(√(-Δ) / L)` propagates at most by `c / L`: it has no correlation between functions whose
supports are further apart. -/
private theorem integral_mul_eq_zero_of_far (hcomp : S.IsComplete) {c : ℝ} (hc : 0 ≤ c)
    (hprop : S.HasPropagation c) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ) {L : ℝ} (hL : 0 < L)
    {u U v : M → ℝ} (huL : MemLp u 2 μ) (hU : MemLp U 2 μ) (hvL : MemLp v 2 μ)
    (hUc : ∀ i, S.coef U i = Φ (S.freq i / L) * S.coef u i) {σ : ℝ} (hσ : c / L < σ)
    (hsep : ∀ x y, u x ≠ 0 → v y ≠ 0 → σ ≤ dist x y) : ∫ x, U x * v x ∂μ = 0 := by
  have hηi : Integrable η := by
    refine hΦ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ hΦ.eq_zero t ?_)
    by_contra hlt
    exact ht (abs_le.1 (not_le.1 hlt).le)
  set p : S.ι → ℝ := fun i ↦ S.coef u i * S.coef v i with hp
  have hps : Summable fun i ↦ |p i| := (hcomp.hasSum_mul huL hvL).summable.abs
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
  have hρr : c * |t / L| < σ := by
    refine lt_of_le_of_lt ?_ hσ
    rw [abs_div, abs_of_pos hL, mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc ht.le) hL.le
  have h0 := hprop u v huL hvL (t / L) σ hρr hsep
  have e2 : ∑' i, Real.cos (t * (S.freq i / L)) * p i = 0 := by
    rw [← h0]
    refine tsum_congr fun i ↦ ?_
    rw [hp, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
  simp only [e2, mul_zero, Pi.zero_apply]

/-- `Φ(√(-Δ) / L)` applied to the normalised indicator of `B(z, r)` is supported in the ball of
radius `2 c / L + 2 r` around `z`, where `c` is a bound of the propagation speed. -/
theorem IsComplete.exists_localized_smoothing (hcomp : S.IsComplete) {c : ℝ} (hc : 0 ≤ c)
    (hprop : S.HasPropagation c) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ) {L : ℝ} (hL : 0 < L)
    (z : M) (r : ℝ) :
    ∃ X : M → ℝ, MemLp X 2 μ ∧
      (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef (normalizedIndicator μ z r) i) ∧
      ∀ x, X x ≠ 0 → dist z x < 2 * c / L + 2 * r := by
  rcases le_or_gt r 0 with hr | hr
  · have h0 : normalizedIndicator μ z r = 0 :=
      normalizedIndicator_eq_zero (by simp [Metric.ball_eq_empty.2 hr])
    exact ⟨0, MemLp.zero, fun i ↦ by simp [h0, coef], fun x hx ↦ (hx rfl).elim⟩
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
  have hzero : ∫ x, U x * v x ∂μ = 0 := by
    refine integral_mul_eq_zero_of_far hcomp hc hprop hΦ hL huL hU hvL hUc
      (σ := ρ - r) ?_ fun x y hx hy ↦ ?_
    · have h2 : c / L ≤ 2 * c / L := div_le_div_of_nonneg_right (by linarith) hL.le
      linarith
    · have h1 := dist_lt_of_normalizedIndicator_ne_zero hx
      have h2 : y ∈ Bᶜ := Set.mem_of_indicator_ne_zero hy
      rw [Set.mem_compl_iff, hB, Metric.mem_ball', not_lt] at h2
      have h3 := dist_triangle z x y
      linarith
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

omit [OpensMeasurableSpace M] in
/-- If the coefficients of `w` of frequency at most `Λ` have square sum at most `B Λ^p`, the
function with coefficients `Φ(freq i / L) ⟨w, φ_i⟩` has square norm at most `C B L^p`, with `C`
depending only on the localizer and on `p`. -/
theorem IsComplete.exists_integral_sq_le (hcomp : S.IsComplete) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ)
    (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L B : ℝ), 1 ≤ L → ∀ (w X : M → ℝ), MemLp X 2 μ →
      (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef w i) →
      (∀ Λ : ℝ, 1 ≤ Λ → ∀ F : Finset S.ι, (∀ i ∈ F, S.freq i ≤ Λ) →
        ∑ i ∈ F, S.coef w i ^ 2 ≤ B * Λ ^ p) →
      ∫ x, X x ^ 2 ∂μ ≤ C * B * L ^ p := by
  obtain ⟨C₁, hC₁, hsw⟩ := exists_sum_weight_le p
  obtain ⟨A, hA, hΦb⟩ := hΦ.decay (p + 2)
  refine ⟨C₁ * A ^ 2, mul_pos hC₁ (pow_pos hA _), fun L B hL w X hX hXc hw ↦ ?_⟩
  have hW : ∀ t : ℝ, 0 ≤ t → Φ t ^ 2 ≤ A ^ 2 / (1 + t) ^ (p + 2) := by
    intro t ht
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
    (fun i ↦ sq_nonneg _) (sq_nonneg _) hw hW L hL 0 le_rfl F fun i _ ↦ by
      rw [zero_mul]; exact S.freq_nonneg i
  rw [add_zero, div_one] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
  rw [hXc, mul_pow]

/-- A weighted Cauchy–Schwarz inequality for sums: if `∑ a² ≤ P α²` and `∑ b² ≤ P`, then
`∑ |a b| ≤ P α`. -/
private theorem tsum_abs_mul_le {ι : Type*} {a b : ι → ℝ} {P α A B : ℝ} (hα : 0 < α)
    (ha : HasSum (fun i ↦ a i ^ 2) A) (hb : HasSum (fun i ↦ b i ^ 2) B)
    (hab : Summable fun i ↦ |a i * b i|) (hA : A ≤ P * α ^ 2) (hB : B ≤ P) :
    ∑' i, |a i * b i| ≤ P * α := by
  have h3 : ∑' i, |a i * b i| ≤ (A / α + α * B) / 2 := by
    refine hasSum_le (fun i ↦ ?_) hab.hasSum (((ha.div_const α).add (hb.mul_left α)).div_const 2)
    have h4 : 0 ≤ (|a i| - α * |b i|) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
    have h5 : (|a i| - α * |b i|) ^ 2 / α
        = a i ^ 2 / α + α * b i ^ 2 - 2 * (|a i| * |b i|) := by
      rw [← sq_abs (a i), ← sq_abs (b i)]
      field_simp
      ring
    rw [abs_mul]
    linarith
  refine h3.trans ?_
  have h6 : A / α ≤ P * α := by
    rw [div_le_iff₀ hα]
    linarith [show P * α * α = P * α ^ 2 by ring]
  have h7 := mul_le_mul_of_nonneg_left hB hα.le
  linarith [mul_comm P α]

/-- If `G` is the cosine transform of `g` and `X`, `Y` are supported near `z` and `w`, the sum
`∑ G(freq i / L) ⟨X, φ_i⟩ ⟨Y, φ_i⟩` only sees the times `T ≤ |t|`, where `c T / L` is at most the
distance of the supports. -/
theorem IsComplete.abs_tsum_le_of_hasPropagation (hcomp : S.IsComplete) {c : ℝ} (hc : 0 < c)
    (hprop : S.HasPropagation c) {g G : ℝ → ℝ} (hg : Integrable g)
    (hG : ∀ x, G x = ∫ t, g t * Real.cos (t * x)) {L : ℝ} (hL : 0 < L) {z w : M} {X Y : M → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {ρ₁ ρ₂ : ℝ} (hXs : ∀ x, X x ≠ 0 → dist z x < ρ₁)
    (hYs : ∀ y, Y y ≠ 0 → dist w y < ρ₂) {P α : ℝ} (hα : 0 ≤ α)
    (hXn : ∫ x, X x ^ 2 ∂μ ≤ P * α ^ 2) (hYn : ∫ x, Y x ^ 2 ∂μ ≤ P) {T : ℝ}
    (hT : c * T / L ≤ dist z w - ρ₁ - ρ₂) :
    |∑' i, G (S.freq i / L) * (S.coef X i * S.coef Y i)|
      ≤ P * α * ∫ t in {t | T ≤ |t|}, |g t| := by
  rcases hα.eq_or_lt with rfl | hα
  · -- then `X` vanishes almost everywhere
    have hX0 (i : S.ι) : S.coef X i = 0 := by
      have h1 := (hcomp X hX).summable.le_tsum i fun _ _ ↦ sq_nonneg _
      rw [(hcomp X hX).tsum_eq] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (h1.trans (hXn.trans_eq (by ring))) (sq_nonneg _))
    simp [hX0]
  set p : S.ι → ℝ := fun i ↦ S.coef X i * S.coef Y i with hp
  have hps : Summable fun i ↦ |p i| := (hcomp.hasSum_mul hX hY).summable.abs
  have hsum : ∑' i, |p i| ≤ P * α :=
    tsum_abs_mul_le hα (hcomp X hX) (hcomp Y hY) hps hXn hYn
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
