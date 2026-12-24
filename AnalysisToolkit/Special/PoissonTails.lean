/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Tails of the Poisson distribution and the incomplete Gamma integral

`poissonCDF x n = e^{-x} ∑_{k ≤ n} x^k / k!` is the probability that a Poisson variable of mean `x`
is at most `n`. As a function of `x` it is the normalized incomplete Gamma integral
`∫_x^∞ t^n e^{-t} dt / n!`.

## Main definitions

* `AnalysisToolkit.poissonCDF x n`: the sum above, for every real `x` (a probability for `x ≥ 0`).

## Main results

* `poissonCDF_mono`, `antitoneOn_poissonCDF`, `hasDerivAt_poissonCDF`: monotonicity in `n` and `x`.
* Chernoff bounds: `poissonCDF_le_pow_mul_exp`, `poissonCDF_le_exp` (lower tail, `n ≤ x`);
  `one_sub_poissonCDF_le_pow_mul_exp`, `one_sub_poissonCDF_le_exp`,
  `one_sub_poissonCDF_le_exp_sq_sqrt` (upper tail, `x ≤ n + 1`).
* `integral_Ioi_pow_mul_exp_neg_div_factorial`: the relation with the incomplete Gamma integral.
* `poissonMeasure_real_Iic`, `cdf_map_poissonMeasure`, `gammaMeasure_real_Ioi`: the relation with
  Mathlib's distributions.

**Provenance.** `CountingStatistics/GinibreEdge/Poisson.lean`, `GinibreEdge/Variance.lean`
(the incomplete Gamma integral), `Ginibre/TruncExp.lean` and `Printed.lean` (tail of the
exponential series) of MR5032577 (same author, Apache-2.0). The index `j` is now `n`, the
incomplete Gamma integral is stated in the variable `t`, and the relations with Mathlib's measures
are new.
-/

@[expose] public noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology Nat NNReal

namespace AnalysisToolkit

/-- The Poisson distribution function `e^{-x} ∑_{k ≤ n} x^k / k!`, the probability that a Poisson
variable of mean `x ≥ 0` is at most `n`. -/
def poissonCDF (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x) * ∑ k ∈ range (n + 1), x ^ k / k !

variable {x : ℝ} {n : ℕ}

/-! ## Elementary properties -/

/-- The probability of the value `0` is `e^{-x}`. -/
@[simp]
theorem poissonCDF_zero_right (x : ℝ) : poissonCDF x 0 = Real.exp (-x) := by
  simp [poissonCDF]

/-- A Poisson variable of mean `0` vanishes. -/
@[simp]
theorem poissonCDF_zero_left (n : ℕ) : poissonCDF 0 n = 1 := by
  simp [poissonCDF, sum_range_succ']

/-- `poissonCDF x (n + 1) = poissonCDF x n + e^{-x} x^{n+1} / (n+1)!`. -/
theorem poissonCDF_succ (x : ℝ) (n : ℕ) :
    poissonCDF x (n + 1) = poissonCDF x n + Real.exp (-x) * x ^ (n + 1) / (n + 1)! := by
  rw [poissonCDF, sum_range_succ, mul_add, mul_div_assoc, poissonCDF]

/-- The distribution function is nonnegative for `x ≥ 0`. -/
theorem poissonCDF_nonneg (hx : 0 ≤ x) (n : ℕ) : 0 ≤ poissonCDF x n :=
  mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ by positivity)

/-- The distribution function is positive for `x ≥ 0`. -/
theorem poissonCDF_pos (hx : 0 ≤ x) (n : ℕ) : 0 < poissonCDF x n := by
  refine mul_pos (Real.exp_pos _) (sum_pos' (fun _ _ ↦ by positivity) ⟨0, ?_, ?_⟩)
  · exact mem_range.2 n.succ_pos
  · simp

/-- The distribution function is at most `1` for `x ≥ 0`. -/
theorem poissonCDF_le_one (hx : 0 ≤ x) (n : ℕ) : poissonCDF x n ≤ 1 := by
  calc poissonCDF x n ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The distribution function is strictly increasing in `n` for `x > 0`. -/
theorem poissonCDF_strictMono (hx : 0 < x) : StrictMono (poissonCDF x) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [poissonCDF_succ]
    exact lt_add_of_pos_right _ (by positivity)

/-- The distribution function is increasing in `n` for `x ≥ 0`. -/
theorem poissonCDF_mono (hx : 0 ≤ x) : Monotone (poissonCDF x) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [poissonCDF_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- The distribution function is smaller than `1` for `x > 0`. -/
theorem poissonCDF_lt_one (hx : 0 < x) (n : ℕ) : poissonCDF x n < 1 :=
  (poissonCDF_strictMono hx n.lt_succ_self).trans_le (poissonCDF_le_one hx.le _)

/-- `poissonCDF x n → 1` as `n → ∞`, for every real `x`. -/
theorem tendsto_poissonCDF_atTop (x : ℝ) : Tendsto (poissonCDF x) atTop (𝓝 1) := by
  have h : HasSum (fun k ↦ x ^ k / (k ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 := (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp (-x))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1

/-- `poissonCDF x n → 0` as `x → ∞`. -/
theorem tendsto_poissonCDF_nhds_zero (n : ℕ) :
    Tendsto (fun x ↦ poissonCDF x n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ ∑ k ∈ range (n + 1), x ^ k * Real.exp (-x) / k !) atTop
      (𝓝 (∑ k ∈ range (n + 1), 0 / (k ! : ℝ))) :=
    tendsto_finsetSum _ fun k _ ↦ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const _
  simp only [zero_div, sum_const_zero] at h
  refine h.congr fun x ↦ ?_
  rw [poissonCDF, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- The derivative of `poissonCDF x n` in `x` is `-e^{-x} x^n / n!`. -/
theorem hasDerivAt_poissonCDF (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s ↦ poissonCDF s n) (-(Real.exp (-x) * x ^ n / n !)) x := by
  induction n with
  | zero => simpa using (hasDerivAt_neg x).exp
  | succ n ih =>
    have h1 := ((hasDerivAt_neg x).exp.mul (hasDerivAt_pow (n + 1) x)).div_const
      (((n + 1)! : ℕ) : ℝ)
    simp only [poissonCDF_succ]
    refine (ih.add h1).congr_deriv ?_
    have : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The distribution function is continuous in the mean. -/
@[fun_prop]
theorem continuous_poissonCDF (n : ℕ) : Continuous fun x ↦ poissonCDF x n :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_poissonCDF n x).continuousAt

/-- The distribution function is decreasing in `x ≥ 0`. -/
theorem antitoneOn_poissonCDF (n : ℕ) : AntitoneOn (fun x ↦ poissonCDF x n) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuous_poissonCDF n).continuousOn
    (fun x _ ↦ (hasDerivAt_poissonCDF n x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_poissonCDF n x).deriv, neg_nonpos]
  positivity

/-! ## Chernoff bounds -/

/-- `v² / 2 ≤ (1 - v) log (1 - v) + v` for `0 ≤ v ≤ 1`. -/
private theorem sq_div_two_le_one_sub_mul_log_add {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    v ^ 2 / 2 ≤ (1 - v) * Real.log (1 - v) + v := by
  set k : ℝ → ℝ := fun v ↦ (1 - v) * Real.log (1 - v) + v - v ^ 2 / 2 with hk
  have hc : ContinuousOn k (Icc 0 1) := by
    have h := Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id : Continuous fun v : ℝ ↦ 1 - v)
    exact ((h.add continuous_id).sub (continuous_pow 2 |>.div_const 2)).continuousOn
  have hd : ∀ v ∈ interior (Icc (0 : ℝ) 1), HasDerivAt k (-Real.log (1 - v) - v) v := by
    intro v hv
    rw [interior_Icc] at hv
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub 1
    have hne : (1 - v : ℝ) ≠ 0 := by linarith [hv.2]
    have h2 := (h1.mul (h1.log hne)).add (hasDerivAt_id v)
      |>.sub ((hasDerivAt_pow 2 v).div_const 2)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn k (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc
      (fun v hv ↦ (hd v hv).differentiableAt.differentiableWithinAt) fun v hv ↦ ?_
    rw [(hd v hv).deriv]
    rw [interior_Icc] at hv
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - v by linarith [hv.2])
    linarith
  have h := hmono (left_mem_Icc.2 zero_le_one) ⟨h0, h1⟩ h0
  simp only [hk] at h
  norm_num at h
  linarith

/-- `v + v² / 2 ≤ -log (1 - v)` for `0 ≤ v < 1`. -/
private theorem add_sq_div_two_le_neg_log_one_sub {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    v + v ^ 2 / 2 ≤ -Real.log (1 - v) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := v)
    (by rw [abs_lt]; constructor <;> linarith)
  have := sum_le_hasSum (range 2) (fun i _ ↦ by positivity) hs
  norm_num [sum_range_succ] at this
  linarith

/-- Tail of the exponential series: `e^x - ∑_{k<m} x^k/k! ≤ (x/y)^m e^y` for `0 ≤ x ≤ y`. -/
private theorem exp_sub_sum_range_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (m : ℕ) :
    Real.exp x - ∑ k ∈ range m, x ^ k / k ! ≤ (x / y) ^ m * Real.exp y := by
  have hsum : ∀ x : ℝ, HasSum (fun k ↦ x ^ k / (k ! : ℝ)) (Real.exp x) := fun x ↦ by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 := (hasSum_nat_add_iff' m).2 (hsum x)
  have h2 := ((hasSum_nat_add_iff' m).2 (hsum y)).mul_left ((x / y) ^ m)
  have hxy' : 0 ≤ x / y := div_nonneg hx hy.le
  have hle := hasSum_le (fun k ↦ ?_) h1 h2
  · have h3 : 0 ≤ ∑ i ∈ range m, y ^ i / (i ! : ℝ) := sum_nonneg fun i _ ↦ by positivity
    nlinarith [mul_nonneg (pow_nonneg hxy' m) h3]
  · have hpow : x ^ (k + m) ≤ (x / y) ^ m * y ^ (k + m) := by
      rw [div_pow, pow_add y k m, pow_add x k m]
      have : x ^ k ≤ y ^ k := pow_le_pow_left₀ hx hxy k
      calc x ^ k * x ^ m ≤ y ^ k * x ^ m := by gcongr
        _ = x ^ m / y ^ m * (y ^ k * y ^ m) := by field_simp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hpow (by positivity)

/-- **Chernoff bound for the lower tail**: `poissonCDF x n ≤ (x/n)^n e^{n-x}` for `n ≤ x`. For
`n = 0` this is the equality `poissonCDF x 0 = e^{-x}`. -/
theorem poissonCDF_le_pow_mul_exp (hn : (n : ℝ) ≤ x) :
    poissonCDF x n ≤ (x / n) ^ n * Real.exp (n - x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  set q : ℝ := x / n with hqdef
  have hq : 1 ≤ q := (one_le_div hnpos).2 hn
  have hxn : x = q * n := by rw [hqdef]; field_simp
  have h1 : ∑ k ∈ range (n + 1), x ^ k / k ! ≤ q ^ n * Real.exp n := by
    calc ∑ k ∈ range (n + 1), x ^ k / (k ! : ℝ)
        ≤ ∑ k ∈ range (n + 1), q ^ n * ((n : ℝ) ^ k / k !) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
          have : x ^ k = q ^ k * (n : ℝ) ^ k := by rw [← mul_pow, ← hxn]
          rw [← mul_div_assoc, this]
          gcongr
      _ = q ^ n * ∑ k ∈ range (n + 1), (n : ℝ) ^ k / k ! := (mul_sum _ _ _).symm
      _ ≤ q ^ n * Real.exp n :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) _)
            (by positivity)
  calc poissonCDF x n ≤ Real.exp (-x) * (q ^ n * Real.exp n) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = q ^ n * Real.exp (n - x) := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Lower tail**: `poissonCDF x n ≤ e^{-(x-n)²/(2x)}` for `n ≤ x`. -/
theorem poissonCDF_le_exp (hn : (n : ℝ) ≤ x) :
    poissonCDF x n ≤ Real.exp (-((x - n) ^ 2 / (2 * x))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [poissonCDF_zero_right, CharP.cast_eq_zero, sub_zero]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hx : 0 ≤ x := by simpa using hn
    rcases hx.eq_or_lt with rfl | hx
    · simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hx : 0 < x := hnpos.trans_le hn
  refine (poissonCDF_le_pow_mul_exp hn).trans ?_
  set w : ℝ := n / x with hw
  have hw0 : 0 < w := div_pos hnpos hx
  have hw1 : w ≤ 1 := (div_le_one hx).2 hn
  have hnw : (n : ℝ) = w * x := by rw [hw]; field_simp
  have hq : x / n = w⁻¹ := by rw [hw, inv_div]
  have key := sq_div_two_le_one_sub_mul_log_add (v := 1 - w) (by linarith) (by linarith)
  rw [sub_sub_cancel] at key
  have e1 : (w⁻¹) ^ n = Real.exp (n * Real.log w⁻¹) := by
    rw [Real.exp_natCast_mul, Real.exp_log (inv_pos.2 hw0)]
  rw [hq, e1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e2 : (x - n) ^ 2 / (2 * x) = x * (1 - w) ^ 2 / 2 := by rw [hnw]; field_simp
  rw [e2, Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left key hx.le]

/-- **Chernoff bound for the upper tail**: `1 - poissonCDF x n ≤ (x/(n+1))^{n+1} e^{n+1-x}` for
`0 ≤ x ≤ n + 1`. -/
theorem one_sub_poissonCDF_le_pow_mul_exp (hx : 0 ≤ x) (hn : x ≤ n + 1) :
    1 - poissonCDF x n ≤ (x / (n + 1)) ^ (n + 1) * Real.exp (n + 1 - x) := by
  have h1 := exp_sub_sum_range_le hx hn (by positivity) (n + 1)
  have h2 : 1 - poissonCDF x n =
      Real.exp (-x) * (Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k !) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, poissonCDF]
  rw [h2, sub_eq_add_neg _ x, Real.exp_add, ← mul_assoc, mul_comm _ (Real.exp (-x))]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **Upper tail**: `1 - poissonCDF x n ≤ e^{-(n+1-x)²/(2(n+1))}` for `0 ≤ x ≤ n + 1`. -/
theorem one_sub_poissonCDF_le_exp (hx : 0 ≤ x) (hn : x ≤ n + 1) :
    1 - poissonCDF x n ≤ Real.exp (-((n + 1 - x) ^ 2 / (2 * (n + 1)))) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.exp_nonneg]
  refine (one_sub_poissonCDF_le_pow_mul_exp hx.le hn).trans ?_
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  set w : ℝ := x / m with hw
  have hw0 : 0 < w := div_pos hx hm0
  have hw1 : w ≤ 1 := (div_le_one hm0).2 hn
  have hxw : x = w * m := by rw [hw]; field_simp
  have key := add_sq_div_two_le_neg_log_one_sub (v := 1 - w) (by linarith) (by linarith)
  rw [sub_sub_cancel] at key
  have e1 : w ^ (n + 1) = Real.exp (m * Real.log w) := by
    rw [show m = ((n + 1 : ℕ) : ℝ) by rw [hm]; push_cast; ring, Real.exp_natCast_mul,
      Real.exp_log hw0]
  rw [e1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e2 : (m - x) ^ 2 / (2 * m) = m * (1 - w) ^ 2 / 2 := by rw [hxw]; field_simp
  rw [e2, hxw]
  nlinarith [mul_le_mul_of_nonneg_left key hm0.le]

/-- **Upper tail, square root form**: `1 - poissonCDF x n ≤ e^{-(√(n+1) - √x)²}` for
`0 ≤ x ≤ n + 1`. It
is better than `one_sub_poissonCDF_le_exp` for `x` small compared with `n`. -/
theorem one_sub_poissonCDF_le_exp_sq_sqrt (hx : 0 ≤ x) (hn : x ≤ n + 1) :
    1 - poissonCDF x n ≤ Real.exp (-(√(n + 1) - √x) ^ 2) := by
  refine (one_sub_poissonCDF_le_pow_mul_exp hx hn).trans ?_
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  set s : ℝ := √x / √m with hs
  have hs0 : 0 ≤ s := by positivity
  have hsx : √x = s * √m := by
    rw [hs, div_mul_cancel₀ _ (Real.sqrt_pos.2 hm0).ne']
  have hxs : x = m * s ^ 2 := by
    rw [hs, div_pow, Real.sq_sqrt hx, Real.sq_sqrt hm0.le]
    field_simp
  have hpow : (x / m) ^ (n + 1) ≤ Real.exp (2 * m * (s - 1)) := by
    have h1 : s ≤ Real.exp (s - 1) := by linarith [Real.add_one_le_exp (s - 1)]
    calc (x / m) ^ (n + 1) = s ^ (2 * (n + 1)) := by
          rw [pow_mul]
          congr 1
          rw [hxs]
          field_simp
      _ ≤ Real.exp (s - 1) ^ (2 * (n + 1)) := pow_le_pow_left₀ hs0 h1 _
      _ = Real.exp (2 * m * (s - 1)) := by
          rw [← Real.exp_natCast_mul, hm]
          push_cast
          ring_nf
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, hsx]
  congr 1
  have h2 := Real.sq_sqrt hm0.le
  linear_combination (s - 1) ^ 2 * h2 - hxs

/-! ## The incomplete Gamma integral -/

/-- The derivative of `-poissonCDF t n` in `t` is the density `t^n e^{-t} / n!`. -/
private theorem hasDerivAt_neg_poissonCDF (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ -poissonCDF s n) (t ^ n * Real.exp (-t) / n !) t := by
  refine (hasDerivAt_poissonCDF n t).neg.congr_deriv ?_
  rw [neg_neg, mul_comm]

/-- `t^n e^{-t} / n!` is integrable on every half line `(a, ∞)`. -/
theorem integrableOn_Ioi_pow_mul_exp_neg_div_factorial (n : ℕ) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t) / n !) (Ioi a) := by
  have h0 : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t) / n !) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent
      (s := n + 1) (by positivity)).div_const (n ! : ℝ)) (fun t _ ↦ ?_) measurableSet_Ioi
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  refine IntegrableOn.mono_set ?_ (Ioi_subset_Ioc_union_Ioi (b := 0))
  refine IntegrableOn.union ?_ h0
  exact (Continuous.integrableOn_Ioc (by fun_prop))

/-- **The incomplete Gamma integral**: `∫_x^∞ t^n e^{-t} dt / n! = e^{-x} ∑_{k ≤ n} x^k/k!`, for
every real `x`. -/
theorem integral_Ioi_pow_mul_exp_neg_div_factorial (n : ℕ) (x : ℝ) :
    ∫ t in Ioi x, t ^ n * Real.exp (-t) / n ! = poissonCDF x n := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (m := 0)
    (fun t _ ↦ hasDerivAt_neg_poissonCDF n t)
    (integrableOn_Ioi_pow_mul_exp_neg_div_factorial n x)
    (by simpa using (tendsto_poissonCDF_nhds_zero n).neg)
  simpa using h

/-- `∫_a^b t^n e^{-t} dt / n! = poissonCDF a n - poissonCDF b n`. -/
theorem intervalIntegral_pow_mul_exp_neg_div_factorial (n : ℕ) (a b : ℝ) :
    ∫ t in a..b, t ^ n * Real.exp (-t) / n ! = poissonCDF a n - poissonCDF b n := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_neg_poissonCDF n t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-! ## Relation with the distributions of Mathlib -/

/-- `poissonCDF` is the probability of `{0, …, n}` for Mathlib's Poisson measure. -/
theorem poissonMeasure_real_Iic (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real (Set.Iic n) = poissonCDF r n := by
  have h : Set.Iic n = (Finset.range (n + 1) : Set ℕ) := by
    ext k
    simp
  rw [h, ← sum_measureReal_singleton, poissonCDF, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [poissonMeasure_real_singleton, mul_div_assoc]

/-- The cumulative distribution function of Mathlib's Poisson measure, seen on `ℝ`. -/
theorem cdf_map_poissonMeasure (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    cdf ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t = poissonCDF r ⌊t⌋₊ := by
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    ← poissonMeasure_real_Iic]
  congr 1
  ext k
  simp [Nat.le_floor_iff ht]

/-- The tail of the Gamma distribution of shape `n + 1` and rate `1` is the Poisson distribution
function: the `n + 1`-st point of a Poisson process of rate `1` comes after time `x` if and only if
at most `n` points come before. -/
theorem gammaMeasure_real_Ioi (n : ℕ) (hx : 0 ≤ x) :
    (gammaMeasure (n + 1) 1).real (Ioi x) = poissonCDF x n := by
  have hpdf : ∀ t ∈ Ioi x, gammaPDFReal (n + 1) 1 t = t ^ n * Real.exp (-t) / n ! := by
    intro t ht
    rw [gammaPDFReal, ite_eq_left (hx.trans (Set.mem_Ioi.1 ht).le), Real.Gamma_nat_eq_factorial,
      add_sub_cancel_right, Real.rpow_natCast, Real.one_rpow, one_mul]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi x)] fun t : ℝ ↦ t ^ n * Real.exp (-t) / n ! := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have : 0 ≤ t := hx.trans (Set.mem_Ioi.1 ht).le
    positivity
  rw [measureReal_def, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
  have h1 : ∫⁻ t in Ioi x, gammaPDF (n + 1) 1 t =
      ∫⁻ t in Ioi x, ENNReal.ofReal (t ^ n * Real.exp (-t) / n !) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [gammaPDF, hpdf t ht]
  rw [h1, ← integral_eq_lintegral_of_nonneg_ae hnn
    (integrableOn_Ioi_pow_mul_exp_neg_div_factorial n x).aestronglyMeasurable,
    integral_Ioi_pow_mul_exp_neg_div_factorial]

end AnalysisToolkit
