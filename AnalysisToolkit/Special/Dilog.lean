/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.PSeries

/-!
# The dilogarithm

The dilogarithm `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²` of a real variable, defined by its series.

Tau Ceti has the principal polylogarithms `TauCeti.Polylog.polylog : ℤ → ℂ → ℂ`, for instance
`Li₂(1) = π² / 6` in `TauCeti.Polylog.polylog_two_one`. For `|t| ≤ 1` the function here is
`(TauCeti.Polylog.polylog 2 t).re`, by `TauCeti.Polylog.polylog_eq_tsum_of_norm_le_one`
(`TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc`, not compiled in the package store).
For `|t| > 1` the value here is `0`, and Tau Ceti's function is the principal branch of the analytic
continuation.

## Main definitions

* `AnalysisToolkit.dilog`: the dilogarithm, as a real series.

## Main results

* `AnalysisToolkit.summable_dilog`: the series converges for `|t| ≤ 1`.
* `AnalysisToolkit.dilog_of_one_lt_abs`: the value is `0` for `|t| > 1`.
* `AnalysisToolkit.le_dilog`: `t ≤ Li₂(t)` for `t ≤ 1`.
* `AnalysisToolkit.dilog_le_two_mul`: `Li₂(t) ≤ 2 t` for `t ≥ 0`.
* `AnalysisToolkit.dilog_one`: `Li₂(1) = π² / 6`.

**Provenance.** MR3254523, `RandomZeros/LogCovariance.lean` (same author, Apache-2.0).
-/

public section

namespace AnalysisToolkit

/-- The dilogarithm `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²`, as a real series (`0` where it diverges). -/
@[expose] noncomputable def dilog (t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (n + 1) / ((n : ℝ) + 1) ^ 2

/-- The series of the dilogarithm converges for `|t| ≤ 1`. -/
theorem summable_dilog {t : ℝ} (ht : |t| ≤ 1) :
    Summable fun n : ℕ ↦ t ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  refine Summable.of_norm_bounded TauCeti.hasSum_one_div_add_one_sq.summable fun n ↦ ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact pow_le_one₀ (abs_nonneg t) ht

/-- The series of the dilogarithm diverges for `|t| > 1`, so that `dilog t = 0`. -/
theorem dilog_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : dilog t = 0 := by
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  have h1 := h.tendsto_atTop_zero.abs
  have h2 := (Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_const_div_const_pow_of_one_lt 2 ht)
  have h3 := h1.mul h2
  have h4 (n : ℕ) : |t ^ (n + 1) / ((n : ℝ) + 1) ^ 2| *
      (((n + 1 : ℕ) : ℝ) ^ 2 / |t| ^ (n + 1)) = 1 := by
    have : 0 < |t| := zero_lt_one.trans ht
    rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2)]
    push_cast
    field_simp
  simp only [h4, abs_zero, mul_zero] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

/-- `t ≤ Li₂(t)` for `t ≤ 1`. (For `t < -1` the right side is `0`.) -/
theorem le_dilog {t : ℝ} (ht : t ≤ 1) : t ≤ dilog t := by
  rcases lt_or_ge 1 |t| with h | h
  · have : t < 0 := by
      by_contra! h0
      rw [abs_of_nonneg h0] at h
      linarith
    rw [dilog_of_one_lt_abs h]
    exact this.le
  rcases le_or_gt 0 t with h0 | h0
  · have h2 := (summable_dilog h).le_tsum 0 fun n _ ↦ by positivity
    simpa [dilog] using h2
  -- an alternating series with decreasing terms is at most its first term
  have h2 : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * ((-t) ^ (i + 1) / ((i : ℝ) + 1) ^ 2)) Filter.atTop (nhds (-dilog t)) := by
    refine (summable_dilog h).hasSum.neg.tendsto_sum_nat.congr fun n ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_pow t, pow_succ (-1 : ℝ) i, mul_neg_one, neg_mul, neg_div, mul_neg, mul_div_assoc,
      ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h3 : Antitone fun i : ℕ ↦ (-t) ^ (i + 1) / ((i : ℝ) + 1) ^ 2 := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have h4 : -t ≤ 1 := (neg_le_abs t).trans h
    have h5 : (-t) ^ (i + 1 + 1) ≤ (-t) ^ (i + 1) :=
      pow_le_pow_of_le_one (by linarith) h4 (Nat.le_succ _)
    have h6 : 0 ≤ (-t) ^ (i + 1) := pow_nonneg (by linarith) _
    push_cast
    gcongr
    linarith
  simpa using h3.tendsto_le_alternating_series h2 0

/-- `Li₂(t) ≤ 2 t` for `0 ≤ t`. (For `t > 1` the left side is `0`.) -/
theorem dilog_le_two_mul {t : ℝ} (ht : 0 ≤ t) : dilog t ≤ 2 * t := by
  rcases lt_or_ge 1 t with h | h1
  · rw [dilog_of_one_lt_abs (h.trans_le (le_abs_self t))]
    positivity
  have h : dilog t ≤ t * (Real.pi ^ 2 / 6) := by
    refine hasSum_le (fun n ↦ ?_) (summable_dilog ((abs_of_nonneg ht).trans_le h1)).hasSum
      (TauCeti.hasSum_one_div_add_one_sq.mul_left t)
    rw [mul_one_div]
    gcongr
    exact pow_le_of_le_one ht h1 n.succ_ne_zero
  have hπ : Real.pi ^ 2 / 6 ≤ 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  nlinarith

/-- `Li₂(1) = π² / 6`. -/
theorem dilog_one : dilog 1 = Real.pi ^ 2 / 6 := by
  simpa only [dilog, one_pow] using TauCeti.hasSum_one_div_add_one_sq.tsum_eq

end AnalysisToolkit
