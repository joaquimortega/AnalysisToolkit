/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The dilogarithm

The dilogarithm `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²` of a real variable.  Tau Ceti has the formal power
series (`TauCeti.rationalPolylogSeries 2`, module
`TauCeti.RingTheory.PowerSeries.Polylog`) and no function.

## Main definitions

* `AnalysisToolkit.dilog`: the dilogarithm, as a real series.

## Main results

* `AnalysisToolkit.summable_dilog`: the series converges for `|t| ≤ 1`.
* `AnalysisToolkit.le_dilog`, `AnalysisToolkit.dilog_le_two_mul`: `t ≤ Li₂(t) ≤ 2 t` on `[0, 1]`.
* `AnalysisToolkit.dilog_one`: `Li₂(1) = π² / 6`.

**Provenance.** MR3254523, `RandomZeros/LogCovariance.lean` (same author, Apache-2.0).
-/

public section

namespace AnalysisToolkit

/-- The dilogarithm `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²`, as a real series (`0` where it diverges). -/
@[expose] noncomputable def dilog (t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (n + 1) / ((n : ℝ) + 1) ^ 2

/-- `∑_{n ≥ 1} 1 / n² = π² / 6`, with the summation index shifted. -/
private theorem hasSum_inv_add_one_sq :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using h

/-- The series of the dilogarithm converges for `|t| ≤ 1`. -/
theorem summable_dilog {t : ℝ} (ht : |t| ≤ 1) :
    Summable fun n : ℕ ↦ t ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  refine Summable.of_norm_bounded hasSum_inv_add_one_sq.summable fun n ↦ ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact pow_le_one₀ (abs_nonneg t) ht

/-- `t ≤ Li₂(t)` for `0 ≤ t ≤ 1`. -/
theorem le_dilog {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ dilog t := by
  have h := (summable_dilog ((abs_of_nonneg h0).trans_le h1)).le_tsum 0 fun n _ ↦ by positivity
  simpa [dilog] using h

/-- `Li₂(t) ≤ 2 t` for `0 ≤ t ≤ 1`. -/
theorem dilog_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : dilog t ≤ 2 * t := by
  have h : dilog t ≤ t * (Real.pi ^ 2 / 6) := by
    refine hasSum_le (fun n ↦ ?_) (summable_dilog ((abs_of_nonneg h0).trans_le h1)).hasSum
      (hasSum_inv_add_one_sq.mul_left t)
    rw [mul_one_div]
    gcongr
    exact pow_le_of_le_one h0 h1 n.succ_ne_zero
  have hπ : Real.pi ^ 2 / 6 ≤ 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  nlinarith

/-- `Li₂(1) = π² / 6`. -/
theorem dilog_one : dilog 1 = Real.pi ^ 2 / 6 := by
  simpa only [dilog, one_pow] using hasSum_inv_add_one_sq.tsum_eq

end AnalysisToolkit
