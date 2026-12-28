/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.MassRadius

/-!
# Integrals against doubling measures

## Main results

* `exists_setLIntegral_log_div_dist_le`: `∫_{B(x,R)} log (R / d(x,y)) dμ(y) ≤ K μ(B(x,R))`
  [M. Christ, *On the ∂̄ equation in weighted L² norms in ℂ¹*, J. Geom. Anal. 1 (1991), Lemma 2.3];
  `integrableOn_log_dist`: `log d(x,·)` is integrable on balls.
* `lintegral_one_add_dist_div_rpow_le`: `∫ (1 + d(z,w)/ρ)^{-m} dν(w)` for a measure whose balls of
  radius `2^k ρ` grow at most like `q^k`, with `2q ≤ 2^m`;
  `exists_lintegral_one_add_dist_div_massRadius_le`: the case `ρ = ρ(z)` and `μ` doubling.
* `exists_setLIntegral_massRadius_div_max_pow_le`:
  `∫_{B(w,R₁)} (ρ(z) / max(d(z,w), δρ(w)))^m dμ(z)` is bounded uniformly in `w`, for `m` large and
  `μ` locally doubling.

**Provenance.** `OrtegaCerdaMultipliers/Doubling/{Abstract, Quant}.lean` of MR1949832 and
`MarcoMassanedaOrtega/Integrals.lean` of MR2006561 (same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AnalysisToolkit

/-! ### Logarithmic integrability -/

/-- Dyadic bound of the logarithm. -/
private theorem ofReal_log_le_tsum_indicator {X : Type*} [MetricSpace X] (x y : X) {R : ℝ}
    (hR : 0 < R) :
    ENNReal.ofReal (Real.log (R / dist x y)) ≤
      ∑' k : ℕ, (ball x (R / 2 ^ k)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) y := by
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with hd | hd
  · simp [← hd]
  rcases le_or_gt R (dist x y) with hdR | _
  · rw [ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hd).2 hdR))]
    exact zero_le
  set L := Real.logb 2 (R / dist x y) with hL
  set n := ⌈L⌉₊
  have hmem : ∀ k < n, y ∈ ball x (R / 2 ^ k) := fun k hk ↦ by
    have h2 : (2 : ℝ) ^ k < R / dist x y := by
      calc (2 : ℝ) ^ k = 2 ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ < 2 ^ L := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_ceil.1 hk)
        _ = R / dist x y := Real.rpow_logb two_pos (by norm_num) (by positivity)
    rw [lt_div_iff₀ hd] at h2
    rw [mem_ball, dist_comm, lt_div_iff₀ (by positivity)]
    linarith
  calc ENNReal.ofReal (Real.log (R / dist x y)) = ENNReal.ofReal (L * Real.log 2) := by
        rw [hL, Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    _ ≤ ENNReal.ofReal (n * Real.log 2) := by
        gcongr
        exact Nat.le_ceil L
    _ = ∑ k ∈ Finset.range n,
          (ball x (R / 2 ^ k)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) y := by
        rw [Finset.sum_congr rfl (fun k hk ↦ indicator_of_mem (hmem k (Finset.mem_range.1 hk)) _),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := sum_le_tsum _

variable {X : Type*} [MetricSpace X] [BallGeometry X] [MeasurableSpace X] [OpensMeasurableSpace X]

variable (X) in
/-- **Christ's lemma**: `∫_{B(x,R)} log (R / d(x,y)) dμ(y) ≤ K μ(B(x,R))`, with `K` depending only
on the doubling constant. -/
theorem exists_setLIntegral_log_div_dist_le (C : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (μ : Measure X) (R : ℝ),
      (∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      ∀ x : X,
        ∫⁻ y in ball x R, ENNReal.ofReal (Real.log (R / dist x y)) ∂μ ≤ K * μ (ball x R) := by
  set D : ℝ≥0 := max C 1
  have hD1 : 1 ≤ D := le_max_right _ _
  set q : ℝ≥0∞ := 1 + ((D : ℝ≥0∞) ^ 3)⁻¹ with hqdef
  have hq : 1 < q := ENNReal.lt_add_right ENNReal.one_ne_top
    (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqt : q ≠ ∞ := by
    have : (D : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hD1).ne'
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (pow_ne_zero _ this)⟩
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)
  have hfin : c * (1 - q⁻¹)⁻¹ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 hq)).ne')
  refine ⟨(c * (1 - q⁻¹)⁻¹).toNNReal, fun μ R hC x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hD : ∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ D * μ (ball x r) := fun x r hr ↦
    (hC x r hr).trans (by gcongr; exact le_max_left _ _)
  have hstep : ∀ k : ℕ, μ (ball x (R / 2 ^ k)) ≤ q⁻¹ ^ k * μ (ball x R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := measure_ball_reverse_doubling hD x (t := R / 2 ^ (k + 1))
        (div_le_self hR.le (one_le_pow₀ one_le_two))
      rw [show 2 * (R / 2 ^ (k + 1)) = R / 2 ^ k by rw [pow_succ]; field_simp, ← hqdef] at h
      calc μ (ball x (R / 2 ^ (k + 1))) ≤ q⁻¹ * μ (ball x (R / 2 ^ k)) :=
            (ENNReal.mul_le_iff_le_inv hq0 hqt).1 h
        _ ≤ q⁻¹ * (q⁻¹ ^ k * μ (ball x R)) := by gcongr
        _ = q⁻¹ ^ (k + 1) * μ (ball x R) := by ring
  calc ∫⁻ y in ball x R, ENNReal.ofReal (Real.log (R / dist x y)) ∂μ
      ≤ ∫⁻ y, ∑' k : ℕ, (ball x (R / 2 ^ k)).indicator (fun _ ↦ c) y ∂μ :=
        (setLIntegral_le_lintegral _ _).trans
          (lintegral_mono fun y ↦ ofReal_log_le_tsum_indicator x y hR)
    _ = ∑' k : ℕ, c * μ (ball x (R / 2 ^ k)) := by
        rw [lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_ball).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_indicator_const measurableSet_ball _
    _ ≤ ∑' k : ℕ, c * (q⁻¹ ^ k * μ (ball x R)) := by gcongr with k; exact hstep k
    _ = c * (1 - q⁻¹)⁻¹ * μ (ball x R) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_assoc]

/-- `y ↦ log (dist x y)` is integrable on balls for a locally finite, locally doubling measure. -/
theorem integrableOn_log_dist {μ : Measure X} [IsUnifLocDoublingMeasure μ]
    [IsLocallyFiniteMeasure μ] (x : X) (R : ℝ) :
    IntegrableOn (fun y ↦ Real.log (dist x y)) (ball x R) μ := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 hR]
    exact integrableOn_empty
  obtain ⟨C, _, hC⟩ := exists_measure_ball_two_mul_le μ (2 * R)
  obtain ⟨K, hK⟩ := exists_setLIntegral_log_div_dist_le X C
  have hmeas : Measurable fun y ↦ Real.log (dist x y) :=
    Real.measurable_log.comp (continuous_const.dist continuous_id).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hpt : ∀ y ∈ ball x R, ‖Real.log (dist x y)‖ₑ ≤
      ENNReal.ofReal (Real.log (R / dist x y)) + ENNReal.ofReal |Real.log R| := by
    intro y hy
    rw [mem_ball, dist_comm] at hy
    rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with hd | hd
    · simp [← hd]
    have hlog : 0 ≤ Real.log (R / dist x y) := Real.log_nonneg ((one_le_div hd).2 hy.le)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add hlog (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.log_div hR.ne' hd.ne'] at hlog ⊢
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log R)], by linarith [le_abs_self (Real.log R)]⟩
  calc ∫⁻ y in ball x R, ‖Real.log (dist x y)‖ₑ ∂μ
      ≤ ∫⁻ y in ball x R, (ENNReal.ofReal (Real.log (R / dist x y)) +
          ENNReal.ofReal |Real.log R|) ∂μ := setLIntegral_mono' measurableSet_ball hpt
    _ = ∫⁻ y in ball x R, ENNReal.ofReal (Real.log (R / dist x y)) ∂μ +
          ENNReal.ofReal |Real.log R| * μ (ball x R) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ K * μ (ball x R) + ENNReal.ofReal |Real.log R| * μ (ball x R) := by
        gcongr
        exact hK μ R hC x
    _ < ∞ := ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
            (IsUnifLocDoublingMeasure.measure_ball_lt_top x R),
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (IsUnifLocDoublingMeasure.measure_ball_lt_top x R)⟩

/-! ### Kernels with polynomial decay -/

/-- **Polynomial kernels**: if `ν(B(z, 2^k ρ)) ≤ B q^k` for all `k` and `2q ≤ 2^m`, then
`∫ (1 + d(z,w)/ρ)^{-m} dν(w) ≤ B (1 + 2q)`. -/
theorem lintegral_one_add_dist_div_rpow_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) (z : Y) {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m)
    {B q : ℝ≥0∞} (hq : 2 * q ≤ 2 ^ m) (hν : ∀ k : ℕ, ν (ball z (2 ^ k * ρ)) ≤ B * q ^ k) :
    ∫⁻ w, ENNReal.ofReal ((1 + dist z w / ρ) ^ (-m)) ∂ν ≤ B * (1 + 2 * q) := by
  set t : ℝ≥0∞ := (2 ^ m)⁻¹
  have htq : q * t ≤ 2⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm, ← mul_assoc, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
  have hpt : ∀ w, ENNReal.ofReal ((1 + dist z w / ρ) ^ (-m)) ≤
      (ball z ρ).indicator (fun _ ↦ 1) w +
        ∑' j : ℕ, (ball z (2 ^ (j + 1) * ρ)).indicator (fun _ ↦ t ^ j) w := by
    intro w
    have h0 : 0 ≤ dist z w / ρ := by positivity
    rcases lt_or_ge (dist w z) ρ with h | h
    · refine le_add_right ?_
      rw [indicator_of_mem (mem_ball.2 h)]
      exact ENNReal.ofReal_le_one.2
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    have h1 : 1 ≤ dist z w / ρ := by rwa [one_le_div hρ, dist_comm]
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 one_lt_two
    refine le_add_left (le_trans ?_ (le_tsum (fun _ ↦ _) j))
    have hw : w ∈ ball z (2 ^ (j + 1) * ρ) := by
      rwa [mem_ball, dist_comm, ← div_lt_iff₀ hρ]
    have e : t ^ j = ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-m)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_natCast, Real.rpow_neg zero_le_two, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [indicator_of_mem hw, e]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
  have hmeas : ∀ (s : ℝ) (c : ℝ≥0∞), Measurable ((ball z s).indicator fun _ ↦ c) :=
    fun _ _ ↦ measurable_const.indicator measurableSet_ball
  calc ∫⁻ w, ENNReal.ofReal ((1 + dist z w / ρ) ^ (-m)) ∂ν
      ≤ ∫⁻ w, ((ball z ρ).indicator (fun _ ↦ 1) w +
          ∑' j : ℕ, (ball z (2 ^ (j + 1) * ρ)).indicator (fun _ ↦ t ^ j) w) ∂ν :=
        lintegral_mono hpt
    _ = ν (ball z ρ) + ∑' j : ℕ, t ^ j * ν (ball z (2 ^ (j + 1) * ρ)) := by
        rw [lintegral_add_left (hmeas _ _), lintegral_tsum fun _ ↦ (hmeas _ _).aemeasurable,
          lintegral_indicator_const measurableSet_ball, one_mul]
        exact congrArg _ (tsum_congr fun j ↦ lintegral_indicator_const measurableSet_ball _)
    _ ≤ B + ∑' j : ℕ, B * q * 2⁻¹ ^ j := by
        refine add_le_add ?_ (tsum_le_tsum fun j ↦ ?_)
        · simpa using hν 0
        calc t ^ j * ν (ball z (2 ^ (j + 1) * ρ)) ≤ t ^ j * (B * q ^ (j + 1)) := by
              gcongr
              exact hν _
          _ = B * q * (q * t) ^ j := by ring
          _ ≤ B * q * 2⁻¹ ^ j := by gcongr
    _ = B * (1 + 2 * q) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        ring

omit [BallGeometry X] in
/-- `∫ (1 + d(z,w)/ρ(z))^{-m} dμ(w)` is bounded for `μ` globally doubling and `m` large, uniformly
in `z` and `μ`. -/
theorem exists_lintegral_one_add_dist_div_massRadius_le (C : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ (μ : Measure X),
      (∀ x : X, ∀ r : ℝ, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      ∀ z : X, 0 < massRadius μ z →
        ∫⁻ w, ENNReal.ofReal ((1 + dist z w / massRadius μ z) ^ (-m)) ∂μ ≤ 1 + 2 * C := by
  set D : ℝ≥0 := max C 1
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast le_max_right C 1
  have hlog : 0 ≤ Real.logb 2 D := Real.logb_nonneg one_lt_two hD1
  refine ⟨Real.logb 2 D + 1, by linarith, fun m hm μ hD z hz ↦ ?_⟩
  have hDm : 2 * (D : ℝ) ≤ 2 ^ m := by
    calc 2 * (D : ℝ) = 2 ^ (Real.logb 2 D + 1) := by
          rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by linarith),
            Real.rpow_one, mul_comm]
      _ ≤ 2 ^ m := Real.rpow_le_rpow_of_exponent_le one_le_two hm
  have hq : 2 * (C : ℝ≥0∞) ≤ 2 ^ m := by
    refine le_trans (mul_le_mul_right (ENNReal.coe_le_coe.2 (le_max_left C 1)) 2) ?_
    have := ENNReal.ofReal_le_ofReal hDm
    rwa [ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_rpow_of_pos two_pos,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat] at this
  have h := lintegral_one_add_dist_div_rpow_le μ z (B := 1) (q := C) hz (by linarith) hq
    fun k ↦ ?_
  · rwa [one_mul] at h
  rw [one_mul]
  refine le_trans ?_ (mul_le_of_le_one_right' (measure_ball_massRadius_le_one μ z))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (hD z _).trans (mul_le_mul_right ih _)

/-! ### The kernel `(ρ(z) / d(z,w))^m` -/

/-- The integrand is bounded by a constant on `B(w, ρ(w))` plus a geometric series of indicators of
the balls `B(w, min (2^(n+1) ρ(w)) R)`. -/
private theorem massRadius_div_pow_le_tsum {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {A θ δ R : ℝ} (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hδ : 0 < δ) (m : ℕ) {w z : Y}
    (hρw : 0 < massRadius μ w) (hz : dist z w < R)
    (hdecay : ∀ n : ℕ, 2 ^ n * massRadius μ w ≤ dist z w →
      massRadius μ z / dist z w ≤ A * θ ^ n) :
    ENNReal.ofReal ((massRadius μ z / max (dist z w) (δ * massRadius μ w)) ^ m) ≤
      (ball w (massRadius μ w)).indicator (fun _ ↦ ENNReal.ofReal ((1 / δ + 1) ^ m)) z +
        ∑' n : ℕ, (ball w (min (2 ^ (n + 1) * massRadius μ w) R)).indicator
          (fun _ ↦ ENNReal.ofReal (A ^ m) * ENNReal.ofReal (θ ^ m) ^ n) z := by
  set ρw := massRadius μ w
  have hρz : 0 ≤ massRadius μ z := massRadius_nonneg μ z
  have hmax : 0 < max (dist z w) (δ * ρw) := lt_max_of_lt_right (by positivity)
  rcases lt_or_ge (dist z w) ρw with hdw | hdw
  · refine le_add_right ?_
    rw [indicator_of_mem (mem_ball.2 hdw)]
    have hratio : massRadius μ z / max (dist z w) (δ * ρw) ≤ 1 / δ + 1 := by
      rw [div_le_iff₀ hmax]
      have h1 : ρw ≤ 1 / δ * max (dist z w) (δ * ρw) := by
        rw [one_div_mul_eq_div, le_div_iff₀' hδ]
        exact le_max_right _ _
      linarith [massRadius_le_add_dist μ z w, le_max_left (dist z w) (δ * ρw)]
    gcongr
  have hd : 0 < dist z w := hρw.trans_le hdw
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hρw).2 hdw) one_lt_two
  rw [le_div_iff₀ hρw] at hn1
  rw [div_lt_iff₀ hρw] at hn2
  refine le_add_left (le_trans ?_ (le_tsum (fun _ ↦ _) n))
  rw [indicator_of_mem (show z ∈ ball w (min (2 ^ (n + 1) * ρw) R) from lt_min hn2 hz),
    ← ENNReal.ofReal_pow (pow_nonneg hθ m), ← ENNReal.ofReal_mul (pow_nonneg hA m),
    ← pow_mul, mul_comm m n, pow_mul, ← mul_pow]
  gcongr
  exact (div_le_div_of_nonneg_left hρz hd (le_max_left _ _)).trans (hdecay n hn1)

/-- The geometric decay of `ρ(z) / d(z,w)` on the dyadic annuli around `w`. -/
private theorem massRadius_div_dist_le_pow {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {A α : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) {w z : Y} (hρw : 0 < massRadius μ w)
    (hdec : massRadius μ w ≤ dist w z →
      massRadius μ z / dist w z ≤ A * (massRadius μ w / dist w z) ^ α)
    (n : ℕ) (hn : 2 ^ n * massRadius μ w ≤ dist z w) :
    massRadius μ z / dist z w ≤ A * ((2 : ℝ) ^ (-α)) ^ n := by
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hle : massRadius μ w ≤ dist w z := by
    rw [dist_comm]; exact (le_mul_of_one_le_left hρw.le h2n).trans hn
  have h := hdec hle
  rw [dist_comm w z] at h
  have hd : 0 < dist z w := by rw [dist_comm]; exact hρw.trans_le hle
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hA)
  have hv : massRadius μ w / dist z w ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rwa [div_le_iff₀ hd, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  calc (massRadius μ w / dist z w) ^ α ≤ (((2 : ℝ) ^ n)⁻¹) ^ α := by gcongr
    _ = ((2 : ℝ) ^ (-α)) ^ n := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_pow_comm zero_le_two, ← inv_pow,
        ← Real.rpow_neg zero_le_two]

/-- The integral of a function bounded by a constant on a ball of mass `≤ 1` plus a geometric
series of indicators of balls of geometrically growing mass. -/
private theorem setLIntegral_le_of_le_tsum_indicator {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} {S : Set Y}
    (hS : MeasurableSet S) {f : Y → ℝ≥0∞} {w : Y} {a c e D : ℝ≥0∞} {ρ : ℝ} {r : ℕ → ℝ}
    (hpt : ∀ z ∈ S, f z ≤ (ball w ρ).indicator (fun _ ↦ a) z +
      ∑' n : ℕ, (ball w (r n)).indicator (fun _ ↦ c * e ^ n) z)
    (h0 : μ (ball w ρ) ≤ 1) (hr : ∀ n : ℕ, μ (ball w (r n)) ≤ D ^ (n + 1)) :
    ∫⁻ z in S, f z ∂μ ≤ a + c * D * (1 - e * D)⁻¹ := by
  have hmeas : ∀ (s : ℝ) (k : ℝ≥0∞), Measurable ((ball w s).indicator fun _ ↦ k) :=
    fun _ _ ↦ measurable_const.indicator measurableSet_ball
  calc ∫⁻ z in S, f z ∂μ
      ≤ ∫⁻ z, ((ball w ρ).indicator (fun _ ↦ a) z +
          ∑' n : ℕ, (ball w (r n)).indicator (fun _ ↦ c * e ^ n) z) ∂μ :=
        (setLIntegral_mono' hS hpt).trans (setLIntegral_le_lintegral _ _)
    _ = a * μ (ball w ρ) + ∑' n : ℕ, c * e ^ n * μ (ball w (r n)) := by
        rw [lintegral_add_left (hmeas _ _), lintegral_tsum fun _ ↦ (hmeas _ _).aemeasurable,
          lintegral_indicator_const measurableSet_ball]
        exact congrArg _ (tsum_congr fun n ↦ lintegral_indicator_const measurableSet_ball _)
    _ ≤ a + ∑' n : ℕ, c * D * (e * D) ^ n := by
        refine add_le_add (mul_le_of_le_one_right' h0) (tsum_le_tsum fun n ↦ ?_)
        calc c * e ^ n * μ (ball w (r n)) ≤ c * e ^ n * D ^ (n + 1) := by gcongr; exact hr n
          _ = c * D * (e * D) ^ n := by ring
    _ = a + c * D * (1 - e * D)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- High powers of `θ < 1` beat a given constant. -/
private theorem exists_forall_pow_mul_lt_one {θ D : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hD : 0 < D) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → θ ^ m * D < 1 := by
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hD) hθ1
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have h1 : θ ^ m < D⁻¹ := (pow_le_pow_of_le_one hθ hθ1.le hm).trans_lt hm₀
  have h2 := mul_lt_mul_of_pos_right h1 hD
  rwa [inv_mul_cancel₀ hD.ne'] at h2

/-- The integral over `B(w,R)`, where `R` bounds `ρ`. -/
private theorem exists_setLIntegral_massRadius_div_max_pow_le_aux [BorelSpace X] (C : ℝ≥0) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ, 0 < δ → ∃ K : ℝ≥0, ∀ (μ : Measure X)
      [IsLocallyFiniteMeasure μ] (R : ℝ),
      (∀ x : X, ∀ r ≤ 6 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      (∀ x : X, 1 ≤ μ (ball x R)) → ∀ w : X,
        ∫⁻ z in ball w R,
          ENNReal.ofReal ((massRadius μ z / max (dist z w) (δ * massRadius μ w)) ^ m) ∂μ ≤ K := by
  set D : ℝ≥0 := max C 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : (0 : ℝ) < D := by exact_mod_cast zero_lt_one.trans_le hD1
  obtain ⟨A, α, hA, hα, -, hdec⟩ := exists_massRadius_div_dist_le (X := X) C
  set θ : ℝ := 2 ^ (-α)
  have hθ : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  obtain ⟨m₀, hm₀⟩ := exists_forall_pow_mul_lt_one hθ.le hθ1 hD0
  refine ⟨m₀, fun m hm δ hδ ↦ ?_⟩
  have hθm : θ ^ m * D < 1 := hm₀ m hm
  set q : ℝ≥0∞ := ENNReal.ofReal (θ ^ m) * D with hqdef
  have hq : q < 1 := by
    rw [hqdef, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_one.2 hθm
  set a : ℝ≥0∞ := ENNReal.ofReal ((1 / δ + 1) ^ m)
  set b : ℝ≥0∞ := ENNReal.ofReal (A ^ m) * D with hbdef
  have hfin : a + b * (1 - q)⁻¹ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hq).ne')⟩
  refine ⟨(a + b * (1 - q)⁻¹).toNNReal, fun μ _ R hC hmass w ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  have hR : 0 < R := by
    by_contra h
    simpa [ball_eq_empty.2 (not_lt.1 h)] using hmass w
  have hD : ∀ x : X, ∀ r ≤ 6 * R, μ (ball x (2 * r)) ≤ D * μ (ball x r) := fun x r hr ↦
    (hC x r hr).trans (by gcongr; exact le_max_left _ _)
  have : IsUnifLocDoublingMeasure μ :=
    isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (by positivity : 0 < 6 * R) hD
  have hne : ∀ x : X, ∃ s, 1 ≤ μ (ball x s) := fun x ↦ ⟨R, hmass x⟩
  set ρw := massRadius μ w
  have hρw : 0 < ρw := massRadius_pos (hne w)
  have hpt : ∀ z ∈ ball w R,
      ENNReal.ofReal ((massRadius μ z / max (dist z w) (δ * ρw)) ^ m) ≤
        (ball w ρw).indicator (fun _ ↦ a) z +
          ∑' n : ℕ, (ball w (min (2 ^ (n + 1) * ρw) R)).indicator
            (fun _ ↦ ENNReal.ofReal (A ^ m) * ENNReal.ofReal (θ ^ m) ^ n) z := by
    intro z hz
    rw [mem_ball] at hz
    exact massRadius_div_pow_le_tsum hA.le hθ.le hδ m hρw hz fun n hn ↦
      massRadius_div_dist_le_pow hA.le hα.le hρw
        (fun h ↦ hdec μ R hC w z (hne w) (hne z) h (by rw [dist_comm]; exact hz.le)) n hn
  have hmassle : ∀ n : ℕ,
      μ (ball w (min (2 ^ (n + 1) * ρw) R)) ≤ (D : ℝ≥0∞) ^ (n + 1) := fun n ↦
    (measure_ball_le_pow (R := 6 * R) hD w (t := ρw) (n + 1) (min_le_left _ _)
      ((min_le_right _ _).trans (by linarith))).trans
      (mul_le_of_le_one_right' (measure_ball_massRadius_le_one μ w))
  refine (setLIntegral_le_of_le_tsum_indicator (D := D) measurableSet_ball hpt
    (measure_ball_massRadius_le_one μ w) hmassle).trans_eq ?_
  rw [hbdef, hqdef]

/-- Far from `w`, the truncated kernel centred at `w` is at most the one centred at a point `y`
of a covering of radius `R ≥ ρ(y)`. -/
private theorem ofReal_massRadius_div_max_pow_le_of_mem {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] {μ : Measure Y} {R δ : ℝ} {w y z : Y} (hρy : massRadius μ y ≤ R)
    (hρy0 : 0 < massRadius μ y) (hzw : R ≤ dist z w) (hzy : dist z y < R) (m : ℕ) :
    ENNReal.ofReal ((massRadius μ z / max (dist z w) (δ * massRadius μ w)) ^ m) ≤
      ENNReal.ofReal ((massRadius μ z / max (dist z y) (1 * massRadius μ y)) ^ m) := by
  have hM2 : max (dist z y) (1 * massRadius μ y) ≤ max (dist z w) (δ * massRadius μ w) :=
    (max_le hzy.le (by rwa [one_mul])).trans (hzw.trans (le_max_left _ _))
  have h0 := massRadius_nonneg μ z
  have hpos : 0 < max (dist z y) (1 * massRadius μ y) := lt_max_of_lt_right (by rwa [one_mul])
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (div_nonneg h0 (le_max_of_le_left dist_nonneg))
    (div_le_div_of_nonneg_left h0 hpos hM2) m)

/-- **The kernel `(ρ(z)/d(z,w))^m`**, truncated at `d(z,w) = δρ(w)`: for `m` large its integral over
`B(w,R₁)` is bounded uniformly in `w`. Here `R` is a radius such that all balls of radius `R` have
mass `≥ 1`, and `m₀` depends only on the doubling constant. -/
theorem exists_setLIntegral_massRadius_div_max_pow_le [BorelSpace X] (C : ℝ≥0) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ R R₁ : ℝ, 0 < δ → ∃ K : ℝ≥0, ∀ (μ : Measure X)
      [IsLocallyFiniteMeasure μ],
      (∀ x : X, ∀ r ≤ 6 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      (∀ x : X, 1 ≤ μ (ball x R)) → ∀ w : X,
        ∫⁻ z in ball w R₁,
          ENNReal.ofReal ((massRadius μ z / max (dist z w) (δ * massRadius μ w)) ^ m) ∂μ ≤ K := by
  obtain ⟨m₀, hfine⟩ := exists_setLIntegral_massRadius_div_max_pow_le_aux (X := X) C
  refine ⟨m₀, fun m hm δ R R₁ hδ ↦ ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun μ _ _ hmass w ↦ ?_⟩
    simpa [ball_eq_empty.2 hR] using hmass w
  obtain ⟨K₁, h₁⟩ := hfine m hm δ hδ
  obtain ⟨K₂, h₂⟩ := hfine m hm 1 one_pos
  obtain ⟨N, hN⟩ := BallGeometry.covering (X := X) R₁ R hR
  refine ⟨K₁ + N * K₂, fun μ _ hC hmass w ↦ ?_⟩
  obtain ⟨s, hs, hcov⟩ := hN w
  set f : X → X → ℝ → ℝ≥0∞ := fun y z c ↦
    ENNReal.ofReal ((massRadius μ z / max (dist z y) (c * massRadius μ y)) ^ m)
  have hf : ∀ (y : X) (c : ℝ), Measurable fun z ↦ f y z c := fun y c ↦
    ENNReal.measurable_ofReal.comp (((continuous_massRadius μ).measurable.div
      ((continuous_id.dist continuous_const).measurable.max measurable_const)).pow_const _)
  have hpt : ∀ z ∈ ball w R₁,
      f w z δ ≤ (ball w R).indicator (f w · δ) z + ∑ y ∈ s, (ball y R).indicator (f y · 1) z := by
    intro z hz
    by_cases hz1 : z ∈ ball w R
    · rw [indicator_of_mem hz1]
      exact le_self_add
    rw [mem_ball, not_lt] at hz1
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
    refine le_add_left (le_trans ?_ (Finset.single_le_sum
      (f := fun y ↦ (ball y R).indicator (f y · 1) z) (fun _ _ ↦ zero_le) hy))
    rw [indicator_of_mem hzy]
    have : IsUnifLocDoublingMeasure μ :=
      isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (by positivity : 0 < 6 * R) hC
    exact ofReal_massRadius_div_max_pow_le_of_mem (massRadius_le (hmass y))
      (massRadius_pos ⟨R, hmass y⟩) hz1 (mem_ball.1 hzy) m
  calc ∫⁻ z in ball w R₁, f w z δ ∂μ
      ≤ ∫⁻ z, ((ball w R).indicator (f w · δ) z + ∑ y ∈ s, (ball y R).indicator (f y · 1) z) ∂μ :=
        (setLIntegral_mono' measurableSet_ball hpt).trans (setLIntegral_le_lintegral _ _)
    _ = ∫⁻ z in ball w R, f w z δ ∂μ + ∑ y ∈ s, ∫⁻ z in ball y R, f y z 1 ∂μ := by
        rw [lintegral_add_left ((hf w δ).indicator measurableSet_ball),
          lintegral_finsetSum _ fun y _ ↦ (hf y 1).indicator measurableSet_ball,
          lintegral_indicator measurableSet_ball]
        exact congrArg _ (Finset.sum_congr rfl fun y _ ↦
          lintegral_indicator measurableSet_ball _)
    _ ≤ K₁ + ∑ _y ∈ s, (K₂ : ℝ≥0∞) := by
        gcongr with y
        · exact h₁ μ R hC hmass w
        · exact h₂ μ R hC hmass y
    _ ≤ ((K₁ + N * K₂ : ℝ≥0) : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        gcongr

end AnalysisToolkit
