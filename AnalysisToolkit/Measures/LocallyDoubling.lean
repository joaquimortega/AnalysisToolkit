/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.BallGeometry

/-!
# Locally doubling measures

The notion is Mathlib's `IsUnifLocDoublingMeasure` (doubling of closed balls of small radius). In a
space with `BallGeometry` it gives doubling of open balls at all bounded scales.

Quantitative statements take the doubling inequality as a hypothesis with its constant and range,
`∀ x, ∀ r ≤ R, μ (ball x (2 * r)) ≤ C * μ (ball x r)`, so that their constants are uniform in `μ`;
a globally doubling measure (`TauCeti.IsDoubling μ C`) satisfies it for every `R`.

## Main results

* `isUnifLocDoublingMeasure_of_measure_ball_two_mul_le`, `exists_measure_ball_two_mul_le` and
  `isUnifLocDoublingMeasure_iff_exists_measure_ball_two_mul_le`: comparison with doubling
  of open balls of radius `< 1/2`.
* `exists_doublingConstant`: doubling up to one scale gives doubling up to any other scale.
* `measure_ball_le_rpow`, `rpow_le_measure_ball`: upper and lower power bounds.
* `measure_ball_reverse_doubling`: `(1 + C⁻³) μ(B(x,t)) ≤ μ(B(x,2t))`.
* `IsUnifLocDoublingMeasure.measure_sphere_eq_zero`,
  `nullSingletonClass_of_isUnifLocDoublingMeasure`,
  `IsUnifLocDoublingMeasure.{continuous_measure_ball, measure_ball_pos, measure_ball_lt_top}`.
* `exists_radius_lt_measure_ball`: if balls of one radius have mass `≥ 1`, then balls of a large
  radius have large mass.

**Provenance.** `OrtegaCerdaMultipliers/Doubling/{AbstractBase, Abstract, Uniform}.lean` of
MR1949832 and `MarcoMassanedaOrtega/Doubling/Basic.lean` of MR2006561 (same author, Apache-2.0).
The source's predicate `IsLocDoublingM` is replaced by `IsUnifLocDoublingMeasure`; the power bounds
have explicit constants. Tau Ceti's `IsDoubling` (`TauCeti.MeasureTheory.Measure.Doubling`) is
global doubling; the results here ask for less, and the comparison of balls for globally doubling
measures is in `AnalysisToolkit.Measures.DoublingBalls`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisToolkit

/-! ### Comparison with `IsUnifLocDoublingMeasure` -/

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0} {R : ℝ}

/-- Iterated doubling: `μ(B(x,u)) ≤ C^k μ(B(x,t))` if `u ≤ 2^k t` and `u ≤ 2R`. -/
theorem measure_ball_le_pow
    (hD : ∀ x : X, ∀ r ≤ R, μ (ball x (2 * r)) ≤ C * μ (ball x r))
    (x : X) {t u : ℝ} (k : ℕ) (hu : u ≤ 2 ^ k * t) (hu' : u ≤ 2 * R) :
    μ (ball x u) ≤ (C : ℝ≥0∞) ^ k * μ (ball x t) := by
  induction k generalizing u with
  | zero => simpa using measure_mono (ball_subset_ball (by simpa using hu))
  | succ k ih =>
    have h1 := hD x (u / 2) (by linarith)
    rw [mul_div_cancel₀ u two_ne_zero] at h1
    have h2 : u / 2 ≤ 2 ^ k * t := by rw [pow_succ] at hu; linarith
    rcases le_or_gt u 0 with h0 | h0
    · simp [ball_eq_empty.2 h0]
    calc μ (ball x u) ≤ C * μ (ball x (u / 2)) := h1
      _ ≤ C * ((C : ℝ≥0∞) ^ k * μ (ball x t)) := by
          gcongr
          exact ih h2 (by linarith)
      _ = (C : ℝ≥0∞) ^ (k + 1) * μ (ball x t) := by ring

/-- Doubling of open balls of radius `≤ r₀` implies Mathlib's `IsUnifLocDoublingMeasure`. -/
theorem isUnifLocDoublingMeasure_of_measure_ball_two_mul_le {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ x : X, ∀ r ≤ r₀, μ (ball x (2 * r)) ≤ C * μ (ball x r)) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨max C 1 ^ 2, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (half_pos hr₀))]
    with ε (hε : 0 < ε) hε' x
  have hD' : ∀ x : X, ∀ r ≤ r₀, μ (ball x (2 * r)) ≤ (max C 1 : ℝ≥0) * μ (ball x r) :=
    fun x r hr ↦ (hD x r hr).trans (by gcongr; exact le_max_left _ _)
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (3 * ε)) :=
        measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ (max C 1 : ℝ≥0) ^ 2 * μ (ball x (3 * ε / 4)) :=
        measure_ball_le_pow hD' x 2 (by linarith) (by linarith)
    _ ≤ (max C 1 ^ 2 : ℝ≥0) * μ (closedBall x ε) := by
        rw [ENNReal.coe_pow]
        gcongr
        exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))

/-- A uniformly locally doubling measure doubles open balls of small radius. -/
private theorem exists_small_scale (μ : Measure X) [IsUnifLocDoublingMeasure μ] :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∃ r₀ > 0, ∀ x : X, ∀ r ≤ r₀, μ (ball x (2 * r)) ≤ C * μ (ball x r) := by
  refine ⟨_, IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ 4,
    IsUnifLocDoublingMeasure.scalingScaleOf μ 4,
    IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 4, fun x r hr ↦ ?_⟩
  rcases le_or_gt r 0 with h | h
  · simp [ball_eq_empty.2 (show 2 * r ≤ 0 by linarith)]
  have := IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ (K := 4) (x := x)
    (t := 4) (r := r / 2) ⟨by norm_num, le_rfl⟩ (by linarith)
  rw [show 4 * (r / 2) = 2 * r by ring] at this
  have hlt : r / 2 < r := by linarith
  exact (measure_mono ball_subset_closedBall).trans
    (this.trans (mul_le_mul_right (measure_mono (closedBall_subset_ball hlt)) _))

end Pseudo

variable {X : Type*} [MetricSpace X] [BallGeometry X] [MeasurableSpace X] {μ : Measure X}
  {C : ℝ≥0} {R : ℝ}

/-- Chaining balls of radius `δ` along points at mutual distance `≤ δ`. -/
private theorem measure_ball_le_pow_of_dist_le (hC : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ x : X, μ (ball x (2 * δ)) ≤ C * μ (ball x δ)) (n : ℕ) {x y : X}
    (h : dist x y ≤ n * δ) : μ (ball y δ) ≤ (C : ℝ≥0∞) ^ n * μ (ball x δ) := by
  have hstep : ∀ a b : X, dist a b ≤ δ → μ (ball b δ) ≤ C * μ (ball a δ) := fun a b hab ↦
    (measure_mono (ball_subset_ball' (by rw [dist_comm] at hab; linarith))).trans (hD a)
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := dist_le_zero.1 (by simpa using h)
    simp
  | succ n ih =>
    by_cases hxy : dist x y ≤ δ
    · refine (hstep x y hxy).trans ?_
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hC) n.succ_ne_zero
    obtain ⟨m, hm1, hm2⟩ := BallGeometry.exists_between x y δ hδ.le (not_le.1 hxy).le
    calc μ (ball y δ) ≤ (C : ℝ≥0∞) ^ n * μ (ball m δ) :=
          ih (by push_cast at h; linarith)
      _ ≤ (C : ℝ≥0∞) ^ n * (C * μ (ball x δ)) := by gcongr; exact hstep x m hm1
      _ = (C : ℝ≥0∞) ^ (n + 1) * μ (ball x δ) := by ring

variable (X) in
/-- **Change of scale**: doubling up to the scale `r₀` with constant `C` gives doubling up to any
scale `R`, with a constant that does not depend on the measure. -/
theorem exists_doublingConstant (C : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : ℝ) :
    ∃ C' : ℝ≥0, 1 ≤ C' ∧ ∀ μ : Measure X,
      (∀ x : X, ∀ r ≤ r₀, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      ∀ x : X, ∀ r ≤ R, μ (ball x (2 * r)) ≤ C' * μ (ball x r) := by
  obtain ⟨K, hK⟩ := BallGeometry.covering (X := X) (2 * R) r₀ hr₀
  set n : ℕ := ⌈2 * R / r₀ + 1⌉₊
  set D : ℝ≥0 := max C 1
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨max D (K * D ^ n), le_max_of_le_left hD1, fun μ hμ x r hrR ↦ ?_⟩
  have hD : ∀ x : X, ∀ r ≤ r₀, μ (ball x (2 * r)) ≤ D * μ (ball x r) := fun x r hr ↦
    (hμ x r hr).trans (by gcongr; exact le_max_left _ _)
  by_cases h : r ≤ r₀
  · exact (hD x r h).trans (by gcongr; exact le_max_left _ _)
  rw [not_le] at h
  obtain ⟨s, hs, hcov⟩ := hK x
  have hterm : ∀ y ∈ s,
      μ (ball y r₀ ∩ ball x (2 * r)) ≤ (D : ℝ≥0∞) ^ n * μ (ball x r) := by
    intro y _
    rcases (ball y r₀ ∩ ball x (2 * r)).eq_empty_or_nonempty with he | ⟨z, hz1, hz2⟩
    · simp [he]
    have hdist : dist x y ≤ n * r₀ := by
      have h1 : (2 * R / r₀ + 1) * r₀ ≤ n * r₀ := by gcongr; exact Nat.le_ceil _
      rw [add_mul, div_mul_cancel₀ _ hr₀.ne', one_mul] at h1
      rw [mem_ball] at hz1 hz2
      linarith [dist_triangle x z y, dist_comm x z]
    calc μ (ball y r₀ ∩ ball x (2 * r)) ≤ μ (ball y r₀) := measure_mono inter_subset_left
      _ ≤ (D : ℝ≥0∞) ^ n * μ (ball x r₀) :=
          measure_ball_le_pow_of_dist_le hD1 hr₀ (fun y ↦ hD y r₀ le_rfl) n hdist
      _ ≤ (D : ℝ≥0∞) ^ n * μ (ball x r) := by gcongr
  have hsub : ball x (2 * r) ⊆ ⋃ y ∈ s, (ball y r₀ ∩ ball x (2 * r)) := fun z hz ↦ by
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov (ball_subset_ball (by linarith) hz))
    exact mem_iUnion₂.2 ⟨y, hy, hzy, hz⟩
  calc μ (ball x (2 * r)) ≤ ∑ y ∈ s, μ (ball y r₀ ∩ ball x (2 * r)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ s.card * ((D : ℝ≥0∞) ^ n * μ (ball x r)) := by
        rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ K * ((D : ℝ≥0∞) ^ n * μ (ball x r)) := by gcongr
    _ = ((K * D ^ n : ℝ≥0) : ℝ≥0∞) * μ (ball x r) := by push_cast; ring
    _ ≤ (max D (K * D ^ n) : ℝ≥0) * μ (ball x r) := by gcongr; exact le_max_right _ _

variable (μ) in
/-- A uniformly locally doubling measure doubles open balls at all bounded scales. -/
theorem exists_measure_ball_two_mul_le [IsUnifLocDoublingMeasure μ] (R : ℝ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ x : X, ∀ r ≤ R, μ (ball x (2 * r)) ≤ C * μ (ball x r) := by
  obtain ⟨C, _, r₀, hr₀, hD⟩ := exists_small_scale μ
  obtain ⟨C', hC', h⟩ := exists_doublingConstant X C hr₀ R
  exact ⟨C', hC', h μ hD⟩

/-- In a space with `BallGeometry`, `IsUnifLocDoublingMeasure` is doubling of open balls of radius
`< 1/2`, the definition of local doubling at the scale `1`. -/
theorem isUnifLocDoublingMeasure_iff_exists_measure_ball_two_mul_le :
    IsUnifLocDoublingMeasure μ ↔
      ∃ C : ℝ≥0, ∀ x : X, ∀ r : ℝ, 0 < r → 2 * r < 1 → μ (ball x (2 * r)) ≤ C * μ (ball x r) := by
  refine ⟨fun _ ↦ ?_, fun ⟨C, h⟩ ↦ ?_⟩
  · obtain ⟨C, _, h⟩ := exists_measure_ball_two_mul_le (X := X) μ (1 / 2)
    exact ⟨C, fun x r _ hr ↦ h x r (by linarith)⟩
  refine isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (C := C) (r₀ := 1 / 4) (by norm_num)
    fun x r hr ↦ ?_
  rcases le_or_gt r 0 with h0 | h0
  · simp [ball_eq_empty.2 (show 2 * r ≤ 0 by linarith)]
  exact h x r h0 (by linarith)

/-! ### Reverse doubling and power bounds -/

/-- **Reverse doubling**: `(1 + C⁻³) μ(B(x,t)) ≤ μ(B(x,2t))` for `t ≤ R`. -/
theorem measure_ball_reverse_doubling [OpensMeasurableSpace X]
    (hD : ∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) (x : X) {t : ℝ}
    (ht : t ≤ R) : (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (ball x t) ≤ μ (ball x (2 * t)) := by
  rcases le_or_gt t 0 with h0 | h0
  · simp [ball_eq_empty.2 h0]
  rcases lt_or_ge C 1 with hC | hC
  · -- a doubling constant `< 1` forces the balls of radius `≤ 2 R` to be null or of infinite mass
    have h1 := hD x t (by linarith)
    have h2 : μ (ball x t) ≤ μ (ball x (2 * t)) := measure_mono (ball_subset_ball (by linarith))
    rcases eq_or_ne (μ (ball x (2 * t))) ∞ with h3 | h3
    · rw [h3]; exact le_top
    have h4 : μ (ball x (2 * t)) = 0 := by
      by_contra h5
      have h6 : μ (ball x (2 * t)) ≤ C * μ (ball x (2 * t)) := h1.trans (by gcongr)
      have h7 : (C : ℝ≥0∞) * μ (ball x (2 * t)) < 1 * μ (ball x (2 * t)) :=
        ENNReal.mul_lt_mul_left h5 h3 (by exact_mod_cast hC)
      rw [one_mul] at h7
      exact h7.not_ge h6
    rw [h4] at h2 ⊢
    simp [nonpos_iff_eq_zero.1 h2]
  obtain ⟨y, hy⟩ := BallGeometry.exists_dist_eq x (r := 3 * t / 2) (by positivity)
  have h4 : μ (ball x t) ≤ (C : ℝ≥0∞) ^ 3 * μ (ball y (t / 2)) :=
    (measure_mono (ball_subset_ball' (show t + dist x y ≤ 4 * t by linarith))).trans
      (measure_ball_le_pow hD y 3 (by linarith) (by linarith))
  have hdisj : Disjoint (ball x t) (ball y (t / 2)) :=
    ball_disjoint_ball (by rw [hy]; linarith)
  have hsub : ball x t ∪ ball y (t / 2) ⊆ ball x (2 * t) :=
    union_subset (ball_subset_ball (by linarith))
      (ball_subset_ball' (by rw [dist_comm, hy]; linarith))
  calc (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (ball x t)
      = μ (ball x t) + ((C : ℝ≥0∞) ^ 3)⁻¹ * μ (ball x t) := by rw [add_mul, one_mul]
    _ ≤ μ (ball x t) + μ (ball y (t / 2)) := by
        gcongr
        have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hC).ne'
        exact (ENNReal.inv_mul_le_iff (pow_ne_zero _ hC0)
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)).2 h4
    _ = μ (ball x t ∪ ball y (t / 2)) := (measure_union hdisj measurableSet_ball).symm
    _ ≤ μ (ball x (2 * t)) := measure_mono hsub

/-- Iterated reverse doubling: `(1 + C⁻³)^k μ(B(x,t)) ≤ μ(B(x,2^k t))` if `2^k t ≤ 2R`. -/
theorem measure_ball_reverse_doubling_pow [OpensMeasurableSpace X]
    (hD : ∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) (x : X) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) (hk : 2 ^ k * t ≤ 2 * R) :
    (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball x t) ≤ μ (ball x (2 ^ k * t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    have h0 : 0 ≤ 2 ^ k * t := by positivity
    rw [h2] at hk ⊢
    calc (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) ^ (k + 1) * μ (ball x t)
        = (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * ((1 + ((C : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball x t)) := by ring
      _ ≤ (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (ball x (2 ^ k * t)) := by
          gcongr
          exact ih (by linarith)
      _ ≤ μ (ball x (2 * (2 ^ k * t))) := measure_ball_reverse_doubling hD x (by linarith)

private theorem rpow_logb_comm {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    a ^ Real.logb 2 q = q ^ Real.logb 2 a := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hq, Real.logb, Real.logb]
  congr 1
  ring

omit [BallGeometry X] in
/-- **Upper power bound**: `μ(B(x,r)) ≤ C² (r/r')^{log₂ C} μ(B(y,r'))` for `r' ≤ r ≤ R` and
`dist x y ≤ r`. -/
theorem measure_ball_le_rpow (hC : 1 ≤ C)
    (hD : ∀ x : X, ∀ r ≤ R, μ (ball x (2 * r)) ≤ C * μ (ball x r))
    {x y : X} {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) (hr : r ≤ R) (hxy : dist x y ≤ r) :
    μ (ball x r) ≤
      ENNReal.ofReal (C ^ 2 * (r / r') ^ Real.logb 2 C) * μ (ball y r') := by
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hq1 : 1 ≤ r / r' := (one_le_div hr').2 h
  have hq : 0 < r / r' := by linarith
  set L := Real.logb 2 (r / r')
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two hq1
  set k := ⌈L⌉₊
  have hk : 2 * r ≤ 2 ^ (k + 1) * r' := by
    have : r / r' ≤ 2 ^ k := by
      calc r / r' = 2 ^ L := (Real.rpow_logb two_pos (by norm_num) hq).symm
        _ ≤ 2 ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil L)
        _ = 2 ^ k := Real.rpow_natCast 2 k
    rw [div_le_iff₀ hr'] at this
    rw [pow_succ]
    linarith
  have h1 : μ (ball x r) ≤ (C : ℝ≥0∞) ^ (k + 1) * μ (ball y r') :=
    (measure_mono (ball_subset_ball' (show r + dist x y ≤ 2 * r by linarith))).trans
      (measure_ball_le_pow hD y (k + 1) hk (by linarith))
  refine h1.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
    ← rpow_logb_comm (by linarith) hq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (C : ℝ) ^ (k + 1) = (C : ℝ) ^ ((k : ℝ) + 1) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
    _ ≤ (C : ℝ) ^ (2 + L) := Real.rpow_le_rpow_of_exponent_le hC'
        (by linarith [Nat.ceil_lt_add_one hL])
    _ = (C : ℝ) ^ 2 * (C : ℝ) ^ L := by rw [Real.rpow_add (by linarith), Real.rpow_two]

/-- **Lower power bound**: `(C (1 + C⁻³))⁻¹ (r/r')^{log₂ (1 + C⁻³)} μ(B(y,r')) ≤ μ(B(x,r))` for
`r' ≤ r ≤ R` and `dist x y ≤ r`. -/
theorem rpow_le_measure_ball [OpensMeasurableSpace X] (hC : 1 ≤ C)
    (hD : ∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r))
    {x y : X} {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) (hr : r ≤ R) (hxy : dist x y ≤ r) :
    ENNReal.ofReal ((C * (1 + ((C : ℝ) ^ 3)⁻¹))⁻¹ *
      (r / r') ^ Real.logb 2 (1 + ((C : ℝ) ^ 3)⁻¹)) * μ (ball y r') ≤ μ (ball x r) := by
  have hC0 : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC
  set a : ℝ := 1 + ((C : ℝ) ^ 3)⁻¹ with ha
  have ha1 : 1 < a := lt_add_of_pos_right _ (by positivity)
  have hq1 : 1 ≤ r / r' := (one_le_div hr').2 h
  have hq : 0 < r / r' := by linarith
  set L := Real.logb 2 (r / r')
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two hq1
  set k := ⌊L⌋₊
  have hk : 2 ^ k * r' ≤ r := by
    have : (2 : ℝ) ^ k ≤ r / r' := by
      calc (2 : ℝ) ^ k = 2 ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ 2 ^ L := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hL)
        _ = r / r' := Real.rpow_logb two_pos (by norm_num) hq
    rwa [le_div_iff₀ hr'] at this
  have hsub : ball y (2 ^ k * r') ⊆ ball x (2 * r) :=
    ball_subset_ball' (by rw [dist_comm]; linarith)
  have hmain : (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball y r') ≤ C * μ (ball x r) :=
    (measure_ball_reverse_doubling_pow hD y hr'.le k (by linarith)).trans
      ((measure_mono hsub).trans (hD x r (by linarith)))
  have hreal : (C : ℝ) * ((C * a)⁻¹ * (r / r') ^ Real.logb 2 a) ≤ a ^ k := by
    rw [← rpow_logb_comm (by linarith) hq]
    have h1 : a ^ L ≤ a ^ ((k : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le ha1.le (Nat.lt_floor_add_one L).le
    rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_natCast] at h1
    have e : (C : ℝ) * ((C * a)⁻¹ * a ^ L) = a ^ L / a := by field_simp
    rw [e, div_le_iff₀ (by linarith)]
    exact h1
  have hcast : (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) = ENNReal.ofReal a := by
    rw [ha, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hC0.le,
      ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.mul_le_mul_iff_right (a := (C : ℝ≥0∞))
    (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hC).ne') ENNReal.coe_ne_top).1 ?_
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_left ?_ _) hmain
  rw [hcast, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hC0.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### Balls and spheres of a locally doubling measure -/

/-- Balls of a locally finite, locally doubling measure are finite. -/
theorem _root_.IsUnifLocDoublingMeasure.measure_ball_lt_top
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] (x : X) (r : ℝ) : μ (ball x r) < ∞ := by
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨C, _, hD⟩ := exists_measure_ball_two_mul_le μ r
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ε) one_lt_two
  rw [div_lt_iff₀ hε] at hk
  rcases le_or_gt r 0 with h | h
  · simp [ball_eq_empty.2 h]
  exact (measure_ball_le_pow hD x k hk.le (by linarith)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      ((measure_mono hεs).trans_lt hμs))

/-- A nonzero locally doubling measure charges every ball. -/
theorem _root_.IsUnifLocDoublingMeasure.measure_ball_pos
    [IsUnifLocDoublingMeasure μ] (hμ : μ ≠ 0) (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ (ball x r) := by
  refine pos_iff_ne_zero.2 fun h0 ↦ hμ ?_
  rw [← Measure.measure_univ_eq_zero, ← iUnion_ball_nat x]
  refine measure_iUnion_null fun n ↦ ?_
  obtain ⟨C, _, hD⟩ := exists_measure_ball_two_mul_le μ (n : ℝ)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((n : ℝ) / r) one_lt_two
  rw [div_lt_iff₀ hr] at hk
  have := measure_ball_le_pow hD x k hk.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  rwa [h0, mul_zero, nonpos_iff_eq_zero] at this

section Borel

variable [BorelSpace X] [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ]

/-- Spheres are null for a locally finite, locally doubling measure. -/
theorem _root_.IsUnifLocDoublingMeasure.measure_sphere_eq_zero (x : X) (r : ℝ) :
    μ (sphere x r) = 0 :=
  (isPorous_sphere x r).measure_eq_zero

/-- A locally finite, locally doubling measure has no atoms (in a space with `BallGeometry`). -/
theorem nullSingletonClass_of_isUnifLocDoublingMeasure : NullSingletonClass μ :=
  ⟨fun x ↦ by simpa using IsUnifLocDoublingMeasure.measure_sphere_eq_zero (μ := μ) x 0⟩

/-- Open and closed balls have the same measure. -/
theorem _root_.IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball (x : X) (r : ℝ) :
    μ (closedBall x r) = μ (ball x r) := by
  refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
  rw [← ball_union_sphere]
  exact (measure_union_le _ _).trans (by rw [IsUnifLocDoublingMeasure.measure_sphere_eq_zero,
    add_zero])

/-- The measure of a ball depends continuously on its radius. -/
theorem _root_.IsUnifLocDoublingMeasure.continuous_measure_ball (x : X) :
    Continuous fun r : ℝ ↦ μ (ball x r) := by
  refine continuous_iff_continuousAt.2 fun r₀ ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h : ⋃ n : ℕ, ball x (r₀ - 1 / (n + 1)) = ball x r₀ := by
      refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball
        (sub_le_self _ (by positivity))) fun z hz ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hz))
      exact mem_iUnion.2 ⟨n, mem_ball.2 (by linarith)⟩
    have := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun n : ℕ ↦ ball x (r₀ - 1 / (n + 1))) fun n m hnm ↦
        ball_subset_ball (by gcongr)
    rw [h] at this
    obtain ⟨n, hn⟩ := (this.eventually (lt_mem_nhds ha)).exists
    filter_upwards [lt_mem_nhds (show r₀ - 1 / (n + 1) < r₀ from
      sub_lt_self _ (by positivity))] with r hr
    exact hn.trans_le (measure_mono (ball_subset_ball hr.le))
  · have h : ⋂ n : ℕ, ball x (r₀ + 1 / (n + 1)) = closedBall x r₀ := by
      refine subset_antisymm (fun z hz ↦ mem_closedBall.2 (le_of_forall_pos_lt_add fun ε hε ↦ ?_))
        (subset_iInter fun n ↦ closedBall_subset_ball (lt_add_of_pos_right _ (by positivity)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (mem_ball.1 (mem_iInter.1 hz n)).trans (by linarith)
    have := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ ↦ ball x (r₀ + 1 / (n + 1)))
      (fun n ↦ measurableSet_ball.nullMeasurableSet)
      (fun n m hnm ↦ ball_subset_ball (by gcongr))
      ⟨0, (IsUnifLocDoublingMeasure.measure_ball_lt_top _ _).ne⟩
    rw [h, IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball] at this
    obtain ⟨n, hn⟩ := (this.eventually (gt_mem_nhds hb)).exists
    filter_upwards [gt_mem_nhds (show r₀ < r₀ + 1 / (n + 1) from
      lt_add_of_pos_right _ (by positivity))] with r hr
    exact (measure_mono (ball_subset_ball hr.le)).trans_lt hn

end Borel

/-- **Growth**: if all balls of radius `R` have mass `≥ 1`, then balls of a large enough radius
have arbitrarily large mass. No doubling is needed. -/
theorem exists_radius_lt_measure_ball [OpensMeasurableSpace X]
    (hm : ∀ x : X, 1 ≤ μ (ball x R)) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, p < μ (ball x r) := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hp
  set T : ℝ := max R 1
  have hT : 0 < T := lt_max_of_lt_right one_pos
  refine ⟨2 * (k + 1) * T, by positivity, fun x ↦ ?_⟩
  choose y hy using fun i : ℕ ↦ BallGeometry.exists_dist_eq x (r := 2 * i * T) (by positivity)
  have hmono : ∀ i j : ℕ, i < j → 2 * T ≤ dist (y i) (y j) := fun i j hij ↦ by
    have h1 := dist_triangle x (y i) (y j)
    rw [hy, hy] at h1
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint fun i ↦ ball (y i) T := by
    intro i _ j _ hij
    refine ball_disjoint_ball ?_
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hmono i j h]
    · linarith [hmono j i h, dist_comm (y i) (y j)]
  have hsub : ⋃ i ∈ Finset.range k, ball (y i) T ⊆ ball x (2 * (k + 1) * T) := by
    refine iUnion₂_subset fun i hi ↦ ball_subset_ball' ?_
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    rw [dist_comm, hy]
    nlinarith
  calc p < k := hk
    _ = ∑ _i ∈ Finset.range k, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ i ∈ Finset.range k, μ (ball (y i) T) := Finset.sum_le_sum fun i _ ↦
        (hm (y i)).trans (measure_mono (ball_subset_ball (le_max_left _ _)))
    _ = μ (⋃ i ∈ Finset.range k, ball (y i) T) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
    _ ≤ μ (ball x (2 * (k + 1) * T)) := measure_mono hsub

end AnalysisToolkit
