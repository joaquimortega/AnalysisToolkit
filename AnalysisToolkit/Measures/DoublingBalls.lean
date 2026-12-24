/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import AnalysisToolkit.Measures.DoublingIntegrals
public import AnalysisToolkit.Measures.LocallyDoubling

/-!
# Globally doubling measures: comparison of balls

Facts on a doubling measure `μ` with constant `D` on a pseudometric space, in the sense of Tau
Ceti's `TauCeti.IsDoubling μ D`: `μ (ball x (2 r)) ≤ D μ (ball x r)`. The constants are explicit and
depend only on `D`.

## Main results

* `isDoubling_iff_forall_pos`: it is enough to ask for the inequality for `r > 0`. In this form the
  surface measure of the sphere `𝕊^d`, `d ≥ 1`, is doubling
  (`exists_sphereMeasure_ball_two_mul_le`).
* `measure_ball_le_pow_of_doubling_of_dist`: balls with different centres and radii.
* `measure_ball_le_pow_dist_of_doubling`: balls of the same radius.
* `lintegral_one_add_dist_div_pow_le`: the integral of the kernel `(1 + dist u v / s) ^ (-m)`.

Iterated doubling with one centre is Tau Ceti's `TauCeti.IsDoubling.measure_ball_two_pow_mul_le`.
For locally doubling measures see `AnalysisToolkit.Measures.LocallyDoubling`.

**Provenance.** `FeketeSphere/Sphere/{Doubling, LocalBound}.lean` of MR2726443 (same author,
Apache-2.0).
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- A measure is doubling if the doubling inequality holds for every ball of positive radius. -/
theorem isDoubling_iff_forall_pos :
    IsDoubling μ D ↔ ∀ (x : X) (r : ℝ), 0 < r → μ (ball x (2 * r)) ≤ D * μ (ball x r) := by
  rw [TauCeti.isDoubling_iff]
  refine ⟨fun h x r _ ↦ h x r, fun h x r ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  · exact h x r hr

/-- Iterated doubling for balls with different centres:
`μ (ball y s) ≤ D ^ k μ (ball x t)` if `dist x y + s ≤ 2 ^ k t`. -/
theorem measure_ball_le_pow_of_doubling_of_dist (h : IsDoubling μ D) {x y : X} {s t : ℝ} (k : ℕ)
    (hst : dist x y + s ≤ 2 ^ k * t) : μ (ball y s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by
  refine (measure_mono (ball_subset_ball' ?_)).trans (h.measure_ball_two_pow_mul_le x t k)
  rw [dist_comm]; linarith

/-- **Comparison of balls of the same radius** for a doubling measure with constant `D ≤ 2 ^ m`:
`μ (ball x s) ≤ 2 ^ m (1 + dist x y / s) ^ m μ (ball y s)`. -/
theorem measure_ball_le_pow_dist_of_doubling (h : IsDoubling μ D) {m : ℕ} (hm : D ≤ 2 ^ m)
    (x y : X) {s : ℝ} (hs : 0 < s) :
    μ (ball x s) ≤ 2 ^ m * ENNReal.ofReal ((1 + dist x y / s) ^ m) * μ (ball y s) := by
  set t := dist x y / s with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ 1 + t) one_lt_two
  have hxy : dist y x + s ≤ 2 ^ (n + 1) * s := by
    have e : dist y x = t * s := by rw [ht, div_mul_cancel₀ _ hs.ne', dist_comm]
    rw [e]
    nlinarith
  have hm' : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hm
  have hD : (D : ℝ) ^ (n + 1) ≤ 2 ^ m * (1 + t) ^ m := by
    calc (D : ℝ) ^ (n + 1) ≤ ((2 : ℝ) ^ m) ^ (n + 1) := by gcongr
      _ = (2 ^ (n + 1)) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * (1 + t)) ^ m := by
        rw [pow_succ']
        gcongr
      _ = 2 ^ m * (1 + t) ^ m := mul_pow _ _ _
  refine (measure_ball_le_pow_of_doubling_of_dist h (n + 1) hxy).trans ?_
  gcongr
  have := ENNReal.ofReal_le_ofReal hD
  rwa [ENNReal.ofReal_pow D.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat] at this

/-- **The integral of the polynomial kernel** `(1 + dist u v / s) ^ (-m)` against an s-finite
doubling measure with constant `D` is at most `(1 + 2 D) μ (ball v s)`, if `2 D ≤ 2 ^ m`. -/
theorem lintegral_one_add_dist_div_pow_le [SFinite μ] [OpensMeasurableSpace X]
    (h : IsDoubling μ D) {m : ℕ} (hm : 2 * D ≤ 2 ^ m) (v : X) {s : ℝ} (hs : 0 < s) :
    ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) ∂μ ≤ (1 + 2 * D) * μ (ball v s) := by
  have hq : 2 * (D : ℝ≥0∞) ≤ 2 ^ (m : ℝ) := by
    rw [ENNReal.rpow_natCast]
    exact_mod_cast hm
  have hint := lintegral_one_add_dist_div_rpow_le μ v (ρ := s) (m := m)
    (B := μ (ball v s)) (q := D) hs (Nat.cast_nonneg _) hq fun k ↦ by
      rw [mul_comm (μ (ball v s))]
      exact h.measure_ball_two_pow_mul_le v s k
  have hpt : ∀ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) =
      ENNReal.ofReal ((1 + dist v u / s) ^ (-(m : ℝ))) := by
    intro u
    have h1 : 0 ≤ 1 + dist u v / s := by positivity
    rw [dist_comm v u, Real.rpow_neg h1, Real.rpow_natCast]
  simp only [hpt]
  refine hint.trans_eq ?_
  rw [mul_comm]

end AnalysisToolkit
