/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Jensen's inequality for finitely many zeros

* `sum_log_div_norm_add_le_circleAverage`: if `f` is analytic on a neighbourhood of the closed disc
  `|z - c| ≤ R`, `f c ≠ 0`, and `Z` is a finite set of zeros of `f` in the disc, then
  `∑_{u ∈ Z} log (R / |u - c|) + log |f c|` is at most the mean of `log |f|` on the circle
  `|z - c| = R`. Here `R > 0` and each zero is counted once, whatever its multiplicity.
* `sum_log_div_norm_comp_add_le_circleAverage`: the same for zeros listed by an injective family.
* `circleAverage_abs_im`, `circleAverage_add_mul_abs_im`: the mean of `|Im z|` on a circle centred
  on the real line is `2|R|/π`.

The equality with all the zeros, counted with multiplicity, is Mathlib's
`AnalyticOnNhd.circleAverage_log_norm`.

**Provenance.** `sum_log_add_le_circleAverage` of `DensitiesHarmonicMeasure/Holomorphic.lean`
(MR2277823), `sum_log_div_le_circleAverage` and `circleAverage_abs_im` of
`OrtegaCerdaSeip/Necessity/Density.lean` (MR1682065), and the private `integral_abs_sin` and
`circleAverage_add_mul_abs_im` of `DensitiesHarmonicMeasure/Bernstein.lean` (MR2277823); any centre
and an analytic `f` on the closed disc. Same author, Apache-2.0. Tau Ceti has
`TauCeti.integral_abs_sin_add_two_pi` (`Analysis.SpecialFunctions.Integrals.AbsSin.Basic`), which is
not compiled in the package store, so the integral of `|sin|` is proved here.
-/

public section

open Complex Set MeasureTheory Metric

namespace AnalysisToolkit

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- **Jensen's inequality** for a finite set `Z` of zeros in the disc `|z - c| ≤ R`. -/
theorem sum_log_div_norm_add_le_circleAverage (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖u - c‖ ≤ R) :
    ∑ u ∈ Z, Real.log (R / ‖u - c‖) + Real.log ‖f c‖ ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  rw [← abs_of_pos hR] at hf
  rw [hf.circleAverage_log_norm hc]
  simp only [norm_sub_rev c, ← div_eq_mul_inv]
  set D := MeromorphicOn.divisor f (closedBall c |R|)
  have hmem : ∀ u : ℂ, u ∈ closedBall c |R| ↔ ‖u - c‖ ≤ R := fun u ↦ by
    rw [mem_closedBall_iff_norm, abs_of_pos hR]
  have hlog : ∀ u : ℂ, ‖u - c‖ ≤ R → 0 ≤ Real.log (R / ‖u - c‖) := fun u hu ↦ by
    rcases (norm_nonneg (u - c)).eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_nonneg ((one_le_div h).2 hu)
  have hterm : ∀ u, 0 ≤ (D u : ℝ) * Real.log (R / ‖u - c‖) := fun u ↦ by
    by_cases hu : u ∈ closedBall c |R|
    · exact mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u)
        (hlog u ((hmem u).1 hu))
    · simp [D, hu]
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hsupp : (Function.support fun u ↦ (D u : ℝ) * Real.log (R / ‖u - c‖)) ⊆ hfin.toFinset :=
    fun u hu ↦ hfin.mem_toFinset.2 fun h ↦ hu (by simp [h])
  have hD : ∀ u ∈ Z, 1 ≤ D u := fun u hu ↦
    hf.one_le_divisor_of_eq_zero (convex_closedBall _ _).isPreconnected
      ⟨c, mem_closedBall_self (abs_nonneg R), hc⟩ ((hmem u).2 (hZ u hu).2) (hZ u hu).1
  have hsub : Z ⊆ hfin.toFinset := fun u hu ↦
    hfin.mem_toFinset.2 fun h ↦ absurd (h ▸ hD u hu) (by norm_num)
  gcongr
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hterm u)
  exact le_mul_of_one_le_left (hlog u (hZ u hu).2) (mod_cast hD u hu)

/-- **Jensen's inequality** for zeros `ζ i`, `i ∈ s`, pairwise distinct, in the disc
`|z - c| ≤ R`. -/
theorem sum_log_div_norm_comp_add_le_circleAverage {ι : Type*} {ζ : ι → ℂ} {s : Finset ι}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (hinj : InjOn ζ s)
    (hζ : ∀ i ∈ s, f (ζ i) = 0 ∧ ‖ζ i - c‖ ≤ R) :
    ∑ i ∈ s, Real.log (R / ‖ζ i - c‖) + Real.log ‖f c‖ ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  have h := sum_log_div_norm_add_le_circleAverage hR hf hc (s.image ζ) fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact hζ i hi
  rwa [Finset.sum_image hinj] at h

/-! ## The mean of `|Im z|` -/

/-- The integral of `|sin|` over a period. -/
private theorem integral_abs_sin : ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| = 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ |Real.sin θ|) volume a b := fun a b ↦
    Real.continuous_sin.abs.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) fun θ hθ ↦ ?_, integral_sin]
    · norm_num
    rw [uIcc_of_le Real.pi_nonneg] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| = 2 := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
      (fun θ ↦ |Real.sin θ|) Real.pi
    simp only [Real.sin_add_pi, abs_neg, zero_add] at h
    rw [two_mul, ← h, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _), h1, h2]
  norm_num

/-- The mean of `a + b |Im z|` on a circle centred at a real point. -/
theorem circleAverage_add_mul_abs_im (a b x R : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ a + b * |z.im|) x R = a + b * (2 * |R| / Real.pi) := by
  have h : ∀ θ : ℝ, |(circleMap (x : ℂ) R θ).im| = |R| * |Real.sin θ| := fun θ ↦ by
    simp [circleMap, exp_ofReal_mul_I_im, abs_mul]
  rw [Real.circleAverage_def]
  simp only [h, smul_eq_mul]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((Real.continuous_sin.abs.const_mul |R|).const_mul b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_abs_sin, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- The mean of `|Im z|` on a circle of radius `R` centred at a real point is `2|R|/π`. -/
theorem circleAverage_abs_im (x R : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ |z.im|) x R = 2 * |R| / Real.pi := by
  simpa using circleAverage_add_mul_abs_im 0 1 x R

end AnalysisToolkit
