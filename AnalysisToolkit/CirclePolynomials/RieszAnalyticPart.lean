/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.JensenFormula
public import AnalysisToolkit.CirclePolynomials.Basic
public import AnalysisToolkit.CirclePolynomials.RieszRealPart

/-!
# The analytic part of a trigonometric polynomial in `L^p`, `1 < p ≤ 2`

A trigonometric polynomial is `z ^ (-m) Q(z)` on the unit circle, with `Q` a polynomial, and its
analytic part (the frequencies `≥ 0`) is `Q /ₘ X ^ m`. It is bounded in `L^p` of the circle,
uniformly in `m` and `Q`.

## Main results

* `exists_circleAverage_norm_eval_divByMonic_rpow_le_of_le_two`.

## Implementation notes

The analytic part is expressed through two holomorphic polynomials whose real parts are `Re` and
`-Im` of `z ^ (-m) Q(z)`, to which `circleAverage_norm_eval_rpow_le_re` applies.

**Provenance.** `MarcinkiewiczZygmund/Riesz.lean` of MR2312468 (same author, Apache-2.0), with
`Real.circleAverage` in the statement.
-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {p : ℝ}

/-- `∫₀^{2π} |f(e^{iθ})|^p dθ`, the form of the integral used in the proofs of this file. -/
private noncomputable def circlePow (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖f (Circle.exp θ)‖ ^ p

private theorem circleAverage_eq_circlePow (p : ℝ) (f : ℂ → ℂ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 = (2 * π)⁻¹ * circlePow p f := by
  rw [circleAverage_zero_one_eq_integral_circleExp, smul_eq_mul, circlePow]

private theorem intervalIntegrable_norm_eval_rpow {p : ℝ} (hp : 0 ≤ p) (q : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ ‖q.eval (Circle.exp θ : ℂ)‖ ^ p) volume a b :=
  ((continuous_eval_circleExp q).norm.rpow_const fun _ ↦ Or.inr hp).intervalIntegrable _ _

private theorem circlePow_le_circlePow_re (hp : 1 < p) (hp2 : p ≤ 2) (F : ℂ[X])
    (hF : (F.eval 0).im = 0) :
    circlePow p (F.eval ·) ≤ 2 / (p - 1) * circlePow p (fun z ↦ ((F.eval z).re : ℂ)) := by
  have h := circleAverage_norm_eval_rpow_le_re hp hp2 F hF
  have h' := circleAverage_eq_circlePow p (fun z ↦ ((F.eval z).re : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs] at h'
  rw [h', circleAverage_eq_circlePow p (F.eval ·), mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem two_pi_mul_norm_eval_zero_rpow_le (hp : 0 ≤ p) (F : ℂ[X]) :
    2 * π * ‖F.eval 0‖ ^ p ≤ circlePow p (F.eval ·) := by
  have h : ‖F.eval 0‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖F.eval z‖ ^ p) 0 1 :=
    AnalyticOnNhd.norm_rpow_le_circleAverage (f := fun z ↦ F.eval z)
      ((F.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)) hp
  rwa [circleAverage_eq_circlePow p (F.eval ·), le_inv_mul_iff₀ Real.two_pi_pos] at h

/-- `((a + b + c + d) / 2) ^ p` is at most `2 ^ p` times the sum of the `p`-th powers. -/
private theorem rpow_half_sum_four_le (hp : 0 ≤ p) {x a b c d : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : x ≤ (a + b + c + d) / 2) :
    x ^ p ≤ 2 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h' : x ≤ 2 * max (max a b) (max c d) := by
    have h1 := le_max_left (max a b) (max c d)
    have h2 := le_max_right (max a b) (max c d)
    linarith [le_max_left a b, le_max_right a b, le_max_left c d, le_max_right c d]
  have hm : max (max a b) (max c d) ^ p ≤ a ^ p + b ^ p + c ^ p + d ^ p := by
    have ha' := Real.rpow_nonneg ha p
    have hb' := Real.rpow_nonneg hb p
    have hc' := Real.rpow_nonneg hc p
    have hd' := Real.rpow_nonneg hd p
    rcases max_choice (max a b) (max c d) with e | e <;> rw [e]
    · rcases max_choice a b with e' | e' <;> rw [e'] <;> linarith
    · rcases max_choice c d with e' | e' <;> rw [e'] <;> linarith
  have hm0 : 0 ≤ max (max a b) (max c d) := ha.trans ((le_max_left _ _).trans (le_max_left _ _))
  calc x ^ p ≤ (2 * max (max a b) (max c d)) ^ p := Real.rpow_le_rpow hx h' hp
    _ = 2 ^ p * max (max a b) (max c d) ^ p := Real.mul_rpow zero_le_two hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- For a polynomial `L` of degree less than `m` the conjugate of `z ^ (-m) L(z)` on the circle
is a polynomial in `z` without constant term. -/
private theorem exists_eval_eq_conj_div_pow {L : ℂ[X]} {m : ℕ} (hdeg : L.degree < m) :
    ∃ B : ℂ[X], B.eval 0 = 0 ∧
      ∀ z : Circle, B.eval (z : ℂ) = starRingEnd ℂ (L.eval (z : ℂ) / (z : ℂ) ^ m) := by
  set B : ℂ[X] := ∑ j ∈ Finset.range m, monomial (m - j) (starRingEnd ℂ (L.coeff j)) with hB
  refine ⟨B, ?_, fun z ↦ ?_⟩
  · rw [hB, eval_finsetSum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have : m - j ≠ 0 := by have := Finset.mem_range.1 hj; lia
    simp [this]
  have hLs : L.eval (z : ℂ) = ∑ j ∈ Finset.range m, L.coeff j * (z : ℂ) ^ j := by
    rcases eq_or_ne L 0 with h0 | h0
    · simp [h0]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hdeg) _
  have hz : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rw [hB, eval_finsetSum, hLs, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := (Finset.mem_range.1 hj).le
  rw [eval_monomial, map_div₀, map_mul, map_pow, map_pow, hz, inv_pow, inv_pow,
    div_inv_eq_mul, pow_sub₀ _ z.coe_ne_zero hj']
  ring

/-- The analytic part of `z ^ (-m) Q(z)` is a combination of two holomorphic polynomials whose
real parts are the real and imaginary parts of `z ^ (-m) Q(z)`. -/
private theorem exists_re_eq (Q : ℂ[X]) (m : ℕ) :
    ∃ F F' : ℂ[X], (F.eval 0).im = 0 ∧ (F'.eval 0).im = 0 ∧
      (∀ z : Circle, |(F.eval (z : ℂ)).re| ≤ ‖Q.eval (z : ℂ)‖) ∧
      (∀ z : Circle, |(F'.eval (z : ℂ)).re| ≤ ‖Q.eval (z : ℂ)‖) ∧
      C 2 * (Q /ₘ X ^ m) = F - C Complex.I * F' + C (F.eval 0 - Complex.I * F'.eval 0) := by
  set A := Q /ₘ X ^ m
  set L := Q %ₘ X ^ m with hL
  set q := A.eval 0 with hq
  have hdec : L + X ^ m * A = Q := modByMonic_add_div Q _
  -- on the circle, `B` is the conjugate of `z ^ (-m) L(z)`
  obtain ⟨B, hB0, hBz⟩ := exists_eval_eq_conj_div_pow (L := L) (m := m)
    (by simpa [hL] using degree_modByMonic_lt Q (monic_X_pow (R := ℂ) m))
  have hQz (z : Circle) : Q.eval (z : ℂ) / (z : ℂ) ^ m =
      L.eval (z : ℂ) / (z : ℂ) ^ m + A.eval (z : ℂ) := by
    rw [← hdec, eval_add, eval_mul, eval_pow, eval_X, add_div,
      mul_div_cancel_left₀ _ (pow_ne_zero _ z.coe_ne_zero)]
  have hn (z : Circle) : ‖Q.eval (z : ℂ) / (z : ℂ) ^ m‖ = ‖Q.eval (z : ℂ)‖ := by
    simp
  set F := A + B - C (Complex.I * q.im) with hF
  set F' := C Complex.I * A - C Complex.I * B - C (Complex.I * q.re) with hF'
  have hF0 : F.eval 0 = q.re := by
    rw [hF, eval_sub, eval_add, eval_C, hB0, add_zero, ← hq]
    conv_lhs => enter [1]; rw [← Complex.re_add_im q]
    ring
  have hF'0 : F'.eval 0 = -q.im := by
    rw [hF', eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, hB0, mul_zero, sub_zero,
      ← hq]
    conv_lhs => enter [1, 2]; rw [← Complex.re_add_im q]
    linear_combination (q.im : ℂ) * Complex.I_mul_I
  refine ⟨F, F', by simp [hF0], by simp [hF'0], fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · have : (F.eval (z : ℂ)).re = (Q.eval (z : ℂ) / (z : ℂ) ^ m).re := by
      rw [hQz, hF, eval_sub, eval_add, eval_C, hBz]
      generalize L.eval (z : ℂ) / (z : ℂ) ^ m = w
      simp [add_comm]
    rw [this, ← hn z]
    exact Complex.abs_re_le_norm _
  · have : (F'.eval (z : ℂ)).re = -(Q.eval (z : ℂ) / (z : ℂ) ^ m).im := by
      rw [hQz, hF', eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, hBz]
      generalize L.eval (z : ℂ) / (z : ℂ) ^ m = w
      simp
      ring
    rw [this, abs_neg, ← hn z]
    exact Complex.abs_im_le_norm _
  · have e : F.eval 0 - Complex.I * F'.eval 0 = q := by
      rw [hF0, hF'0]
      conv_rhs => rw [← Complex.re_add_im q]
      ring
    have h1 : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have h2 : C q = C (q.re : ℂ) + C Complex.I * C (q.im : ℂ) := by
      rw [← map_mul, ← map_add, mul_comm, Complex.re_add_im]
    rw [e, hF, hF', map_ofNat, map_mul, map_mul, h2]
    linear_combination (A - B - C (q.re : ℂ)) * h1

/-- A holomorphic polynomial `G` with `G(0)` real whose real part is dominated by `|Q|` on the
circle is bounded in `L^p` by `Q`. -/
private theorem circlePow_eval_le_of_abs_re_le (hp : 1 < p) (hp2 : p ≤ 2) (G Q : ℂ[X])
    (hG : (G.eval 0).im = 0)
    (hGr : ∀ z : Circle, |(G.eval (z : ℂ)).re| ≤ ‖Q.eval (z : ℂ)‖) :
    circlePow p (G.eval ·) ≤ 2 / (p - 1) * circlePow p (Q.eval ·) := by
  have hc : 0 < 2 / (p - 1) := div_pos two_pos (by linarith)
  have hp0 : 0 ≤ p := by linarith
  refine (circlePow_le_circlePow_re hp hp2 G hG).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have ire : Continuous fun θ : ℝ ↦ ‖(((G.eval (Circle.exp θ : ℂ)).re : ℝ) : ℂ)‖ ^ p :=
    (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_eval_circleExp G))).norm.rpow_const
      fun _ ↦ Or.inr hp0
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (ire.intervalIntegrable _ _)
    (intervalIntegrable_norm_eval_rpow hp0 Q _ _) fun θ _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.rpow_le_rpow (abs_nonneg _) (hGr _) hp0

/-- The analytic part of `z ^ (-m) Q(z)` is bounded in `L^p`, `1 < p ≤ 2`, uniformly in `m` and
`Q`. -/
private theorem exists_circlePow_divByMonic_le (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℂ[X]) (m : ℕ),
      circlePow p ((Q /ₘ X ^ m).eval ·) ≤ K * circlePow p (Q.eval ·) := by
  have : 0 < 2 / (p - 1) := div_pos two_pos (by linarith)
  have hp0 : 0 ≤ p := by linarith
  refine ⟨2 ^ p * (4 * (2 / (p - 1))), by positivity, fun Q m ↦ ?_⟩
  obtain ⟨F, F', hF, hF', hr, hr', he⟩ := exists_re_eq Q m
  have i1 := intervalIntegrable_norm_eval_rpow hp0 F 0 (2 * π)
  have i2 := intervalIntegrable_norm_eval_rpow hp0 F' 0 (2 * π)
  have main : circlePow p ((Q /ₘ X ^ m).eval ·) ≤ 2 ^ p * (circlePow p (F.eval ·) +
      circlePow p (F'.eval ·) + 2 * π * ‖F.eval 0‖ ^ p + 2 * π * ‖F'.eval 0‖ ^ p) := by
    have : 2 ^ p * (circlePow p (F.eval ·) + circlePow p (F'.eval ·) +
        2 * π * ‖F.eval 0‖ ^ p + 2 * π * ‖F'.eval 0‖ ^ p) =
        ∫ θ in (0 : ℝ)..2 * π, 2 ^ p * (‖F.eval (Circle.exp θ : ℂ)‖ ^ p +
          ‖F'.eval (Circle.exp θ : ℂ)‖ ^ p + ‖F.eval 0‖ ^ p + ‖F'.eval 0‖ ^ p) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((i1.add i2).add intervalIntegrable_const) intervalIntegrable_const,
        intervalIntegral.integral_add (i1.add i2) intervalIntegrable_const,
        intervalIntegral.integral_add i1 i2]
      simp [circlePow]
    rw [this]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (intervalIntegrable_norm_eval_rpow hp0 _ _ _)
      ((((i1.add i2).add intervalIntegrable_const).add intervalIntegrable_const).const_mul _)
      fun θ _ ↦ ?_
    refine rpow_half_sum_four_le hp0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_
    have h := congr_arg (fun P : ℂ[X] ↦ ‖P.eval (Circle.exp θ : ℂ)‖) he
    simp only [eval_mul, eval_add, eval_sub, eval_C, norm_mul, Complex.norm_two] at h
    have t1 := norm_add_le (F.eval (Circle.exp θ : ℂ) - Complex.I * F'.eval (Circle.exp θ : ℂ))
      (F.eval 0 - Complex.I * F'.eval 0)
    have t2 := norm_sub_le (F.eval (Circle.exp θ : ℂ)) (Complex.I * F'.eval (Circle.exp θ : ℂ))
    have t3 := norm_sub_le (F.eval 0) (Complex.I * F'.eval 0)
    rw [norm_mul, Complex.norm_I, one_mul] at t2 t3
    linarith
  have z1 := two_pi_mul_norm_eval_zero_rpow_le hp0 F
  have z2 := two_pi_mul_norm_eval_zero_rpow_le hp0 F'
  have b1 := circlePow_eval_le_of_abs_re_le hp hp2 F Q hF hr
  have b2 := circlePow_eval_le_of_abs_re_le hp hp2 F' Q hF' hr'
  refine main.trans ?_
  rw [mul_assoc (2 ^ p : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The analytic part `Q /ₘ X ^ m` of `z ^ (-m) Q(z)` is bounded in `L^p` of the circle,
`1 < p ≤ 2`, uniformly in `m` and `Q`. This is a step of the proof of the theorem of Riesz: for
all `p > 1` use `exists_circleAverage_norm_eval_divByMonic_rpow_le`. -/
theorem exists_circleAverage_norm_eval_divByMonic_rpow_le_of_le_two (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℂ[X]) (m : ℕ),
      Real.circleAverage (fun z ↦ ‖(Q /ₘ X ^ m).eval z‖ ^ p) 0 1 ≤
        K * Real.circleAverage (fun z ↦ ‖Q.eval z‖ ^ p) 0 1 := by
  obtain ⟨K, hK, h⟩ := exists_circlePow_divByMonic_le hp hp2
  refine ⟨K, hK, fun Q m ↦ ?_⟩
  rw [circleAverage_eq_circlePow p (Q.eval ·),
    circleAverage_eq_circlePow p ((Q /ₘ X ^ m).eval ·), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h Q m) (by positivity)

end AnalysisToolkit
