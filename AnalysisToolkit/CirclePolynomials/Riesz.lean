/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.CirclePolynomials.Basic
public import AnalysisToolkit.CirclePolynomials.RieszAnalyticPart

/-!
# M. Riesz's theorem on partial sums of Fourier series

The partial sums of the Fourier series are uniformly bounded in `L^p` of the circle, `1 < p < ∞`.

## Main results

* `exists_circleAverage_norm_sum_fourierCoeff_rpow_le`: analytic partial sums of a continuous
  function.
* `circleAverage_sum_fourierCoeff_mul_conj_comm`: the partial sums are self-adjoint.

The other forms of the theorem (intervals of frequencies, the Riesz projection, `AddCircle`) are in
`AnalysisToolkit.CirclePolynomials.RieszProjections`.

Tau Ceti has the `L^p` bound for the Riesz transforms on `ℝⁿ`
(`TauCeti.exists_eLpNorm_rieszTransform_le`) and, on the circle, statements equivalent to the
uniform bound (`TauCeti.norm_fourierPartialSumCLM_le_iff_eLpNorm`,
`TauCeti.exists_periodicHilbertTransform_iff_partialSum_bound`), but not the bound itself.

## Implementation notes

* `p ≤ 2`: `exists_circleAverage_norm_eval_divByMonic_rpow_le_of_le_two`; a partial
  sum is the difference of two analytic parts.
* `p > 2`: duality, using that the partial sum operator is self-adjoint.

**Provenance.** `MarcinkiewiczZygmund/Riesz.lean` and parts of `Basic.lean` of MR2312468 (same
author, Apache-2.0). The statements use `Real.circleAverage` and Mathlib's `fourierCoeff`.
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

private theorem circlePow_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ circlePow p f :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity

private theorem circlePow_const (p : ℝ) (c : ℂ) :
    circlePow p (fun _ ↦ c) = 2 * π * ‖c‖ ^ p := by
  simp [circlePow]

private theorem exists_circlePow_divByMonic_le (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℂ[X]) (m : ℕ),
      circlePow p ((Q /ₘ X ^ m).eval ·) ≤ K * circlePow p (Q.eval ·) := by
  obtain ⟨K, hK, h⟩ := exists_circleAverage_norm_eval_divByMonic_rpow_le_of_le_two hp hp2
  refine ⟨K, hK, fun Q m ↦ ?_⟩
  have := h Q m
  rw [circleAverage_eq_circlePow p (Q.eval ·),
    circleAverage_eq_circlePow p ((Q /ₘ X ^ m).eval ·), mul_left_comm] at this
  exact le_of_mul_le_mul_left this (by positivity)

/-- The mean of `z ^ k` over the circle. -/
private theorem integral_circleExp_zpow (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, (Circle.exp θ : ℂ) ^ k = if k = 0 then 2 * π else 0 := by
  have h (θ : ℝ) : (Circle.exp θ : ℂ) ^ k = Complex.exp (k * Complex.I * θ) := by
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul]
    ring_nf
  simp only [h]
  split_ifs with hk
  · simp [hk]
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc,
    show (k : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

/-! ## Partial sums -/

/-- The Fourier coefficient `(2π)⁻¹ ∫₀^{2π} g(e^{iθ}) e^{-ikθ} dθ`. -/
private noncomputable def circleCoeff (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I))

/-- The analytic partial sum `∑_{k=0}^n ĝ(k) z^k`. -/
private noncomputable def partialSum (n : ℕ) (g : ℂ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (circleCoeff g k)

/-- The value of a partial sum. -/
private theorem eval_partialSum (n : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    (partialSum n g).eval z = ∑ k ∈ Finset.range (n + 1), circleCoeff g k * z ^ k := by
  simp [partialSum, eval_finsetSum]

/-- The coefficients of a partial sum are the Fourier coefficients. -/
private theorem coeff_partialSum (n : ℕ) (g : ℂ → ℂ) (k : ℕ) :
    (partialSum n g).coeff k = if k < n + 1 then circleCoeff g k else 0 := by
  rw [partialSum, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

/-- A function continuous on the circle, as a function of the angle. -/
private theorem continuous_comp_circleExp {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) :
    Continuous fun θ : ℝ ↦ g (Circle.exp θ) :=
  hg.comp_continuous (continuous_subtypeVal.comp Circle.exp.continuous) fun θ ↦ by simp

/-- The coefficients of the quotient by `X ^ m`. -/
private theorem coeff_divByMonic_X_pow (Q : ℂ[X]) (m k : ℕ) :
    (Q /ₘ X ^ m).coeff k = Q.coeff (k + m) := by
  nontriviality ℂ
  have h := congr_arg (fun P : ℂ[X] ↦ P.coeff (k + m)) (modByMonic_add_div Q (X ^ m : ℂ[X]))
  simp only [coeff_add, coeff_X_pow_mul] at h
  have h0 : (Q %ₘ X ^ m).coeff (k + m) = 0 := by
    refine coeff_eq_zero_of_degree_lt
      ((degree_modByMonic_lt Q (monic_X_pow (R := ℂ) m)).trans_le ?_)
    rw [degree_X_pow]
    exact_mod_cast Nat.le_add_left m k
  rwa [h0, zero_add] at h

/-- The Fourier coefficients of `e^{-imθ} Q(e^{iθ})`. -/
private theorem circleCoeff_eq_coeff {u : ℂ → ℂ} {Q : ℂ[X]} {m : ℕ}
    (hu : ∀ z : Circle, u z = Q.eval (z : ℂ) / (z : ℂ) ^ m) (k : ℕ) :
    circleCoeff u k = Q.coeff (k + m) := by
  have e (θ : ℝ) : u (Circle.exp θ) * Complex.exp (-(((k : ℤ) : ℂ) * θ * Complex.I)) =
      ∑ j ∈ Finset.range (Q.natDegree + 1),
        Q.coeff j * (Circle.exp θ : ℂ) ^ ((j : ℤ) - (k + m : ℕ)) := by
    have h1 : Complex.exp (-(((k : ℤ) : ℂ) * θ * Complex.I)) = ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
      rw [Circle.coe_exp, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    rw [hu, h1, eval_eq_sum_range, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ (Circle.exp θ).coe_ne_zero, zpow_natCast, zpow_natCast, pow_add,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hi (j : ℕ) : IntervalIntegrable (fun θ : ℝ ↦
      Q.coeff j * (Circle.exp θ : ℂ) ^ ((j : ℤ) - (k + m : ℕ))) volume 0 (2 * π) :=
    (continuous_const.mul ((continuous_subtypeVal.comp Circle.exp.continuous).zpow₀ _
      fun θ ↦ Or.inl (Circle.exp θ).coe_ne_zero)).intervalIntegrable _ _
  rw [circleCoeff]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hi j]
  simp only [intervalIntegral.integral_const_mul, integral_circleExp_zpow, sub_eq_zero,
    Nat.cast_inj, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    push_cast
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using h), mul_zero]

/-- A trigonometric polynomial of degree at most `N` is `z ^ (-N) Q(z)` with `Q` a polynomial. -/
private theorem exists_polynomial_of_trigPoly (N : ℕ) (c : ℤ → ℂ) {u : Circle → ℂ}
    (hc : ∀ z : Circle, u z = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * (z : ℂ) ^ k) :
    ∃ Q : ℂ[X], ∀ z : Circle, u z = Q.eval (z : ℂ) / (z : ℂ) ^ N := by
  refine ⟨∑ j ∈ Finset.range (2 * N + 1), monomial j (c ((j : ℤ) - N)), fun z ↦ ?_⟩
  have himg : Finset.Icc (-(N : ℤ)) N =
      (Finset.range (2 * N + 1)).image fun j : ℕ ↦ (j : ℤ) - N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(k + N).toNat, by lia, by lia⟩
    · rintro ⟨j, hj, rfl⟩
      lia
  rw [hc, himg, Finset.sum_image fun a _ b _ h ↦ by lia, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial, zpow_sub₀ z.coe_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]

/-- `∫ ‖f‖ ^ p ≤ 2 ^ p (∫ ‖g‖ ^ p + ∫ ‖k‖ ^ p)` if `‖f‖ ≤ ‖g‖ + ‖k‖` on the circle. -/
private theorem circlePow_le_of_norm_le_add (hp : 0 ≤ p) {f g k : ℂ → ℂ}
    (hf : Continuous fun θ : ℝ ↦ f (Circle.exp θ))
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ))
    (hk : Continuous fun θ : ℝ ↦ k (Circle.exp θ))
    (h : ∀ z : Circle, ‖f z‖ ≤ ‖g z‖ + ‖k z‖) :
    circlePow p f ≤ 2 ^ p * (circlePow p g + circlePow p k) := by
  have i1 : Continuous fun θ : ℝ ↦ ‖f (Circle.exp θ)‖ ^ p :=
    hf.norm.rpow_const fun _ ↦ Or.inr hp
  have i2 : Continuous fun θ : ℝ ↦ ‖g (Circle.exp θ)‖ ^ p :=
    hg.norm.rpow_const fun _ ↦ Or.inr hp
  have i3 : Continuous fun θ : ℝ ↦ ‖k (Circle.exp θ)‖ ^ p :=
    hk.norm.rpow_const fun _ ↦ Or.inr hp
  have : 2 ^ p * (circlePow p g + circlePow p k) =
      ∫ θ in (0 : ℝ)..2 * π, 2 ^ p * (‖g (Circle.exp θ)‖ ^ p + ‖k (Circle.exp θ)‖ ^ p) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (i2.intervalIntegrable _ _) (i3.intervalIntegrable _ _)]
    rfl
  rw [this]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (i1.intervalIntegrable _ _)
    (((i2.add i3).const_mul _).intervalIntegrable _ _) fun θ _ ↦ ?_
  set a := ‖g (Circle.exp θ)‖
  set b := ‖k (Circle.exp θ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hm : max a b ^ p ≤ a ^ p + b ^ p := by
    have ha' := Real.rpow_nonneg ha p
    have hb' : 0 ≤ b ^ p := Real.rpow_nonneg (norm_nonneg _) p
    rcases max_choice a b with e | e <;> rw [e] <;> linarith
  have hx : ‖f (Circle.exp θ)‖ ≤ 2 * max a b :=
    (h _).trans (by linarith [le_max_left a b, le_max_right a b])
  calc ‖f (Circle.exp θ)‖ ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (norm_nonneg _) hx hp
    _ = 2 ^ p * max a b ^ p := Real.mul_rpow zero_le_two (ha.trans (le_max_left _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The Fourier coefficients of uniformly close functions are close. -/
private theorem norm_circleCoeff_sub_le {g h : ℂ → ℂ}
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ))
    (hh : Continuous fun θ : ℝ ↦ h (Circle.exp θ)) {ε : ℝ} (hgh : ∀ z : Circle, ‖g z - h z‖ ≤ ε)
    (k : ℤ) : ‖circleCoeff g k - circleCoeff h k‖ ≤ ε := by
  have he : Continuous fun θ : ℝ ↦ Complex.exp (-(k * θ * Complex.I)) := by fun_prop
  have i1 := (hg.mul he).intervalIntegrable (μ := volume) 0 (2 * π)
  have i2 := (hh.mul he).intervalIntegrable (μ := volume) 0 (2 * π)
  simp only [Pi.mul_def] at i1 i2
  have bound : ‖∫ θ in (0 : ℝ)..2 * π, (g (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I)) -
      h (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I)))‖ ≤ ε * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    have : ‖Complex.exp (-(k * θ * Complex.I))‖ = 1 := by
      rw [show -(k * θ * Complex.I) = ((-(k * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [← sub_mul, norm_mul, this, mul_one]
    exact hgh _
  rw [circleCoeff, circleCoeff, ← mul_sub, ← intervalIntegral.integral_sub i1 i2, norm_mul]
  have e : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [e, inv_mul_le_iff₀ Real.two_pi_pos]
  refine bound.trans_eq ?_
  rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm]

/-- The partial sums of `z ^ (-N) Q(z)` in terms of the analytic parts of shifts of `Q`. -/
private theorem partialSum_eq_sub {u : ℂ → ℂ} {Q : ℂ[X]} {N : ℕ}
    (hu : ∀ z : Circle, u z = Q.eval (z : ℂ) / (z : ℂ) ^ N) (n : ℕ) :
    partialSum n u = Q /ₘ X ^ N - X ^ (n + 1) * (Q /ₘ X ^ (N + n + 1)) := by
  ext k
  rw [coeff_partialSum, circleCoeff_eq_coeff hu, coeff_sub, coeff_X_pow_mul',
    coeff_divByMonic_X_pow, coeff_divByMonic_X_pow]
  by_cases h : k < n + 1
  · rw [ite_eq_left h, ite_eq_right (by lia), sub_zero]
  · rw [ite_eq_right h, ite_eq_left (by lia),
      show k - (n + 1) + (N + n + 1) = k + N by lia, sub_self]

/-- The partial sums of `z ^ (-N) Q(z)` are controlled by two analytic parts of shifts of `Q`. -/
private theorem circlePow_partialSum_div_le (hp : 0 ≤ p) {K : ℝ}
    (hK : ∀ (Q : ℂ[X]) (m : ℕ),
      circlePow p ((Q /ₘ X ^ m).eval ·) ≤ K * circlePow p (Q.eval ·))
    (Q : ℂ[X]) (N n : ℕ) :
    circlePow p ((partialSum n fun z ↦ Q.eval z / z ^ N).eval ·) ≤
      2 ^ p * (2 * K * circlePow p (Q.eval ·)) := by
  have h := circlePow_le_of_norm_le_add hp
    (f := ((partialSum n fun z ↦ Q.eval z / z ^ N).eval ·))
    (g := ((Q /ₘ X ^ N).eval ·)) (k := ((Q /ₘ X ^ (N + n + 1)).eval ·))
    (continuous_eval_circleExp _) (continuous_eval_circleExp _) (continuous_eval_circleExp _)
    fun z ↦ by
      rw [partialSum_eq_sub (u := fun z ↦ Q.eval z / z ^ N) (fun _ ↦ rfl) n, eval_sub, eval_mul,
        eval_pow, eval_X]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [hK Q N, hK Q (N + n + 1)]

/-- The partial sums of two functions that are `ε`-close on the circle are close: the error is at
most `(n + 1) ε`. -/
private theorem circlePow_partialSum_le_of_norm_sub_le (hp : 0 ≤ p) (n : ℕ) {g U : ℂ → ℂ}
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ))
    (hU : Continuous fun θ : ℝ ↦ U (Circle.exp θ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hgU : ∀ w : Circle, ‖g w - U w‖ ≤ ε) :
    circlePow p ((partialSum n g).eval ·) ≤
      2 ^ p * (circlePow p ((partialSum n U).eval ·) + 2 * π * ((n + 1) * ε) ^ p) := by
  have hδ : 0 ≤ ((n : ℝ) + 1) * ε := by positivity
  have h := circlePow_le_of_norm_le_add hp (f := ((partialSum n g).eval ·))
    (g := ((partialSum n U).eval ·)) (k := fun _ ↦ ((((n : ℝ) + 1) * ε : ℝ) : ℂ))
    (continuous_eval_circleExp _) (continuous_eval_circleExp _) continuous_const fun z ↦ by
      have hd : ‖(partialSum n g).eval (z : ℂ) - (partialSum n U).eval (z : ℂ)‖ ≤
          (n + 1) * ε := by
        rw [eval_partialSum, eval_partialSum, ← Finset.sum_sub_distrib]
        refine (norm_sum_le_of_le _ (n := fun _ ↦ ε) fun k _ ↦ ?_).trans_eq (by simp)
        rw [← sub_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
        exact norm_circleCoeff_sub_le hg hU hgU _
      rw [Complex.norm_real, Real.norm_of_nonneg hδ]
      have := norm_le_norm_add_norm_sub' ((partialSum n g).eval (z : ℂ))
        ((partialSum n U).eval (z : ℂ))
      linarith
  rwa [circlePow_const, Complex.norm_real, Real.norm_of_nonneg hδ] at h

/-- Riesz's theorem for `1 < p ≤ 2`. -/
private theorem exists_circlePow_partialSum_le_of_le_two (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      circlePow p ((partialSum n g).eval ·) ≤ C * circlePow p g := by
  obtain ⟨K, hK, hKQ⟩ := exists_circlePow_divByMonic_le hp hp2
  have hp0 : 0 ≤ p := by linarith
  refine ⟨2 ^ p * (2 ^ p * (2 * K * 2 ^ p)), by positivity, fun n g hg ↦ ?_⟩
  have hgc := continuous_comp_circleExp hg
  have key (ε : ℝ) (hε : 0 < ε) : circlePow p ((partialSum n g).eval ·) ≤
      2 ^ p * (2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) +
        2 * π * ((n + 1) * ε) ^ p) := by
    obtain ⟨N, c, hgu⟩ := exists_trigPoly_norm_sub_le hg hε
    set u : Circle → ℂ := fun z ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * (z : ℂ) ^ k
    obtain ⟨Q, hQ⟩ := exists_polynomial_of_trigPoly N c (u := u) fun _ ↦ rfl
    set U : ℂ → ℂ := fun z ↦ Q.eval z / z ^ N
    have hUu (z : Circle) : u z = U z := hQ z
    have hUc : Continuous fun θ : ℝ ↦ U (Circle.exp θ) :=
      (continuous_eval_circleExp Q).div
        ((continuous_subtypeVal.comp Circle.exp.continuous).pow N)
        fun θ ↦ pow_ne_zero _ (Circle.exp θ).coe_ne_zero
    have hQg : circlePow p (Q.eval ·) ≤ 2 ^ p * (circlePow p g + 2 * π * ε ^ p) := by
      have e0 : circlePow p (fun _ ↦ (ε : ℂ)) = 2 * π * ε ^ p := by
        rw [circlePow_const, Complex.norm_real, Real.norm_of_nonneg hε.le]
      rw [← e0]
      refine circlePow_le_of_norm_le_add hp0 (continuous_eval_circleExp Q) hgc
        continuous_const fun z ↦ ?_
      rw [show ‖Q.eval (z : ℂ)‖ = ‖u z‖ by simp [hQ], Complex.norm_real, Real.norm_of_nonneg hε.le]
      have := norm_le_norm_add_norm_sub (g z) (u z)
      linarith [hgu z]
    have hSU : circlePow p ((partialSum n U).eval ·) ≤
        2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) := by
      refine (circlePow_partialSum_div_le hp0 hKQ Q N n).trans ?_
      have := mul_le_mul_of_nonneg_left hQg hK.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (circlePow_partialSum_le_of_norm_sub_le hp0 n hgc hUc hε.le
      fun w ↦ hUu w ▸ hgu w).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add hSU le_rfl) (by positivity)
  have lim : Tendsto (fun ε : ℝ ↦
      2 ^ p * (2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) +
        2 * π * ((n + 1) * ε) ^ p)) (𝓝[>] 0)
      (𝓝 (2 ^ p * (2 ^ p * (2 * K * 2 ^ p)) * circlePow p g)) := by
    have h0 : Continuous fun ε : ℝ ↦
        2 ^ p * (2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) +
          2 * π * ((n + 1) * ε) ^ p) := by
      have : Continuous fun ε : ℝ ↦ ε ^ p := Real.continuous_rpow_const hp0
      have : Continuous fun ε : ℝ ↦ ((n + 1) * ε) ^ p :=
        this.comp (continuous_const.mul continuous_id)
      fun_prop
    have := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [mul_zero, Real.zero_rpow (by linarith : p ≠ 0)] at this
    convert this using 2
    ring
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)

/-- The pairing of a finite sum of the Fourier series with `b`, in terms of the coefficients. -/
private theorem integral_sum_circleCoeff_mul_conj (s : Finset ℤ) (a : ℂ → ℂ) {b : ℂ → ℂ}
    (hb : Continuous fun θ : ℝ ↦ b (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, (∑ k ∈ s, circleCoeff a k * (Circle.exp θ : ℂ) ^ k) *
        starRingEnd ℂ (b (Circle.exp θ)) =
      2 * π * ∑ k ∈ s, circleCoeff a k * starRingEnd ℂ (circleCoeff b k) := by
  have hi (k : ℤ) : IntervalIntegrable (fun θ : ℝ ↦ circleCoeff a k *
      ((Circle.exp θ : ℂ) ^ k * starRingEnd ℂ (b (Circle.exp θ)))) volume 0 (2 * π) :=
    (continuous_const.mul (((continuous_subtypeVal.comp Circle.exp.continuous).zpow₀ _
      fun θ ↦ Or.inl (Circle.exp θ).coe_ne_zero).mul
      (Complex.continuous_conj.comp hb))).intervalIntegrable _ _
  have e (k : ℤ) : ∫ θ in (0 : ℝ)..2 * π,
      (Circle.exp θ : ℂ) ^ k * starRingEnd ℂ (b (Circle.exp θ)) =
        2 * π * starRingEnd ℂ (circleCoeff b k) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [circleCoeff, map_mul, ← intervalIntegral.intervalIntegral_conj, map_inv₀, map_mul,
      map_ofNat, Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ (by simp [this]), one_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, mul_comm, Circle.coe_exp, ← Complex.exp_intCast_mul]
    congr 2
    simp [mul_assoc]
  simp_rw [Finset.sum_mul, mul_assoc (circleCoeff a _)]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hi k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, e]
  ring

private theorem integral_sum_circleCoeff_mul_conj_comm (s : Finset ℤ) {a b : ℂ → ℂ}
    (ha : Continuous fun θ : ℝ ↦ a (Circle.exp θ))
    (hb : Continuous fun θ : ℝ ↦ b (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, (∑ k ∈ s, circleCoeff a k * (Circle.exp θ : ℂ) ^ k) *
        starRingEnd ℂ (b (Circle.exp θ)) =
      ∫ θ in (0 : ℝ)..2 * π, a (Circle.exp θ) *
        starRingEnd ℂ (∑ k ∈ s, circleCoeff b k * (Circle.exp θ : ℂ) ^ k) := by
  have e : ∫ θ in (0 : ℝ)..2 * π, a (Circle.exp θ) *
      starRingEnd ℂ (∑ k ∈ s, circleCoeff b k * (Circle.exp θ : ℂ) ^ k) =
      starRingEnd ℂ (∫ θ in (0 : ℝ)..2 * π,
        (∑ k ∈ s, circleCoeff b k * (Circle.exp θ : ℂ) ^ k) *
          starRingEnd ℂ (a (Circle.exp θ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [mul_comm]
  rw [e, integral_sum_circleCoeff_mul_conj s a hb, integral_sum_circleCoeff_mul_conj s b ha,
    map_mul, map_mul, map_ofNat, Complex.conj_ofReal, map_sum]
  simp [mul_comm]

/-- The partial sum operator is self-adjoint. -/
private theorem integral_partialSum_mul_conj_comm (n : ℕ) {a b : ℂ → ℂ}
    (ha : Continuous fun θ : ℝ ↦ a (Circle.exp θ))
    (hb : Continuous fun θ : ℝ ↦ b (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, (partialSum n a).eval (Circle.exp θ : ℂ) *
        starRingEnd ℂ (b (Circle.exp θ)) =
      ∫ θ in (0 : ℝ)..2 * π, a (Circle.exp θ) *
        starRingEnd ℂ ((partialSum n b).eval (Circle.exp θ : ℂ)) := by
  have h (g : ℂ → ℂ) (z : ℂ) : (partialSum n g).eval z =
      ∑ k ∈ (Finset.range (n + 1)).map Nat.castEmbedding, circleCoeff g k * z ^ k := by
    simp [eval_partialSum]
  simp only [h]
  exact integral_sum_circleCoeff_mul_conj_comm _ ha hb

/-- Hölder's inequality on the circle. -/
private theorem integral_norm_mul_norm_le {q : ℝ} (hpq : p.HolderConjugate q) {f g : ℂ → ℂ}
    (hf : Continuous fun θ : ℝ ↦ f (Circle.exp θ))
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, ‖f (Circle.exp θ)‖ * ‖g (Circle.exp θ)‖ ≤
      circlePow p f ^ (1 / p) * circlePow q g ^ (1 / q) := by
  have mem (r : ℝ) (u : ℝ → ℝ) (hu : Continuous u) :
      MemLp u (ENNReal.ofReal r) (volume.restrict (Ioc 0 (2 * π))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hu.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable M ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hM x (Ioc_subset_Icc_self hx)
  simp only [circlePow, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ ↦ norm_nonneg _) (mem p _ hf.norm) (mem q _ hg.norm)

/-- Solving `I ≤ G ^ (1/p) (C I) ^ (1/q)` for `I`, with conjugate exponents `p` and `q`. -/
private theorem le_rpow_sub_one_mul_of_le {q I G C : ℝ} (hpq : p.HolderConjugate q) (hI : 0 ≤ I)
    (hG : 0 ≤ G) (hC : 0 < C) (h : I ≤ G ^ (1 / p) * (C * I) ^ (1 / q)) :
    I ≤ C ^ (p - 1) * G := by
  have hp : 1 < p := hpq.lt
  have hp0 : p ≠ 0 := by linarith
  rcases hI.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h2 : I ^ (1 / p) ≤ G ^ (1 / p) * C ^ (1 / q) := by
    have e : I = I ^ (1 / p) * I ^ (1 / q) := by
      rw [← Real.rpow_add h0, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    rw [Real.mul_rpow hC.le hI, ← mul_assoc] at h
    exact le_of_mul_le_mul_right (e.symm.le.trans h) (Real.rpow_pos_of_pos h0 _)
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hI _) h2 hpq.nonneg
  have e1 : 1 / q * p = p - 1 := by
    rw [hpq.conjugate_eq, one_div_div, div_mul_cancel₀ _ hp0]
  rw [Real.mul_rpow (Real.rpow_nonneg hG _) (Real.rpow_nonneg hC.le _),
    ← Real.rpow_mul hI, ← Real.rpow_mul hG, ← Real.rpow_mul hC.le, one_div_mul_cancel hp0,
    Real.rpow_one, Real.rpow_one, e1, mul_comm] at h3
  exact h3

/-- Riesz's theorem for the analytic partial sums of a continuous function. -/
private theorem exists_circlePow_partialSum_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      circlePow p ((partialSum n g).eval ·) ≤ C * circlePow p g := by
  rcases le_or_gt p 2 with hp2 | hp2
  · exact exists_circlePow_partialSum_le_of_le_two hp hp2
  -- the case `p > 2` follows by duality from the conjugate exponent `q`
  set q := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq2 : q ≤ 2 := by
    rw [hq, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC, hCq⟩ := exists_circlePow_partialSum_le_of_le_two hpq.symm.lt hq2
  refine ⟨C ^ (p - 1), Real.rpow_pos_of_pos hC _, fun n g hg ↦ ?_⟩
  have hgc := continuous_comp_circleExp hg
  set v := partialSum n g with hv
  set h : ℂ → ℂ := fun z ↦ ((‖v.eval z‖ ^ (p - 2) : ℝ) : ℂ) * v.eval z
  have hhc : Continuous h := (continuous_norm_rpow_sub_two_mul hp).comp v.continuous
  have hhθ : Continuous fun θ : ℝ ↦ h (Circle.exp θ) :=
    hhc.comp (continuous_subtypeVal.comp Circle.exp.continuous)
  set I := circlePow p (v.eval ·) with hI
  have hI0 : 0 ≤ I := circlePow_nonneg _ _
  have hG0 : 0 ≤ circlePow p g := circlePow_nonneg _ _
  -- the norm of `h`
  have hnh (z : ℂ) : ‖h z‖ = ‖v.eval z‖ ^ (p - 1) := norm_norm_rpow_sub_two_mul hp.ne' _
  have hhq : circlePow q h = I := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hnh, ← Real.rpow_mul (norm_nonneg _), hq, mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  -- `I` as a pairing of `v` with `h`
  have hpair : (I : ℂ) = ∫ θ in (0 : ℝ)..2 * π, v.eval (Circle.exp θ : ℂ) *
      starRingEnd ℂ (h (Circle.exp θ)) := by
    rw [hI, circlePow, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun θ _ ↦
      (mul_conj_norm_rpow_sub_two_mul (zero_lt_one.trans hp).ne' _).symm
  have main : I ≤ circlePow p g ^ (1 / p) * (C * I) ^ (1 / q) := by
    have h1 : I ≤ ∫ θ in (0 : ℝ)..2 * π,
        ‖g (Circle.exp θ)‖ * ‖(partialSum n h).eval (Circle.exp θ : ℂ)‖ := by
      rw [← Real.norm_of_nonneg hI0, ← Complex.norm_real, hpair, hv,
        integral_partialSum_mul_conj_comm n hgc hhθ]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
      simp only [norm_mul, RCLike.norm_conj]
    refine h1.trans ((integral_norm_mul_norm_le hpq (f := g) (g := ((partialSum n h).eval ·)) hgc
      (continuous_eval_circleExp _)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (circlePow_nonneg _ _) ?_
      (one_div_nonneg.2 hpq.symm.nonneg)) (Real.rpow_nonneg hG0 _)
    exact hhq ▸ hCq n h hhc.continuousOn
  exact le_rpow_sub_one_mul_of_le hpq hI0 hG0 hC main

/-! ## Statements -/

private theorem fourierCoeff_eq_circleAverage (g : ℂ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) k =
      Real.circleAverage (fun z ↦ z ^ (-k) * g z) 0 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun z ↦ z ^ (-k) * g z) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, smul_eq_mul]

private theorem circleCoeff_eq_fourierCoeff (g : ℂ → ℂ) (k : ℤ) :
    circleCoeff g k =
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) k := by
  rw [fourierCoeff_eq_circleAverage, circleAverage_zero_one_eq_integral_circleExp, circleCoeff,
    Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mul_comm, ← Complex.exp_intCast_mul]
  congr 2
  push_cast
  ring

/-- **Theorem of Marcel Riesz.** For a continuous function `g` on the circle, the analytic partial
sums satisfy `‖∑_{k=0}^n ĝ(k) z^k‖_p^p ≤ C ‖g‖_p^p`, `1 < p < ∞`, with `C` depending only on `p`.
The Fourier coefficients are Mathlib's, on `UnitAddCircle`. -/
theorem exists_circleAverage_norm_sum_fourierCoeff_rpow_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      Real.circleAverage (fun z ↦ ‖∑ k ∈ Finset.range (n + 1),
          AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) k *
            z ^ k‖ ^ p) 0 1 ≤
        C * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_circlePow_partialSum_le hp
  refine ⟨C, hC, fun n g hg ↦ ?_⟩
  simp only [← circleCoeff_eq_fourierCoeff, ← eval_partialSum]
  rw [circleAverage_eq_circlePow p g, circleAverage_eq_circlePow p ((partialSum n g).eval ·),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h n g hg) (by positivity)

/-- The partial sum operator is self-adjoint: for functions `f`, `g` continuous on the circle and a
finite set `s` of frequencies, `⟨S_s f, g⟩ = ⟨f, S_s g⟩` in `L^2` of the circle. -/
theorem circleAverage_sum_fourierCoeff_mul_conj_comm (s : Finset ℤ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (sphere 0 1)) (hg : ContinuousOn g (sphere 0 1)) :
    Real.circleAverage (fun z ↦ (∑ k ∈ s,
        AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ f (AddCircle.toCircle t)) k * z ^ k) *
          starRingEnd ℂ (g z)) 0 1 =
      Real.circleAverage (fun z ↦ f z * starRingEnd ℂ (∑ k ∈ s,
        AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) k * z ^ k)) 0
          1 := by
  have hθ {u : ℂ → ℂ} (hu : ContinuousOn u (sphere 0 1)) :
      Continuous fun θ : ℝ ↦ u (Circle.exp θ) :=
    hu.comp_continuous (continuous_subtypeVal.comp Circle.exp.continuous) fun θ ↦ by simp
  have hf' := hθ hf
  have hg' := hθ hg
  have e := integral_sum_circleCoeff_mul_conj_comm s hf' hg'
  rw [circleAverage_zero_one_eq_integral_circleExp, circleAverage_zero_one_eq_integral_circleExp]
  simp only [← circleCoeff_eq_fourierCoeff]
  rw [e]

end AnalysisToolkit
