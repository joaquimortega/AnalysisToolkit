/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.CirclePolynomials.Hardy
public import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Dilations of polynomials in `L^p` of the circle

For a polynomial `q` of degree at most `n` the integral means of `|q| ^ p` on the circles with
`|r - 1| ≲ 1 / n` are comparable with the mean on the unit circle, and so is `n` times the area
integral over the annulus `1 - 1 / n < |z| < 1 + 1 / n`.

## Main results

* `circleAverage_norm_eval_rpow_le_pow_mul`, `circleAverage_norm_eval_rpow_le_div_pow_mul`: for
  `0 < r ≤ s` the mean on `|z| = s` is at most `(s / r) ^ (n p)` times the mean on `|z| = r` (the
  first is the case `r = 1`).
* `circleAverage_norm_eval_rpow_le_exp_mul`, `circleAverage_norm_eval_rpow_one_le_exp_mul`: for
  `n / (n + γ) ≤ r ≤ 1 + γ / n` the means on `|z| = r` and on the unit circle are comparable with
  constant `e ^ (γ p)`.
* `exists_inv_mul_circleAverage_le_setIntegral_annulus_le`: comparison with the area integral over
  the annulus of width `2 / n`.

For `p = ∞` the dilation estimate is `norm_eval_le_mul_div_pow_of_forall_sphere`.

## Implementation notes

Dilations with radius at least `1` are reduced to radius at most `1` with `Polynomial.reflect`.

**Provenance.** `MarcinkiewiczZygmund/Hardy.lean` of MR2312468 (same author, Apache-2.0). The means
are now `Real.circleAverage`; the sup-norm version is replaced by
`norm_eval_le_mul_div_pow_of_forall_sphere`.
-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {p : ℝ}

/-! ## Auxiliary facts -/

/-- `∫₀^{2π} |f(e^{iθ})|^p dθ`, the form of the integral used in the proofs of this file. -/
private noncomputable def circlePow (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖f (Circle.exp θ)‖ ^ p

private theorem circleAverage_eq_circlePow (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = (2 * π)⁻¹ * circlePow p (fun z ↦ f (r * z)) := by
  simp only [Real.circleAverage_def, circleMap_zero_eq_mul_circleExp, smul_eq_mul, circlePow]

private theorem circleAverage_one_eq_circlePow (p : ℝ) (f : ℂ → ℂ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 = (2 * π)⁻¹ * circlePow p f := by
  simp only [circleAverage_eq_circlePow, Complex.ofReal_one, one_mul]

private theorem circlePow_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ circlePow p f :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity

/-- The integrals over the circle are invariant under `z ↦ z⁻¹`. -/
private theorem circlePow_inv (p : ℝ) (f : ℂ → ℂ) :
    circlePow p (fun z ↦ f z⁻¹) = circlePow p f := by
  have h := Real.circleAverage_zero_one_congr_inv (f := fun z ↦ ‖f z‖ ^ p)
  rw [circleAverage_one_eq_circlePow p (fun z ↦ f z⁻¹), circleAverage_one_eq_circlePow p f] at h
  exact mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') h

/-- The modulus of `r z` for `z` on the circle. -/
private theorem norm_mul_circle {r : ℝ} (hr : 0 ≤ r) (z : Circle) : ‖(r : ℂ) * z‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem monotoneOn_circlePow {R : ℝ} {f : ℂ → ℂ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    MonotoneOn (fun r : ℝ ↦ circlePow p (fun z ↦ f (r * z))) (Ico 0 R) := by
  intro r hr r' hr' h
  have := monotoneOn_circleAverage_norm_rpow hp hf hr hr' h
  rw [circleAverage_eq_circlePow, circleAverage_eq_circlePow] at this
  exact le_of_mul_le_mul_left this (by positivity)

/-- A polynomial is differentiable on every set. -/
private theorem differentiableOn_eval (q : ℂ[X]) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z ↦ q.eval z) s :=
  q.differentiable.differentiableOn

/-- For `r ≥ 1` and `q` of degree at most `n`, `‖q(r·)‖_p ≤ r^n ‖q‖_p`. -/
private theorem circlePow_dilate_le (hp : 0 < p) {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : 1 ≤ r) :
    circlePow p (fun z ↦ q.eval (r * z)) ≤ (r ^ n) ^ p * circlePow p (q.eval ·) := by
  have hr0 : 0 < r := by linarith
  set q' := q.reflect n with hq'
  have h1 : circlePow p (fun z ↦ q.eval (r * z)) =
      (r ^ n) ^ p * circlePow p (fun z ↦ q'.eval ((r⁻¹ : ℝ) * z)) := by
    rw [← circlePow_inv p (fun z ↦ q'.eval ((r⁻¹ : ℝ) * z))]
    simp only [circlePow, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hx : (r : ℂ) * Circle.exp θ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Circle.coe_ne_zero _)
    rw [eval_eq_eval_reflect_mul_pow hq hx, norm_mul, norm_pow, norm_mul_circle hr0.le,
      Real.mul_rpow (norm_nonneg _) (by positivity), mul_comm, mul_inv, Complex.ofReal_inv]
  have h2 : circlePow p (fun z ↦ q'.eval ((r⁻¹ : ℝ) * z)) ≤ circlePow p (q.eval ·) := by
    have hmono := monotoneOn_circlePow (R := 2) hp (differentiableOn_eval q' _)
      (show r⁻¹ ∈ Ico (0 : ℝ) 2 from
        ⟨by positivity, (inv_le_one_of_one_le₀ hr).trans_lt one_lt_two⟩)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) 2 by norm_num) (inv_le_one_of_one_le₀ hr)
    refine hmono.trans_eq ?_
    simp only [Complex.ofReal_one, one_mul]
    rw [← circlePow_inv p (fun z ↦ q'.eval z)]
    simp only [circlePow, hq', norm_eval_reflect_inv hq]
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## Dilations -/

/-- For `r ≥ 1` and a polynomial `q` of degree at most `n`, `‖q(r ·)‖_p ≤ r ^ n ‖q‖_p`. -/
theorem circleAverage_norm_eval_rpow_le_pow_mul (hp : 0 < p) {n : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {r : ℝ} (hr : 1 ≤ r) :
    Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 r ≤
      (r ^ n) ^ p * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  rw [circleAverage_one_eq_circlePow p (q.eval ·), circleAverage_eq_circlePow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (circlePow_dilate_le hp hq hr) (by positivity)

private theorem circleAverage_eval_comp_C_mul_X (p : ℝ) (q : ℂ[X]) (a r : ℝ) :
    Real.circleAverage (fun z ↦ ‖(q.comp (C (a : ℂ) * X)).eval z‖ ^ p) 0 r =
      Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 (a * r) := by
  simp [Real.circleAverage_def, circleMap_zero, mul_assoc]

/-- Two radii: `‖q‖_p` on `|z| = s` is at most `(s / r) ^ n` times `‖q‖_p` on `|z| = r`,
`0 < r ≤ s`, for the polynomials of degree at most `n`. -/
theorem circleAverage_norm_eval_rpow_le_div_pow_mul (hp : 0 < p) {n : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 s ≤
      ((s / r) ^ n) ^ p * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 r := by
  have hd : (q.comp (C (r : ℂ) * X)).natDegree ≤ n := by
    refine natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans ?_)
    simpa using hq
  have h := circleAverage_norm_eval_rpow_le_pow_mul hp hd ((one_le_div hr).2 hrs)
  rwa [circleAverage_eval_comp_C_mul_X, circleAverage_eval_comp_C_mul_X, mul_one,
    mul_div_cancel₀ _ hr.ne'] at h

/-- For `r ≤ 1 + γ / n` the mean of `|q| ^ p` on `|z| = r` is at most `e ^ (p γ)` times its mean on
the unit circle. -/
theorem circleAverage_norm_eval_rpow_le_exp_mul (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {γ r : ℝ} (hγ : 0 ≤ γ) (hr0 : 0 ≤ r) (hr : r ≤ 1 + γ / n) :
    Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 r ≤
      Real.exp (p * γ) * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : 0 ≤ Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total r 1 with h1 | h1
  · refine (monotoneOn_circleAverage_norm_rpow (R := 2) hp q.differentiable.differentiableOn
      ⟨hr0, by linarith⟩ ⟨zero_le_one, one_lt_two⟩ h1).trans ?_
    exact le_mul_of_one_le_left hI (Real.one_le_exp (by positivity))
  · refine (circleAverage_norm_eval_rpow_le_pow_mul hp hq h1).trans
      (mul_le_mul_of_nonneg_right ?_ hI)
    have h2 : r ^ n ≤ Real.exp γ := by
      have h3 : r ≤ Real.exp (γ / n) := hr.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
      calc r ^ n ≤ Real.exp (γ / n) ^ n := pow_le_pow_left₀ hr0 h3 n
        _ = Real.exp γ := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn0.ne']
    rw [mul_comm p, Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) h2 hp.le

/-- For `r ≥ n / (n + γ)` the mean of `|q| ^ p` on the unit circle is at most `e ^ (p γ)` times its
mean on `|z| = r`. With the previous lemma: for `n / (n + γ) ≤ r ≤ (n + γ) / n` the
means on `|z| = r` and on `|z| = 1` are comparable with constant `e ^ (γ p)`. -/
theorem circleAverage_norm_eval_rpow_one_le_exp_mul (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {γ r : ℝ} (hγ : 0 ≤ γ) (hr : n / (n + γ) ≤ r) :
    Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 ≤
      Real.exp (p * γ) * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 r := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hI : 0 ≤ Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 r :=
    Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total 1 r with h1 | h1
  · refine (monotoneOn_circleAverage_norm_rpow (R := r + 1) hp q.differentiable.differentiableOn
      ⟨zero_le_one, by linarith⟩ ⟨hr0.le, by linarith⟩ h1).trans ?_
    exact le_mul_of_one_le_left hI (Real.one_le_exp (by positivity))
  · refine (circleAverage_norm_eval_rpow_le_div_pow_mul hp hq hr0 h1).trans
      (mul_le_mul_of_nonneg_right ?_ hI)
    have h2 : (1 / r) ^ n ≤ Real.exp γ := by
      have h3 : 1 / r ≤ Real.exp (γ / n) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [div_le_iff₀ hr0]
        rw [div_le_iff₀ (by positivity)] at hr
        have : (γ / n + 1) * r = r * (n + γ) / n := by field_simp; ring
        rw [this, le_div_iff₀ hn0]
        linarith
      calc (1 / r) ^ n ≤ Real.exp (γ / n) ^ n := pow_le_pow_left₀ (by positivity) h3 n
        _ = Real.exp γ := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn0.ne']
    rw [mul_comm p, Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) h2 hp.le

private theorem circlePow_dilate_le_exp (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (n + 1) / n) :
    circlePow p (fun z ↦ q.eval (r * z)) ≤ Real.exp p * circlePow p (q.eval ·) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h := circleAverage_norm_eval_rpow_le_exp_mul hp hn hq zero_le_one hr0
    (hr.trans_eq (by field_simp))
  rw [mul_one, circleAverage_one_eq_circlePow p (q.eval ·), circleAverage_eq_circlePow,
    mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- A closed annulus centred at `0` is compact. -/
private theorem isCompact_annulus (a b : ℝ) : IsCompact {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz ↦ by simpa using hz.2

/-- The boundary of an annulus is a null set. -/
private theorem annulus_ae_eq (a b : ℝ) :
    ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} : Set ℂ) =ᵐ[volume] {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  have hs : ∀ r : ℝ, ∀ᵐ z : ℂ, ‖z‖ ≠ r := by
    intro r
    have h : volume (sphere (0 : ℂ) r) = 0 := Measure.addHaar_sphere _ _ _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz
    simpa using hz
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hs a, hs b] with z h1 h2
  exact ⟨fun h ↦ ⟨h.1.le, h.2.le⟩,
    fun h ↦ ⟨lt_of_le_of_ne h.1 h1.symm, lt_of_le_of_ne h.2 h2⟩⟩

/-- The integral of `|q|^p` over an annulus in polar coordinates. -/
private theorem setIntegral_annulus_norm_eval_rpow (hp : 0 ≤ p) (q : ℂ[X]) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ‖q.eval z‖ ^ p =
      ∫ r in a..b, r * circlePow p (fun z ↦ q.eval (r * z)) := by
  set g : ℂ → ℝ := fun z ↦ ‖q.eval z‖ ^ p with hg
  have hgc : Continuous g := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp
  have h := TauCeti.integral_annulus_eq_integral_circleMap (z₀ := 0) (f := g) ha hab
    (by simpa only [sub_zero] using
      hgc.continuousOn.integrableOn_compact (isCompact_annulus a b))
  simp only [sub_zero] at h
  rw [setIntegral_congr_set (annulus_ae_eq a b), h]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hP : Function.Periodic (fun θ ↦ g (circleMap 0 r θ)) (2 * π) :=
    (periodic_circleMap 0 r).comp g
  have h := hP.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at h
  change r • _ = r * _
  rw [h, smul_eq_mul]
  simp only [hg, circlePow, circleMap_zero_eq_mul_circleExp]

/-- The integral of `|q(r·)| ^ p` over the circle depends continuously on the radius. -/
private theorem continuous_circlePow_dilate (hp : 0 ≤ p) (q : ℂ[X]) :
    Continuous fun r : ℝ ↦ circlePow p (fun z ↦ q.eval (r * z)) := by
  have h : Continuous fun x : ℝ × ℝ ↦ ‖q.eval (x.1 * (Circle.exp x.2 : ℂ))‖ ^ p :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r θ : ℝ ↦ ‖q.eval (r * (Circle.exp θ : ℂ))‖ ^ p) h _ _

/-- The lower bound over the radii: the outer half `1 < r < 1 + 1 / n` of the annulus. -/
private theorem circlePow_div_le_integral_annulus (hp : 0 < p) (q : ℂ[X]) {n : ℕ}
    (hn0 : (0 : ℝ) < n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    circlePow p (q.eval ·) * (1 / n) ≤
      ∫ r in a..(1 + 1 / (n : ℝ)), r * circlePow p (fun z ↦ q.eval (r * z)) := by
  set b := 1 + 1 / (n : ℝ) with hb
  have hn2 : (0 : ℝ) < 1 / n := by positivity
  set I := circlePow p (q.eval ·)
  set J : ℝ → ℝ := fun r ↦ circlePow p (fun z ↦ q.eval (r * z))
  have hJ0 : ∀ r, 0 ≤ J r := fun r ↦ circlePow_nonneg _ _
  have hint : ∀ c d : ℝ, IntervalIntegrable (fun r ↦ r * J r) volume c d :=
    fun c d ↦ (continuous_id.mul (continuous_circlePow_dilate hp.le q)).intervalIntegrable c d
  have h1 : (∫ _ in (1 : ℝ)..b, I) ≤ ∫ r in (1 : ℝ)..b, r * J r := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hint _ _) fun r hr ↦ ?_
    have hmono := monotoneOn_circlePow (R := b + 1) hp (differentiableOn_eval q _)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) (b + 1) from ⟨zero_le_one, by linarith⟩)
      (show r ∈ Ico (0 : ℝ) (b + 1) from ⟨by linarith [hr.1], by linarith [hr.2]⟩) hr.1
    simp only [Complex.ofReal_one, one_mul] at hmono
    exact hmono.trans (le_mul_of_one_le_left (hJ0 r) hr.1)
  have h2 : (∫ r in (1 : ℝ)..b, r * J r) ≤ ∫ r in a..b, r * J r := by
    refine intervalIntegral.integral_mono_interval ha1 (by linarith) le_rfl ?_ (hint _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr ↦ ?_)
    exact mul_nonneg (ha0.trans hr.1.le) (hJ0 r)
  rw [intervalIntegral.integral_const, smul_eq_mul, show b - 1 = 1 / (n : ℝ) by
    rw [hb]; ring, mul_comm] at h1
  exact h1.trans h2

/-- The upper bound over the radii of the annulus. -/
private theorem integral_annulus_le_circlePow (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) :
    ∫ r in (1 - 1 / (n : ℝ))..(1 + 1 / (n : ℝ)), r * circlePow p (fun z ↦ q.eval (r * z)) ≤
      2 * (Real.exp p * circlePow p (q.eval ·)) * (2 / n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hn
  have hn2 : (0 : ℝ) < 1 / n := by positivity
  set a := 1 - 1 / (n : ℝ) with ha
  set b := 1 + 1 / (n : ℝ) with hb
  have ha0 : 0 ≤ a := by linarith
  have hab : a ≤ b := by linarith
  have h1 : (∫ r in a..b, r * circlePow p (fun z ↦ q.eval (r * z))) ≤
      ∫ _ in a..b, 2 * (Real.exp p * circlePow p (q.eval ·)) := by
    refine intervalIntegral.integral_mono_on hab
      ((continuous_id.mul (continuous_circlePow_dilate hp.le q)).intervalIntegrable _ _)
      intervalIntegrable_const fun r hr ↦ ?_
    have hr0 : 0 ≤ r := ha0.trans hr.1
    have hrb : r ≤ (n + 1) / n := by
      refine hr.2.trans_eq ?_
      rw [hb]
      field_simp
    exact mul_le_mul (by linarith [hr.2]) (circlePow_dilate_le_exp hp hn hq hr0 hrb)
      (circlePow_nonneg _ _) zero_le_two
  rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 2 / (n : ℝ) by
    rw [ha, hb]; ring, mul_comm] at h1
  exact h1

private theorem circlePow_annulus (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), 1 ≤ n → q.natDegree ≤ n →
      C⁻¹ * circlePow p (q.eval ·) ≤
          n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ∧
        n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ≤
          C * circlePow p (q.eval ·) := by
  refine ⟨4 * Real.exp p, by positivity, fun n q hn hq ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hn
  have hn2 : (0 : ℝ) < 1 / n := by positivity
  set a := 1 - 1 / (n : ℝ)
  set b := 1 + 1 / (n : ℝ)
  have ha0 : 0 ≤ a := by linarith
  have hab : a ≤ b := by linarith
  set I := circlePow p (q.eval ·)
  have hI0 : 0 ≤ I := circlePow_nonneg _ _
  set J : ℝ → ℝ := fun r ↦ circlePow p (fun z ↦ q.eval (r * z))
  set g : ℂ → ℝ := fun z ↦ ‖q.eval z‖ ^ p
  have hpolar : (∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z) = ∫ r in a..b, r * J r :=
    setIntegral_annulus_norm_eval_rpow hp.le q ha0 hab
  rw [hpolar]
  have hlow : I * (1 / n) ≤ ∫ r in a..b, r * J r :=
    circlePow_div_le_integral_annulus hp q hn0 ha0 (by linarith)
  have hup : (∫ r in a..b, r * J r) ≤ 2 * (Real.exp p * I) * (2 / n) :=
    integral_annulus_le_circlePow hp hn hq
  constructor
  · have h1 : I ≤ n * ∫ r in a..b, r * J r := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hlow hn0.le)
      field_simp
    refine le_trans ?_ h1
    refine mul_le_of_le_one_left hI0 (inv_le_one_of_one_le₀ ?_)
    linarith [Real.one_le_exp hp.le]
  · refine (mul_le_mul_of_nonneg_left hup hn0.le).trans_eq ?_
    field_simp
    ring

/-! ## The annulus -/

/-- The `p`-th power of the norm of a polynomial `q` of degree at most `n` on the unit circle is
comparable with `n` times the area integral of `|q| ^ p` over the annulus
`1 - 1 / n < |z| < 1 + 1 / n`, with a constant depending only on `p`. The area is Lebesgue measure,
without the factor `1 / π`, while the mean on the circle is normalized. -/
theorem exists_inv_mul_circleAverage_le_setIntegral_annulus_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ q : ℂ[X], q.natDegree ≤ n →
      C⁻¹ * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 ≤
          n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ∧
        n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ≤
          C * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := circlePow_annulus hp
  have h2π : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  refine ⟨2 * π * C, by positivity, fun n hn q hq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h n q hn hq
  rw [circleAverage_one_eq_circlePow]
  have hI : 0 ≤ circlePow p (q.eval ·) := circlePow_nonneg _ _
  refine ⟨le_trans ?_ h1, h2.trans_eq ?_⟩
  · rw [mul_inv, mul_comm (2 * π)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC.le)
    rw [← mul_assoc]
    have h3 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2π
    refine mul_le_of_le_one_left hI ?_
    nlinarith [inv_nonneg.2 Real.two_pi_pos.le]
  · field_simp

end AnalysisToolkit
