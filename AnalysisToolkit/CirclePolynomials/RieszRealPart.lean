/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.CirclePolynomials.Basic
public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# A holomorphic polynomial is controlled by its real part in `L^p`, `1 < p ≤ 2`

The first half of M. Riesz's theorem: if `F(0)` is real then `‖F‖_p^p ≤ 2 / (p - 1) ‖Re F‖_p^p` on
the unit circle.

## Main results

* `circleAverage_norm_eval_rpow_le_re`.

## Implementation notes

The inequality comes from the submean property of
`((Re w)² + ε) ^ (p/2) - (p-1)/2 (|w|² + ε) ^ (p/2)` composed with `F`. The limit `ε → 0` only uses
the subadditivity of `t ↦ t ^ (p/2)`.

**Provenance.** `MarcinkiewiczZygmund/Riesz.lean` of MR2312468 (same author, Apache-2.0), with
`Real.circleAverage` in the statements.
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

open Laplacian in
/-- The submean property of a `C²` function with nonnegative Laplacian. -/
private theorem le_circleAverage_of_laplacian_nonneg {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (h : ∀ x, 0 ≤ Δ u x) :
    u 0 ≤ Real.circleAverage u 0 1 := by
  obtain ⟨v, hv, hvc, hve⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : ℂ)) (r := 1)
      (g := u) hu.continuous.continuousOn
  have h1 := (hu.contDiffOn.subharmonicOn_of_laplacian_nonneg isOpen_ball
    (fun x _ ↦ h x)).le_of_le_sphere (c := (0 : ℂ)) (r := 1) hu.continuous.continuousOn hv hvc
    (fun x hx ↦ (hve hx).ge) 0 (by simp)
  refine h1.trans_eq ?_
  have h2 : InnerProductSpace.HarmonicContOnCl v (ball (0 : ℂ) |1|) := by
    rw [abs_one]
    exact ⟨hv, by rwa [closure_ball _ one_ne_zero]⟩
  rw [← h2.circleAverage_eq]
  exact Real.circleAverage_congr_sphere (by simpa using hve)

open Laplacian in
/-- The composition with a polynomial keeps the sign of the Laplacian. -/
private theorem laplacian_comp_eval_nonneg {G : ℂ → ℝ} (hG : ContDiff ℝ 2 G)
    (h : ∀ x, 0 ≤ Δ G x) (F : ℂ[X]) (x : ℂ) :
    0 ≤ Δ (G ∘ fun z ↦ F.eval z) x := by
  rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hG.contDiffAt
    (F.differentiable.contDiff).contDiffAt]
  exact smul_nonneg (by positivity) (h _)

open Laplacian InnerProductSpace in
/-- The Laplacian of `(q + ε) ^ s`. -/
private theorem laplacian_add_const_rpow {q : ℂ → ℝ} (hq : ContDiff ℝ 2 q) (hq0 : ∀ w, 0 ≤ q w)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) (w : ℂ) :
    ContDiff ℝ 2 (fun z ↦ (q z + ε) ^ s) ∧
    Δ (fun z ↦ (q z + ε) ^ s) w =
      s * (s - 1) * (q w + ε) ^ (s - 2) * ‖gradient q w‖ ^ 2 + s * (q w + ε) ^ (s - 1) * Δ q w := by
  have hp (w) : 0 < q w + ε := by linarith [hq0 w]
  refine ⟨(hq.add contDiff_const).rpow_const_of_ne fun z ↦ (hp z).ne', ?_⟩
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t + ε) ^ s) (q w) :=
    (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (hp w).ne'
  have d1 (s' t : ℝ) (ht : 0 < t + ε) :
      HasDerivAt (fun t : ℝ ↦ (t + ε) ^ s') (s' * (t + ε) ^ (s' - 1)) t := by
    simpa using ((hasDerivAt_id t).add_const ε).rpow_const (p := s') (Or.inl ht.ne')
  have e1 : deriv (fun t : ℝ ↦ (t + ε) ^ s) =ᶠ[nhds (q w)] fun t ↦ s * (t + ε) ^ (s - 1) := by
    filter_upwards [lt_mem_nhds (show -ε < q w by linarith [hp w])] with t ht
    exact (d1 s t (by linarith)).deriv
  have := ContDiffAt.laplacian_comp hF hq.contDiffAt
  rw [Function.comp_def] at this
  rw [this, e1.deriv_eq, e1.self_of_nhds, ((d1 (s - 1) _ (hp w)).const_mul s).deriv]
  rw [show s - 1 - 1 = s - 2 by ring]; ring

open Laplacian InnerProductSpace in
/-- The Laplacian of `(Re w) ^ 2`, and the norm of its gradient. -/
private theorem laplacian_re_sq (w : ℂ) :
    ‖gradient (fun z : ℂ ↦ z.re ^ 2) w‖ ^ 2 = 4 * w.re ^ 2 ∧
      Δ (fun z : ℂ ↦ z.re ^ 2) w = 2 := by
  have d1 (z : ℂ) : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa using (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have d2 : HasFDerivAt (fun z : ℂ ↦ (2 * z.re) • Complex.reCLM)
      (((2 : ℝ) • Complex.reCLM).smulRight Complex.reCLM) w :=
    ((Complex.reCLM.hasFDerivAt (x := w)).const_mul 2).smul_const Complex.reCLM
  constructor
  · rw [gradient, LinearIsometryEquiv.norm_map, (d1 w).fderiv, norm_smul, Complex.reCLM_norm,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · have e : fderiv ℝ (fun z : ℂ ↦ z.re ^ 2) = fun z ↦ (2 * z.re) • Complex.reCLM :=
      funext fun z ↦ (d1 z).fderiv
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply, e, d2.fderiv]

open Laplacian in
/-- The norm of the gradient and the Laplacian of `‖w‖ ^ 2`. -/
private theorem laplacian_norm_sq_complex (w : ℂ) :
    ‖gradient (fun z : ℂ ↦ ‖z‖ ^ 2) w‖ ^ 2 = 4 * ‖w‖ ^ 2 ∧
      Δ (fun z : ℂ ↦ ‖z‖ ^ 2) w = 4 := by
  constructor
  · rw [gradient, LinearIsometryEquiv.norm_map, fderiv_norm_sq_apply,
      ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
    norm_num
    ring
  · rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
    norm_num

open Laplacian in
/-- The function `G` of the proof of Riesz's theorem has a nonnegative Laplacian. -/
private theorem exists_rieszAux (hp : 1 < p) (hp2 : p ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (fun w : ℂ ↦ (w.re ^ 2 + ε) ^ (p / 2) - (p - 1) / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2)) ∧
      ∀ w, 0 ≤ Δ
        (fun w : ℂ ↦ ((w.re ^ 2 + ε) ^ (p / 2) - (p - 1) / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2) : ℝ))
        w := by
  have hre : ContDiff ℝ 2 (fun z : ℂ ↦ z.re ^ 2) := Complex.reCLM.contDiff.pow 2
  have h1 := fun w ↦ laplacian_add_const_rpow hre (fun z ↦ sq_nonneg _) hε (p / 2) w
  have h2 := fun w ↦ laplacian_add_const_rpow (q := fun z : ℂ ↦ ‖z‖ ^ 2) (contDiff_norm_sq ℝ)
    (fun z ↦ sq_nonneg _) hε (p / 2) w
  have c1 := (h1 0).1
  have c2 := (h2 0).1
  refine ⟨c1.sub (contDiff_const.mul c2), fun w ↦ ?_⟩
  have e : (fun w : ℂ ↦ (w.re ^ 2 + ε) ^ (p / 2) - (p - 1) / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2)) =
      (fun w : ℂ ↦ (w.re ^ 2 + ε) ^ (p / 2)) -
        ((p - 1) / 2) • fun w : ℂ ↦ (‖w‖ ^ 2 + ε) ^ (p / 2) := by
    ext z; simp
  have c3 : ContDiffAt ℝ 2 (((p - 1) / 2) • fun w : ℂ ↦ (‖w‖ ^ 2 + ε) ^ (p / 2)) w :=
    ContDiffAt.const_smul ((p - 1) / 2) c2.contDiffAt
  rw [e, (c1.contDiffAt).laplacian_sub c3,
    InnerProductSpace.laplacian_smul _ c2.contDiffAt, smul_eq_mul, (h1 w).2, (h2 w).2,
    (laplacian_re_sq w).1, (laplacian_re_sq w).2, (laplacian_norm_sq_complex w).1,
    (laplacian_norm_sq_complex w).2]
  have hx : 0 < w.re ^ 2 + ε := by positivity
  have hr : 0 < ‖w‖ ^ 2 + ε := by positivity
  have hxr : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hmono : (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) ≤ (w.re ^ 2 + ε) ^ (p / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
  have ex : (w.re ^ 2 + ε) ^ (p / 2 - 1) = (w.re ^ 2 + ε) ^ (p / 2 - 2) * (w.re ^ 2 + ε) := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have er : (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) = (‖w‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖w‖ ^ 2 + ε) := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  have A : p * (p - 1) * (w.re ^ 2 + ε) ^ (p / 2 - 1) ≤
      p / 2 * (p / 2 - 1) * (w.re ^ 2 + ε) ^ (p / 2 - 2) * (4 * w.re ^ 2) +
        p / 2 * (w.re ^ 2 + ε) ^ (p / 2 - 1) * 2 := by
    rw [ex]
    have : 0 ≤ p * (2 - p) * (w.re ^ 2 + ε) ^ (p / 2 - 2) * ε :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg hx.le _)) hε.le
    linear_combination this
  have B : p / 2 * (p / 2 - 1) * (‖w‖ ^ 2 + ε) ^ (p / 2 - 2) * (4 * ‖w‖ ^ 2) +
      p / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) * 4 ≤ 2 * p * (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) := by
    rw [er]
    have : 0 ≤ p * (2 - p) * (‖w‖ ^ 2 + ε) ^ (p / 2 - 2) * ‖w‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg hr.le _)) (sq_nonneg _)
    linear_combination this
  have C := mul_le_mul_of_nonneg_left B (show (0 : ℝ) ≤ (p - 1) / 2 by linarith)
  have D := mul_le_mul_of_nonneg_left hmono
    (show (0 : ℝ) ≤ p * (p - 1) by exact mul_nonneg (by linarith) (by linarith))
  rw [sub_nonneg]
  exact C.trans (le_trans (by linear_combination D) A)

open Laplacian in
/-- The submean inequality over the circle for `G ∘ F`, with `F` a polynomial. -/
private theorem two_pi_mul_le_integral_comp_eval {G : ℂ → ℝ} (hG : ContDiff ℝ 2 G)
    (h : ∀ x, 0 ≤ Δ G x) (F : ℂ[X]) :
    2 * π * G (F.eval 0) ≤ ∫ θ in (0 : ℝ)..2 * π, G (F.eval (Circle.exp θ : ℂ)) := by
  have hu : ContDiff ℝ 2 (G ∘ fun z ↦ F.eval z) :=
    hG.comp ((F.differentiable.contDiff (n := 2)).restrict_scalars ℝ)
  have := le_circleAverage_of_laplacian_nonneg hu (laplacian_comp_eval_nonneg hG h F)
  have e : (fun θ ↦ (G ∘ fun z ↦ F.eval z) (circleMap 0 1 θ)) =
      fun θ ↦ G (F.eval (Circle.exp θ : ℂ)) := by
    funext θ
    simp [circleMap_zero, Circle.coe_exp]
  rw [Real.circleAverage_def, e, smul_eq_mul, le_inv_mul_iff₀ Real.two_pi_pos] at this
  exact this

/-- The regularized integral of the real part exceeds the integral itself by at most
`2π ε ^ (p / 2)`. -/
private theorem integral_re_sq_add_rpow_le (hp : 0 < p) (hp2 : p ≤ 2) (F : ℂ[X]) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∫ θ in (0 : ℝ)..2 * π, ((F.eval (Circle.exp θ : ℂ)).re ^ 2 + ε) ^ (p / 2) ≤
      circlePow p (fun z ↦ ((F.eval z).re : ℂ)) + 2 * π * ε ^ (p / 2) := by
  have hp0 : 0 ≤ p / 2 := by linarith
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (p / 2) = a ^ p := by
    rw [← Real.rpow_natCast_mul ha]; congr 1; push_cast; ring
  have hF' := continuous_eval_circleExp F
  have i1 : Continuous fun θ : ℝ ↦ ((F.eval (Circle.exp θ : ℂ)).re ^ 2 + ε) ^ (p / 2) :=
    (((Complex.continuous_re.comp hF').pow 2).add continuous_const).rpow_const
      fun _ ↦ Or.inr hp0
  have ire : Continuous fun θ : ℝ ↦ ‖(((F.eval (Circle.exp θ : ℂ)).re : ℝ) : ℂ)‖ ^ p :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hF')).norm.rpow_const
      fun _ ↦ Or.inr hp.le
  have : 2 * π * ε ^ (p / 2) = ∫ _ in (0 : ℝ)..2 * π, ε ^ (p / 2) := by simp
  rw [this, circlePow, ← intervalIntegral.integral_add (ire.intervalIntegrable _ _)
    intervalIntegrable_const]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (i1.intervalIntegrable _ _)
    ((ire.add continuous_const).intervalIntegrable _ _) fun θ _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, ← hpow _ (abs_nonneg _), sq_abs]
  exact Real.rpow_add_le_add_rpow (sq_nonneg _) hε hp0 (by linarith)

private theorem circlePow_le_circlePow_re (hp : 1 < p) (hp2 : p ≤ 2) (F : ℂ[X])
    (hF : (F.eval 0).im = 0) :
    circlePow p (F.eval ·) ≤
      2 / (p - 1) * circlePow p (fun z ↦ ((F.eval z).re : ℂ)) := by
  have hc : 0 < (p - 1) / 2 := by linarith
  have hp0 : 0 ≤ p / 2 := by linarith
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (p / 2) = a ^ p := by
    rw [← Real.rpow_natCast_mul ha]; congr 1; push_cast; ring
  have hF' := continuous_eval_circleExp F
  have key (ε : ℝ) (hε : 0 < ε) : (p - 1) / 2 * circlePow p (F.eval ·) ≤
      circlePow p (fun z ↦ ((F.eval z).re : ℂ)) + 2 * π * ε ^ (p / 2) := by
    obtain ⟨hG, hΔ⟩ := exists_rieszAux hp hp2 hε
    have h := two_pi_mul_le_integral_comp_eval hG hΔ F
    have h0 : 0 ≤ ((F.eval 0).re ^ 2 + ε) ^ (p / 2) -
        (p - 1) / 2 * (‖F.eval 0‖ ^ 2 + ε) ^ (p / 2) := by
      have : ‖F.eval 0‖ ^ 2 = (F.eval 0).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hF]; ring
      rw [this, sub_nonneg]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have i1 : Continuous fun θ : ℝ ↦ ((F.eval (Circle.exp θ : ℂ)).re ^ 2 + ε) ^ (p / 2) :=
      (((Complex.continuous_re.comp hF').pow 2).add continuous_const).rpow_const
        fun _ ↦ Or.inr hp0
    have i2 : Continuous fun θ : ℝ ↦ (‖F.eval (Circle.exp θ : ℂ)‖ ^ 2 + ε) ^ (p / 2) :=
      ((hF'.norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr hp0
    have h' := (mul_nonneg Real.two_pi_pos.le h0).trans h
    rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _)
      ((i2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      sub_nonneg] at h'
    have l1 : circlePow p (F.eval ·) ≤
        ∫ θ in (0 : ℝ)..2 * π, (‖F.eval (Circle.exp θ : ℂ)‖ ^ 2 + ε) ^ (p / 2) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_norm_eval_rpow (by linarith) F _ _) (i2.intervalIntegrable _ _)
        fun θ _ ↦ ?_
      rw [← hpow _ (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp0
    have l2 := integral_re_sq_add_rpow_le (by linarith : 0 < p) hp2 F hε.le
    exact (mul_le_mul_of_nonneg_left l1 hc.le).trans (h'.trans l2)
  have lim : Tendsto (fun ε : ℝ ↦ circlePow p (fun z ↦ ((F.eval z).re : ℂ)) +
      2 * π * ε ^ (p / 2)) (𝓝[>] 0) (𝓝 (circlePow p (fun z ↦ ((F.eval z).re : ℂ)))) := by
    have : Tendsto (fun ε : ℝ ↦ ε ^ (p / 2)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (p / 2) (Or.inr hp0)).tendsto
      rwa [Real.zero_rpow (by linarith : p / 2 ≠ 0)] at this
    simpa using ((this.const_mul (2 * π)).const_add
      (circlePow p (fun z ↦ ((F.eval z).re : ℂ)))).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linear_combination 2 * h

/-! ## Statements with circle averages -/

/-- A holomorphic polynomial `F` with `F(0)` real is controlled in `L^p` of the circle by its real
part, `1 < p ≤ 2`, with constant `2 / (p - 1)` for the `p`-th powers. The value `F(0)` must be real:
the constant `F = i` has real part `0`. -/
theorem circleAverage_norm_eval_rpow_le_re (hp : 1 < p) (hp2 : p ≤ 2) (F : ℂ[X])
    (hF : (F.eval 0).im = 0) :
    Real.circleAverage (fun z ↦ ‖F.eval z‖ ^ p) 0 1 ≤
      2 / (p - 1) * Real.circleAverage (fun z ↦ |(F.eval z).re| ^ p) 0 1 := by
  have h := circleAverage_eq_circlePow p (fun z ↦ ((F.eval z).re : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  rw [h, circleAverage_eq_circlePow p (F.eval ·), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (circlePow_le_circlePow_re hp hp2 F hF) (by positivity)

end AnalysisToolkit
