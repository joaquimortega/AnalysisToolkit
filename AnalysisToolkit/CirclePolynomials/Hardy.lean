/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.CirclePolynomials.Basic
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# Hardy's monotonicity of the integral means on circles

The integral means `circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r`, `0 < p`, of a function `f` holomorphic
in a disc are nondecreasing functions of the radius `r`.

## Main results

* `monotoneOn_circleAverage_norm_rpow`.

## Implementation notes

The means `∫ |f(e^s e^{iθ})|^p dθ` satisfy a sub-mean-value inequality in `s`, from that of `|g|^p`
for `g w = f (e^w)`; a continuous function with this property is convex, and a convex function
bounded above on a left half line is nondecreasing.

**Provenance.** `MarcinkiewiczZygmund/Hardy.lean` of MR2312468 (same author, Apache-2.0). The means
are now `Real.circleAverage` on the circle of radius `r`; the logarithmic convexity was not ported.
Neither Mathlib nor Tau Ceti has the monotonicity of these means.
-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {p R : ℝ} {f : ℂ → ℂ}

/-! ## Auxiliary facts -/

/-- `∫₀^{2π} |f(e^{iθ})|^p dθ`, the form of the integral used in the proofs of this file. -/
private noncomputable def circlePow (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖f (Circle.exp θ)‖ ^ p

private theorem circleAverage_eq_circlePow (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = (2 * π)⁻¹ * circlePow p (fun z ↦ f (r * z)) := by
  simp only [Real.circleAverage_def, circleMap_zero_eq_mul_circleExp, smul_eq_mul, circlePow]

/-- The modulus of `r z` for `z` on the circle. -/
private theorem norm_mul_circle {r : ℝ} (hr : 0 ≤ r) (z : Circle) : ‖(r : ℂ) * z‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The sub-mean-value inequality at the centre of the disc. -/
private theorem circlePow_zero_le (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) {r : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    circlePow p (fun z ↦ f ((0 : ℝ) * z)) ≤ circlePow p (fun z ↦ f (r * z)) := by
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 R := by
    rw [abs_of_nonneg hr]
    exact closedBall_subset_ball hrR
  have han : AnalyticOnNhd ℂ f (closedBall 0 |r|) :=
    (hf.analyticOnNhd isOpen_ball).mono hsub
  have h := han.norm_rpow_le_circleAverage hp.le
  rw [Real.circleAverage_def, smul_eq_mul, le_inv_mul_iff₀ Real.two_pi_pos] at h
  simp only [circleMap_zero_eq_mul_circleExp] at h
  have h0 : circlePow p (fun z ↦ f ((0 : ℝ) * z)) = 2 * π * ‖f 0‖ ^ p := by
    simp [circlePow]
  rw [h0]
  exact h

/-- A function satisfying the sub-mean-value inequality on the horizontal direction is convex. -/
private theorem convexOn_of_le_average {H : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn H (Iio L))
    (hm : ∀ s ρ : ℝ, 0 < ρ → s + ρ < L →
      H s ≤ (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, H (s + ρ * Real.cos φ)) :
    ConvexOn ℝ (Iio L) H := by
  refine LinearOrder.convexOn_of_lt (convex_Iio L) fun c _ d hd' hcd a b ha hb hab ↦ ?_
  set α : ℝ := (H d - H c) / (d - c) with hα
  set k : ℝ → ℝ := fun x ↦ H x - (H c + α * (x - c)) with hk
  have hsub : Icc c d ⊆ Iio L := fun x hx ↦ lt_of_le_of_lt hx.2 hd'
  have hkc : ContinuousOn k (Icc c d) :=
    (hc.mono hsub).sub (by fun_prop)
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  have hk0 : k c = 0 := by simp [hk]
  have hk1 : k d = 0 := by
    simp only [hk, hα]
    field_simp
    ring
  have key : ∀ x ∈ Icc c d, k x ≤ 0 := by
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hcd.le) hkc
    intro x hx
    refine (hmax hx).trans ?_
    by_contra hM
    push Not at hM
    set S := Icc c d ∩ k ⁻¹' {k x₀}
    have hSc : IsCompact S :=
      isCompact_Icc.of_isClosed_subset
        (hkc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hSne : S.Nonempty := ⟨x₀, hx₀, rfl⟩
    have hs : sInf S ∈ S := hSc.sInf_mem hSne
    set s := sInf S
    have hks : k s = k x₀ := hs.2
    have hsc : c < s := by
      refine lt_of_le_of_ne hs.1.1 fun h ↦ ?_
      rw [← h, hk0] at hks
      exact hM.ne hks
    have hsd : s < d := by
      refine lt_of_le_of_ne hs.1.2 fun h ↦ ?_
      rw [h, hk1] at hks
      exact hM.ne hks
    set ρ := min (s - c) (d - s)
    have hρ : 0 < ρ := lt_min (sub_pos.2 hsc) (sub_pos.2 hsd)
    have hρ1 : ρ ≤ s - c := min_le_left _ _
    have hρ2 : ρ ≤ d - s := min_le_right _ _
    have hmem : ∀ φ : ℝ, s + ρ * Real.cos φ ∈ Icc c d := by
      intro φ
      have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hρ.le
      have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hρ.le
      constructor <;> linarith
    have hcont : Continuous fun φ ↦ k (s + ρ * Real.cos φ) :=
      hkc.comp_continuous (by fun_prop) hmem
    have hcontH : Continuous fun φ ↦ H (s + ρ * Real.cos φ) :=
      (hc.mono hsub).comp_continuous (by fun_prop) hmem
    have hlt : (∫ φ in (0 : ℝ)..2 * π, k (s + ρ * Real.cos φ)) <
        ∫ _ in (0 : ℝ)..2 * π, k x₀ := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.two_pi_pos hcont.continuousOn continuousOn_const
        (fun φ _ ↦ hmax (hmem φ)) ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
      have hπ : s + ρ * Real.cos π = s - ρ := by rw [Real.cos_pi]; ring
      rw [hπ]
      have hmem' : s - ρ ∈ Icc c d := by constructor <;> linarith
      refine lt_of_le_of_ne (hmax hmem') fun h ↦ ?_
      have : s ≤ s - ρ := csInf_le hSc.bddBelow ⟨hmem', h⟩
      linarith
    have heq : (∫ φ in (0 : ℝ)..2 * π, k (s + ρ * Real.cos φ)) =
        (∫ φ in (0 : ℝ)..2 * π, H (s + ρ * Real.cos φ)) - 2 * π * (H c + α * (s - c)) := by
      have h1 : (fun φ ↦ k (s + ρ * Real.cos φ)) = fun φ ↦
          H (s + ρ * Real.cos φ) - ((H c + α * (s - c)) + α * ρ * Real.cos φ) := by
        funext φ
        simp only [hk]
        ring
      rw [h1, intervalIntegral.integral_sub (hcontH.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_cos]
      simp
      ring
    have hsL : s + ρ < L := lt_of_le_of_lt (by linarith) hd'
    have h := hm s ρ hρ hsL
    rw [le_inv_mul_iff₀ Real.two_pi_pos] at h
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← hks] at hlt
    simp only [hk] at hlt
    linarith
  have hx : a * c + b * d ∈ Icc c d := by
    have ha' : a = 1 - b := by linarith
    have h1 := mul_nonneg hb.le (sub_pos.2 hcd).le
    have h2 := mul_nonneg ha.le (sub_pos.2 hcd).le
    subst ha'
    constructor <;> nlinarith
  have h := key _ hx
  simp only [hk, smul_eq_mul] at h ⊢
  have ha' : a = 1 - b := by linarith
  have h2 : α * (a * c + b * d - c) = b * (H d - H c) := by
    rw [hα, ha']
    field_simp
    ring
  rw [h2] at h
  subst ha'
  linarith

/-- The integrals of a function continuous in a left half plane, over the vertical segments of
length `2π`, depend continuously on the abscissa. -/
private theorem continuousOn_integral_vertical {U : ℂ → ℝ} {L : ℝ}
    (hU : ContinuousOn U {w : ℂ | w.re < L}) :
    ContinuousOn (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..2 * π, U (s + θ * Complex.I)) (Iio L) := by
  intro s₀ hs₀
  obtain ⟨s₁, h01, h1⟩ := exists_between (show s₀ < L from hs₀)
  have hV : Continuous fun q : ℝ × ℝ ↦ U ((min q.1 s₁ : ℝ) + q.2 * Complex.I) := by
    refine hU.comp_continuous (by fun_prop) fun q ↦ ?_
    simpa using Or.inr h1
  have hW : Continuous fun s : ℝ ↦
      ∫ θ in (0 : ℝ)..2 * π, U ((min s s₁ : ℝ) + θ * Complex.I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s θ : ℝ ↦ U ((min s s₁ : ℝ) + θ * Complex.I)) hV _ _
  refine (hW.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Iio_mem_nhds h01] with s hs
  rw [min_eq_left (le_of_lt hs)]

/-- The means `s ↦ ∫ |f(e^s e^{iθ})|^p dθ` are convex. -/
private theorem convexOn_circlePow_exp (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hR : 0 < R) :
    ConvexOn ℝ (Iio (Real.log R)) (fun s ↦ circlePow p (fun z ↦ f (Real.exp s * z))) := by
  set g : ℂ → ℂ := fun w ↦ f (Complex.exp w) with hg
  set U : ℂ → ℝ := fun w ↦ ‖g w‖ ^ p with hU
  have hexp : ∀ w : ℂ, w.re < Real.log R → Complex.exp w ∈ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hR).1 hw
  have hDopen : IsOpen {w : ℂ | w.re < Real.log R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hgd : DifferentiableOn ℂ g {w : ℂ | w.re < Real.log R} :=
    hf.comp Complex.differentiable_exp.differentiableOn hexp
  have hUc : ContinuousOn U {w : ℂ | w.re < Real.log R} :=
    hgd.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hUval : ∀ s θ : ℝ,
      U (s + θ * Complex.I) = ‖f (Real.exp s * Circle.exp θ)‖ ^ p := by
    intro s θ
    have h1 : Complex.exp (s + θ * Complex.I) = Real.exp s * (Circle.exp θ : ℂ) := by
      rw [Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]
    simp only [hU, hg, h1]
  set H : ℝ → ℝ := fun s ↦ circlePow p (fun z ↦ f (Real.exp s * z)) with hH
  have hHU : ∀ s : ℝ, H s = ∫ θ in (0 : ℝ)..2 * π, U (s + θ * Complex.I) := by
    intro s
    simp only [hH, circlePow, hUval]
  have hper : ∀ x c : ℝ, (∫ θ in (0 : ℝ)..2 * π, U (x + (θ + c : ℝ) * Complex.I)) = H x := by
    intro x c
    have hP : Function.Periodic (fun θ : ℝ ↦ U (x + θ * Complex.I)) (2 * π) := by
      intro θ
      simp only [hUval, Circle.periodic_exp θ]
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ U (x + θ * Complex.I)) c,
      hHU, zero_add, add_comm (2 * π) c, hP.intervalIntegral_add_eq c 0, zero_add]
  have hHc : ContinuousOn H (Iio (Real.log R)) :=
    (continuousOn_integral_vertical hUc).congr fun s _ ↦ hHU s
  refine convexOn_of_le_average hHc fun s ρ hρ hsρ ↦ ?_
  have hre : ∀ θ φ : ℝ, (circleMap (s + θ * Complex.I) ρ φ).re = s + ρ * Real.cos φ := by
    intro θ φ
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have hlt : ∀ φ : ℝ, s + ρ * Real.cos φ < Real.log R := by
    intro φ
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hρ.le
    linarith
  have hW : Continuous fun q : ℝ × ℝ ↦ U (circleMap (s + q.1 * Complex.I) ρ q.2) := by
    refine hUc.comp_continuous (by unfold circleMap; fun_prop) fun q ↦ ?_
    change (circleMap _ _ _).re < _
    rw [hre]
    exact hlt _
  have hsub : ∀ θ : ℝ, U (s + θ * Complex.I) ≤
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ) := by
    intro θ
    have han : AnalyticOnNhd ℂ g (closedBall (s + θ * Complex.I) |ρ|) := by
      refine (hgd.analyticOnNhd hDopen).mono fun w hw ↦ ?_
      rw [mem_closedBall, dist_eq_norm, abs_of_pos hρ] at hw
      have h := (Complex.re_le_norm _).trans hw
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
        add_zero] at h
      change w.re < Real.log R
      linarith
    exact han.norm_rpow_le_circleAverage hp.le
  have hinner : Continuous fun θ : ℝ ↦
      ∫ φ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ : ℝ ↦ U (circleMap (s + θ * Complex.I) ρ φ)) hW _ _
  have hleft : Continuous fun θ : ℝ ↦ U (s + θ * Complex.I) := by
    refine hUc.comp_continuous (by fun_prop) fun θ ↦ ?_
    simpa using (by linarith : s < Real.log R)
  have h1 : H s ≤ ∫ θ in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ) := by
    rw [hHU]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le (hleft.intervalIntegrable _ _)
      ((hinner.const_mul _).intervalIntegrable _ _) fun θ _ ↦ hsub θ
  have hswap : (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
        U (circleMap (s + θ * Complex.I) ρ φ)) =
      ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π,
        U (circleMap (s + θ * Complex.I) ρ φ) := by
    refine intervalIntegral_intervalIntegral_swap ?_
    exact hW.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      |>.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral.integral_const_mul, hswap] at h1
  have h2 : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ)) =
      H (s + ρ * Real.cos φ) := by
    intro φ
    rw [← hper (s + ρ * Real.cos φ) (ρ * Real.sin φ)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    rw [circleMap, Complex.exp_mul_I]
    push_cast
    ring
  simp only [h2] at h1
  exact h1

private theorem monotoneOn_circlePow (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    MonotoneOn (fun r : ℝ ↦ circlePow p (fun z ↦ f (r * z))) (Ico 0 R) := by
  intro r hr r' hr' hrr'
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    exact circlePow_zero_le hp hf hr'.1 hr'.2
  rcases hrr'.eq_or_lt with h | hrr
  · rw [h]
  have hr'0 : 0 < r' := h0.trans hrr
  have hR : 0 < R := hr'0.trans hr'.2
  set H : ℝ → ℝ := fun s ↦ circlePow p (fun z ↦ f (Real.exp s * z)) with hH
  have hconv : ConvexOn ℝ (Iio (Real.log R)) H :=
    convexOn_circlePow_exp hp hf hR
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ p) (closedBall 0 r') :=
    (hf.continuousOn.mono (closedBall_subset_ball hr'.2)).norm.rpow_const fun _ _ ↦ Or.inr hp.le
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn hcont
  have hbd : ∀ u ≤ Real.log r', H u ≤ B * (2 * π) := by
    intro u hu
    have hu' : Real.exp u ≤ r' := (Real.le_log_iff_exp_le hr'0).1 hu
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := B)
      (f := fun θ ↦ ‖f (Real.exp u * Circle.exp θ)‖ ^ p) fun θ _ ↦ by
        refine hB _ ?_
        rw [mem_closedBall_zero_iff, norm_mul_circle (Real.exp_pos u).le]
        exact hu'
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    exact (le_abs_self _).trans h
  have hst : Real.log r < Real.log r' := Real.log_lt_log h0 hrr
  have htR : Real.log r' < Real.log R := Real.log_lt_log hr'0 hr'.2
  have key : H (Real.log r) ≤ H (Real.log r') := by
    by_contra hcon
    push Not at hcon
    set s := Real.log r
    set t := Real.log r'
    set m := (H s - H t) / (t - s) with hm
    have hm0 : 0 < m := div_pos (sub_pos.2 hcon) (sub_pos.2 hst)
    set d := (|B * (2 * π) - H s| + 1) / m with hd
    have hd0 : 0 < d := by positivity
    have hu : s - d < s := by linarith
    have h := hconv.slope_mono_adjacent (x := s - d) (y := s) (z := t)
      (show s - d < Real.log R by linarith) htR hu hst
    have h1 : (H t - H s) / (t - s) = -m := by rw [hm, ← neg_div, neg_sub]
    rw [h1, sub_sub_cancel, div_le_iff₀ hd0] at h
    have h2 : m * d = |B * (2 * π) - H s| + 1 := by
      rw [hd]
      field_simp
    have h3 := hbd (s - d) (by linarith)
    have h4 := le_abs_self (B * (2 * π) - H s)
    linarith
  simpa only [hH, Real.exp_log h0, Real.exp_log hr'0] using key

/-! ## Monotonicity -/

/-- **Hardy's monotonicity theorem**: the integral means of `|f| ^ p` on the circles of radius `r`,
`f` holomorphic in the disc of radius `R`, are nondecreasing for `r ∈ [0, R)`. -/
theorem monotoneOn_circleAverage_norm_rpow (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    MonotoneOn (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0) (Ico 0 R) := by
  intro r hr r' hr' h
  rw [circleAverage_eq_circlePow, circleAverage_eq_circlePow]
  exact mul_le_mul_of_nonneg_left (monotoneOn_circlePow hp hf hr hr' h) (by positivity)

end AnalysisToolkit
