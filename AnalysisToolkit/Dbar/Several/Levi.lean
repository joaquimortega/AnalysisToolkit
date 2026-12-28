/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts and sub-mean values for the Levi form

## Main results

* `AnalysisToolkit.integral_mul_leviForm_eq_integral_leviForm_mul`: the Levi form is formally
  self-adjoint, for one `C²` factor with compact support.
* `AnalysisToolkit.le_circleAverage_of_re_leviForm_nonneg`: the sub-mean value inequality on
  circles for `C²` functions whose Levi form is nonnegative.

The inequality on circles does not use a maximum principle for the radial average: the circle
mean `m(r)` is differentiated under the integral, and `(r m'(r))' = r ∫ Δu ≥ 0`, so that `m`
increases on `[0, 1]`.

**Provenance.** MR2217685, `Levi.lean` (same author, Apache-2.0); now on any complex normed space
with Tau Ceti's `leviForm`, and the integration by parts is for both arguments of the form, from
Tau Ceti's integration by parts for second derivatives.
-/

public section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace AnalysisToolkit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem leviForm_eq_ofReal_add (f : V → ℝ) (x v w : V) :
    leviForm f x v w =
      (((fderiv ℝ (fderiv ℝ f) x v w +
          fderiv ℝ (fderiv ℝ f) x (I • v) (I • w)) / 4 : ℝ) : ℂ) +
        (((fderiv ℝ (fderiv ℝ f) x (I • v) w -
          fderiv ℝ (fderiv ℝ f) x v (I • w)) / 4 : ℝ) : ℂ) * I := by
  rw [← re_leviForm_apply, ← im_leviForm_apply, re_add_im]

/-- The integral of `(f₁ + f₂) / 4 + i (f₃ - f₄) / 4`, for real integrable functions. -/
private theorem integral_ofReal_add_ofReal_mul_I {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    ∫ x, ((((f₁ x + f₂ x) / 4 : ℝ) : ℂ) + (((f₃ x - f₄ x) / 4 : ℝ) : ℂ) * I) ∂μ =
      ((((∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ) / 4 : ℝ) : ℂ) +
        ((((∫ x, f₃ x ∂μ) - ∫ x, f₄ x ∂μ) / 4 : ℝ) : ℂ) * I := by
  have h₁₂ : Integrable (fun x ↦ (((f₁ x + f₂ x) / 4 : ℝ) : ℂ)) μ :=
    ((h₁.add h₂).div_const 4).ofReal
  have h₃₄ : Integrable (fun x ↦ (((f₃ x - f₄ x) / 4 : ℝ) : ℂ)) μ :=
    ((h₃.sub h₄).div_const 4).ofReal
  rw [integral_add h₁₂ (h₃₄.mul_const I), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_div, integral_div, integral_add h₁ h₂, integral_sub h₃ h₄]

section SecondDerivatives

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {U : Set V}
  {u χ : V → ℝ}

private theorem integrable_mul_fderiv_fderiv (hU : IsOpen U) (hu : ContinuousOn u U)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (a b : V) :
    Integrable (fun x ↦ u x * fderiv ℝ (fderiv ℝ χ) x a b) μ := by
  have hDχ : Continuous fun x ↦ fderiv ℝ (fderiv ℝ χ) x a b :=
    (((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  have hs' : tsupport (fun x ↦ fderiv ℝ (fderiv ℝ χ) x a b) ⊆ tsupport χ :=
    closure_minimal (fun x hx ↦ by
      by_contra h
      have h0 : χ =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 h
      exact hx (by simp [h0.fderiv.fderiv_eq])) (isClosed_tsupport χ)
  refine ((hu.mul hDχ.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans (hs'.trans hs))).integrable_of_hasCompactSupport ?_
  exact (HasCompactSupport.of_support_subset_isCompact hc.isCompact
    ((subset_tsupport _).trans hs')).mul_left

private theorem integrable_fderiv_fderiv_mul (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (a b : V) :
    Integrable (fun x ↦ fderiv ℝ (fderiv ℝ u) x a b * χ x) μ := by
  have hDu : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ u) x a b) U :=
    (((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
      le_rfl).clm_apply continuousOn_const).clm_apply continuousOn_const
  exact ((hDu.mul hχ.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

private theorem integral_mul_fderiv_fderiv_eq [FiniteDimensional ℂ V] (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (a b : V) :
    ∫ x, u x * fderiv ℝ (fderiv ℝ χ) x a b ∂μ =
      ∫ x, fderiv ℝ (fderiv ℝ u) x a b * χ x ∂μ := by
  have hu₂ : ∀ x ∈ tsupport χ, ContDiffAt ℝ 2 u x := fun x hx ↦
    hu.contDiffAt (hU.mem_nhds (hs hx))
  have h := integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply (μ := μ)
    (ContinuousLinearMap.mul ℝ ℝ) hu₂ hχ hc a b
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport χ
  · simp only [((hu₂ x hx).isSymmSndFDerivAt (by simp)).eq b a]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end SecondDerivatives

/-- **Integration by parts for the Levi form**: if `u` is `C²` on the open set `U` and `χ` is a
`C²` function with compact support in `U`, then `∫ u L_χ(v, w) = ∫ L_u(v, w) χ`, where `L` is
Tau Ceti's `leviForm`. -/
theorem integral_mul_leviForm_eq_integral_leviForm_mul [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {U : Set V}
    (hU : IsOpen U) {u χ : V → ℝ} (hu : ContDiffOn ℝ 2 u U) (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (v w : V) :
    ∫ x, (u x : ℂ) * leviForm χ x v w ∂μ = ∫ x, leviForm u x v w * χ x ∂μ := by
  have hi₁ (a b : V) : Integrable (fun x ↦ u x * fderiv ℝ (fderiv ℝ χ) x a b) μ :=
    integrable_mul_fderiv_fderiv hU hu.continuousOn hχ hc hs a b
  have hi₂ (a b : V) : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ u) x a b * χ x) μ :=
    integrable_fderiv_fderiv_mul hU hu hχ.continuous hc hs a b
  have hl (x : V) : (u x : ℂ) * leviForm χ x v w =
      (((u x * fderiv ℝ (fderiv ℝ χ) x v w +
          u x * fderiv ℝ (fderiv ℝ χ) x (I • v) (I • w)) / 4 : ℝ) : ℂ) +
        (((u x * fderiv ℝ (fderiv ℝ χ) x (I • v) w -
          u x * fderiv ℝ (fderiv ℝ χ) x v (I • w)) / 4 : ℝ) : ℂ) * I := by
    rw [leviForm_eq_ofReal_add]
    push_cast
    ring
  have hr (x : V) : leviForm u x v w * χ x =
      (((fderiv ℝ (fderiv ℝ u) x v w * χ x +
          fderiv ℝ (fderiv ℝ u) x (I • v) (I • w) * χ x) / 4 : ℝ) : ℂ) +
        (((fderiv ℝ (fderiv ℝ u) x (I • v) w * χ x -
          fderiv ℝ (fderiv ℝ u) x v (I • w) * χ x) / 4 : ℝ) : ℂ) * I := by
    rw [leviForm_eq_ofReal_add]
    push_cast
    ring
  simp only [hl, hr]
  rw [integral_ofReal_add_ofReal_mul_I (hi₁ _ _) (hi₁ _ _) (hi₁ _ _) (hi₁ _ _),
    integral_ofReal_add_ofReal_mul_I (hi₂ _ _) (hi₂ _ _) (hi₂ _ _) (hi₂ _ _)]
  simp only [integral_mul_fderiv_fderiv_eq hU hu hχ hc hs]

private theorem fderiv_fderiv_comp_line {u : V → ℝ} {z v : V} {t : ℂ}
    (hu : ContDiffAt ℝ 2 u (z + t • v)) (a b : ℂ) :
    fderiv ℝ (fderiv ℝ fun s : ℂ ↦ u (z + s • v)) t a b
      = fderiv ℝ (fderiv ℝ u) (z + t • v) (a • v) (b • v) := by
  set L : ℂ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℂ).smulRight v with hL
  have hline : ∀ s : ℂ, HasFDerivAt (fun s : ℂ ↦ z + s • v) L s := fun s ↦
    (L.hasFDerivAt.const_add z)
  have hcont : ContinuousAt (fun s : ℂ ↦ z + s • v) t := (hline t).continuousAt
  have hev : ∀ᶠ s in 𝓝 t, fderiv ℝ (fun s : ℂ ↦ u (z + s • v)) s
      = (fderiv ℝ u (z + s • v)).comp L := by
    filter_upwards [hcont.eventually (hu.eventually (by simp))] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp s (hline s)).fderiv
  have h1 : HasFDerivAt (fun s : ℂ ↦ fderiv ℝ u (z + s • v))
      ((fderiv ℝ (fderiv ℝ u) (z + t • v)).comp L) t :=
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp t
      (hline t)
  have h2 := h1.clm_comp (hasFDerivAt_const L t)
  rw [Filter.EventuallyEq.fderiv_eq hev, h2.fderiv]
  simp [hL]

private theorem hasDerivAt_circle_integral {r a b : ℝ} (hr : r ∈ Ioo a b) {G G' : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ioo a b ×ˢ univ))
    (hG' : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Ioo a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ θ, HasDerivAt (fun s ↦ G s θ) (G' s θ) s) :
    HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, G s θ)
      (∫ θ in (0 : ℝ)..2 * Real.pi, G' r θ) r := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_Ioo r hr
  have hsub : closedBall r (ε / 2) ⊆ Ioo a b :=
    (closedBall_subset_ball (by linarith)).trans hεs
  have hslice : ∀ H : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Ioo a b ×ˢ univ) →
      ∀ s ∈ Ioo a b, Continuous (H s) := fun H hH s hs ↦
    hH.comp_continuous (Continuous.prodMk_right s) fun θ ↦ ⟨hs, mem_univ _⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r (ε / 2)).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (hG'.mono (prod_mono hsub (subset_univ _)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (bound := fun _ ↦ C) (ball_mem_nhds r (half_pos hε)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact (hslice G hG s hs).aestronglyMeasurable
  · exact (hslice G hG r hr).intervalIntegrable _ _
  · exact (hslice G' hG' r hr).aestronglyMeasurable
  · exact .of_forall fun θ hθ s hs ↦
      hC (s, θ) ⟨ball_subset_closedBall hs, uIoc_subset_uIcc hθ⟩
  · exact .of_forall fun θ _ s hs ↦ hd s (hsub (ball_subset_closedBall hs)) θ

private theorem clm_rotate (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    B (cexp (θ * I)) (cexp (θ * I)) + B (I * cexp (θ * I)) (I * cexp (θ * I))
      = B 1 1 + B I I := by
  have h1 : cexp (θ * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    rw [exp_mul_I]
    simp [real_smul, ofReal_cos, ofReal_sin]
  have h2 : I * cexp (θ * I) = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • I := by
    rw [h1]
    simp only [real_smul, mul_add, mul_one, ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * I_mul_I
  rw [h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination (B 1 1 + B I I) * Real.cos_sq_add_sin_sq θ

private theorem le_of_circle_means {w : ℂ → ℝ} {ρ : ℝ} (hρ : 1 < ρ) {m1 m2 : ℝ → ℝ}
    (hm : ∀ r ∈ Ioo (-ρ) ρ,
      HasDerivAt (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, w (r • cexp (θ * I))) (m1 r) r)
    (hm1 : ∀ r ∈ Ioo (-ρ) ρ, HasDerivAt m1 (m2 r) r)
    (hflux : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ m1 r + r * m2 r) :
    2 * Real.pi * w 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, w (cexp (θ * I)) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ρ) ρ := fun r hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrm : MonotoneOn (fun r ↦ r * m1 r) (Icc 0 1) := by
    have hD : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ r * m1 r) (m1 r + r * m2 r) r :=
      fun r hr ↦ ((hasDerivAt_id' r).mul (hm1 r (hsub hr))).congr_deriv (by rw [one_mul])
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hD r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr ↦ hflux r (interior_subset hr))
  have hmono : MonotoneOn
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, w (r • cexp (θ * I))) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := m1) (convex_Icc 0 1)
      (fun r hr ↦ (hm r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hm r (hsub (interior_subset hr))).hasDerivWithinAt) (fun r hr ↦ ?_)
    rw [interior_Icc] at hr
    have h0 := hrm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hr) hr.1.le
    simp only [zero_mul] at h0
    exact nonneg_of_mul_nonneg_right h0 hr.1
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa using h01

private theorem norm_smul_cexp_lt {ρ r θ : ℝ} (hr : r ∈ Ioo (-ρ) ρ) :
    r • cexp (θ * I) ∈ ball (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff, norm_smul, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_lt]
  exact hr

private theorem hasDerivAt_cexp_mul_I (θ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ cexp (θ * I)) (I * cexp (θ * I)) θ := by
  have := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  simpa [mul_comm] using this

/-- The derivative in the angle of the tangential derivative `Dw(r e^{iθ}) (i e^{iθ})`. -/
private theorem hasDerivAt_fderiv_apply_circle {w : ℂ → ℝ} {r θ : ℝ}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) (r • cexp (θ * I))) :
    HasDerivAt (fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)) (I * cexp (θ * I)))
      (r * fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (I * cexp (θ * I)) (I * cexp (θ * I))
        - fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) θ := by
  have hA : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)))
      (fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (r • (I * cexp (θ * I)))) θ :=
    hw.hasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ ↦ r • cexp (θ * I)) θ
      ((hasDerivAt_cexp_mul_I θ).const_smul r)
  refine (hA.clm_apply ((hasDerivAt_cexp_mul_I θ).const_mul I)).congr_deriv ?_
  have hII : I * (I * cexp (θ * I)) = -cexp (θ * I) := by
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [hII, map_neg, map_smul, smul_apply, smul_eq_mul, sub_eq_add_neg]

/-- The flux identity: `(r m'(r))' = r ∫ Δw ≥ 0` for the circle means `m` of `w`. -/
private theorem circle_flux_nonneg {w : ℂ → ℝ} {ρ r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) (h0 : 0 ≤ r)
    (hw1 : ContDiffOn ℝ 1 (fderiv ℝ w) (ball 0 ρ))
    (hlap : ∀ θ : ℝ, 0 ≤ fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) 1 1
      + fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) I I) :
    0 ≤ (∫ θ in (0 : ℝ)..2 * Real.pi, fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)))
      + r * ∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I)) := by
  have hin : ∀ θ : ℝ, r • cexp (θ * I) ∈ ball (0 : ℂ) ρ := fun θ ↦ norm_smul_cexp_lt hr
  have hec : Continuous fun θ : ℝ ↦ cexp (θ * I) := by fun_prop
  have kI : Continuous fun θ : ℝ ↦ I * cexp (θ * I) := continuous_const.mul hec
  have k1 : Continuous fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)) :=
    hw1.continuousOn.comp_continuous (by fun_prop) hin
  have k2 : Continuous fun θ : ℝ ↦ fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) :=
    (hw1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp_continuous (by fun_prop) hin
  have i1 : Continuous fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)) :=
    k1.clm_apply hec
  have i2 : Continuous fun θ : ℝ ↦
      fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I)) :=
    (k2.clm_apply hec).clm_apply hec
  have i3 : Continuous fun θ : ℝ ↦
      fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (I * cexp (θ * I)) (I * cexp (θ * I)) :=
    (k2.clm_apply kI).clm_apply kI
  have hθ (θ : ℝ) := hasDerivAt_fderiv_apply_circle
    ((hw1.contDiffAt (isOpen_ball.mem_nhds (hin θ))).differentiableAt one_ne_zero)
  have hper : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (r * fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (I * cexp (θ * I)) (I * cexp (θ * I))
        - fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hθ θ)
      (((i3.const_mul r).sub i1).intervalIntegrable _ _)]
    have h2π : cexp ((2 * Real.pi : ℝ) * I) = cexp ((0 : ℝ) * I) := by
      simp [exp_two_pi_mul_I]
    rw [h2π, sub_self]
  rw [intervalIntegral.integral_sub ((i3.const_mul r).intervalIntegrable 0 (2 * Real.pi))
    (i1.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const_mul,
    sub_eq_zero] at hper
  rw [← hper, ← mul_add, ← intervalIntegral.integral_add (i3.intervalIntegrable _ _)
    (i2.intervalIntegrable _ _)]
  refine mul_nonneg h0 (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_)
  rw [add_comm, clm_rotate]
  exact hlap θ

/-- The derivative in the radius of the circle mean. -/
private theorem hasDerivAt_circle_mean {w : ℂ → ℝ} {ρ r : ℝ} (hw : ContDiffOn ℝ 1 w (ball 0 ρ))
    (hr : r ∈ Ioo (-ρ) ρ) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, w (r • cexp (θ * I)))
      (∫ θ in (0 : ℝ)..2 * Real.pi, fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) r := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ)
      (ball 0 ρ) := fun p hp ↦ norm_smul_cexp_lt hp.1
  have hpc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)).continuousOn
  have hec : ContinuousOn (fun p : ℝ × ℝ ↦ cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (p.2 * I)).continuousOn
  refine hasDerivAt_circle_integral (G := fun r θ ↦ w (r • cexp (θ * I)))
    (G' := fun r θ ↦ fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) hr
    (hw.continuousOn.comp hpc hmaps)
    (((hw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hpc hmaps).clm_apply hec)
    fun s hs θ ↦ ?_
  have hd : HasFDerivAt w (fderiv ℝ w (s • cexp (θ * I))) (s • cexp (θ * I)) :=
    ((hw.contDiffAt (isOpen_ball.mem_nhds (norm_smul_cexp_lt hs))).differentiableAt
      one_ne_zero).hasFDerivAt
  exact hd.comp_hasDerivAt (f := fun s : ℝ ↦ s • cexp (θ * I)) s
    (by simpa using (hasDerivAt_id s).smul_const (cexp (θ * I)))

/-- The second derivative in the radius of the circle mean. -/
private theorem hasDerivAt_circle_mean_deriv {w : ℂ → ℝ} {ρ r : ℝ}
    (hw : ContDiffOn ℝ 1 (fderiv ℝ w) (ball 0 ρ)) (hr : r ∈ Ioo (-ρ) ρ) :
    HasDerivAt
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)))
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I))) r := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ)
      (ball 0 ρ) := fun p hp ↦ norm_smul_cexp_lt hp.1
  have hpc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)).continuousOn
  have hec : ContinuousOn (fun p : ℝ × ℝ ↦ cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (p.2 * I)).continuousOn
  refine hasDerivAt_circle_integral
    (G := fun r θ ↦ fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)))
    (G' := fun r θ ↦ fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I)))
    hr ((hw.continuousOn.comp hpc hmaps).clm_apply hec)
    ((((hw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hpc hmaps).clm_apply
      hec).clm_apply hec) fun s hs θ ↦ ?_
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (s • cexp (θ * I)))
      (s • cexp (θ * I)) :=
    ((hw.contDiffAt (isOpen_ball.mem_nhds (norm_smul_cexp_lt hs))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hA : HasDerivAt (fun s : ℝ ↦ fderiv ℝ w (s • cexp (θ * I)))
      (fderiv ℝ (fderiv ℝ w) (s • cexp (θ * I)) (cexp (θ * I))) s :=
    hd.comp_hasDerivAt (f := fun s : ℝ ↦ s • cexp (θ * I)) s
      (by simpa using (hasDerivAt_id s).smul_const (cexp (θ * I)))
  simpa using hA.clm_apply (hasDerivAt_const s (cexp (θ * I)))

/-- A `C²` function on a neighbourhood of the closed unit disc with nonnegative Laplacian is at
the centre at most its mean on the unit circle. -/
private theorem circle_mean_le {w : ℂ → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hw : ContDiffOn ℝ 2 w (ball 0 ρ))
    (hlap : ∀ t : ℂ, ‖t‖ ≤ 1 → 0 ≤ fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I) :
    2 * Real.pi * w 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, w (cexp (θ * I)) := by
  have hw1 : ContDiffOn ℝ 1 (fderiv ℝ w) (ball 0 ρ) :=
    hw.fderiv_of_isOpen isOpen_ball (by norm_num)
  refine le_of_circle_means hρ
    (fun r hr ↦ hasDerivAt_circle_mean (hw.of_le one_le_two) hr)
    (fun r hr ↦ hasDerivAt_circle_mean_deriv hw1 hr) fun r hr ↦ ?_
  have hr' : r ∈ Ioo (-ρ) ρ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine circle_flux_nonneg hr' hr.1 hw1 fun θ ↦ hlap _ ?_
  rw [norm_smul, norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.1]
  exact hr.2

/-- **The sub-mean value inequality on circles** for functions with nonnegative Levi form: let `u`
be `C²` on the open set `U`, and let the closed disc `z + t v`, `‖t‖ ≤ 1`, be contained in `U`
and have `L_u(v, v) ≥ 0`. Then `u z` is at most the average of `u` on the circle `‖t‖ = 1`.
The converse, for smooth functions on `ℂⁿ`, is
`AnalysisToolkit.Pluripotential.IsSubmean.isSmoothPsh`. Tau Ceti's
`TauCeti.le_average_toSphere_of_laplacian_nonneg` is the sub-mean value inequality for averages
over spheres in any dimension, for functions with nonnegative Laplacian. -/
theorem le_circleAverage_of_re_leviForm_nonneg {U : Set V} (hU : IsOpen U) {u : V → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {z v : V} (hz : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • v ∈ U)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → 0 ≤ (leviForm u (z + t • v) v v).re) :
    u z ≤ Real.circleAverage (fun t : ℂ ↦ u (z + t • v)) 0 1 := by
  set V : Set ℂ := (fun t : ℂ ↦ z + t • v) ⁻¹' U
  have hVo : IsOpen V := hU.preimage (by fun_prop)
  have hzV : closedBall (0 : ℂ) 1 ⊆ V := fun t ht ↦ hz t (mem_closedBall_zero_iff.1 ht)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hVo hzV
  rw [thickening_closedBall hδ zero_le_one] at hδV
  set w : ℂ → ℝ := fun t ↦ u (z + t • v) with hw
  have hwV : ContDiffOn ℝ 2 w V :=
    hu.comp (by fun_prop : ContDiff ℝ 2 fun t : ℂ ↦ z + t • v).contDiffOn (fun t ht ↦ ht)
  have hwρ : ContDiffOn ℝ 2 w (ball 0 (δ + 1)) := hwV.mono hδV
  have hlap : ∀ t : ℂ, ‖t‖ ≤ 1 →
      0 ≤ fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I := by
    intro t ht
    have hD := fderiv_fderiv_comp_line (u := u) (z := z) (v := v) (t := t)
      (hu.contDiffAt (hU.mem_nhds (hz t ht)))
    rw [hw, hD, hD, one_smul]
    have := h t ht
    rw [re_leviForm_apply] at this
    linarith
  have key := circle_mean_le (by linarith : (1 : ℝ) < δ + 1) hwρ hlap
  have hw0 : w 0 = u z := by simp [hw]
  rw [hw0] at key
  have havg : Real.circleAverage (fun t : ℂ ↦ u (z + t • v)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, w (cexp (θ * I)) := by
    simp [Real.circleAverage_def, circleMap, hw]
  rw [havg]
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact key

end AnalysisToolkit
