/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Integration by parts and sub-mean values for the Levi form

## Main results

* `AnalysisToolkit.integral_mul_leviForm_eq_integral_leviForm_mul`: the Levi form is formally
  self-adjoint, for one `C²` factor with compact support.
* `AnalysisToolkit.le_circleAverage_of_re_leviForm_nonneg`: the sub-mean value inequality on
  circles for `C²` functions whose Levi form is nonnegative.

The inequality on circles is proved by comparison with the solution of the Dirichlet problem in the
disc, which Tau Ceti has.

**Provenance.** MR2217685, `Levi.lean` (same author, Apache-2.0); now on any complex normed space
with Tau Ceti's `leviForm`, and the integration by parts is for both arguments of the form, from
Tau Ceti's integration by parts for second derivatives.
-/

public section

open MeasureTheory Metric Set Complex Filter Topology TauCeti InnerProductSpace
open scoped ENNReal NNReal ContDiff ComplexConjugate Laplacian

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
Tau Ceti's `leviForm`. (If the space is not finite dimensional then `χ = 0`.) -/
theorem integral_mul_leviForm_eq_integral_leviForm_mul
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {U : Set V}
    (hU : IsOpen U) {u χ : V → ℝ} (hu : ContDiffOn ℝ 2 u U) (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (v w : V) :
    ∫ x, (u x : ℂ) * leviForm χ x v w ∂μ = ∫ x, leviForm u x v w * χ x ∂μ := by
  rcases hc.eq_zero_or_finiteDimensional (𝕜 := ℂ) hχ.continuous with rfl | _
  · simp [leviForm_eq_ofReal_add]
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

/-- A `C²` function on a neighbourhood of the closed unit disc with nonnegative Laplacian on the
open disc is at the centre at most its mean on the unit circle. The function is at most the solution
of the Dirichlet problem in the disc with the same boundary values. -/
private theorem le_circleAverage_of_laplacian_nonneg {w : ℂ → ℝ} {U : Set ℂ}
    (hU : closedBall 0 1 ⊆ U) (hw : ContDiffOn ℝ 2 w U) (h : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ Δ w t) :
    w 0 ≤ Real.circleAverage w 0 1 := by
  have hwc : ContinuousOn w (closedBall 0 1) := hw.continuousOn.mono hU
  obtain ⟨v, hv, hvc, hve⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : ℂ)) (r := 1)
      (hwc.mono sphere_subset_closedBall)
  have h1 := ((hw.mono (ball_subset_closedBall.trans hU)).subharmonicOn_of_laplacian_nonneg
    isOpen_ball h).le_of_le_sphere (c := (0 : ℂ)) (r := 1) hwc hv hvc
    (fun x hx ↦ (hve hx).ge) 0 (by simp)
  have h2 : HarmonicContOnCl v (ball (0 : ℂ) |1|) := by
    rw [abs_one]
    exact ⟨hv, by rwa [closure_ball _ one_ne_zero]⟩
  rw [← Real.circleAverage_congr_sphere (by simpa using hve), h2.circleAverage_eq]
  exact h1

/-- **The sub-mean value inequality on circles** for functions with nonnegative Levi form: let `u`
be `C²` on the open set `U`, let the closed disc `z + t v`, `‖t‖ ≤ 1`, be contained in `U` and let
`L_u(v, v) ≥ 0` at its points with `‖t‖ < 1`. Then `u z` is at most the average of `u` on the
circle `‖t‖ = 1`. The converse, for smooth functions on `ℂⁿ`, is
`AnalysisToolkit.Pluripotential.IsSubmean.isSmoothPsh`. Tau Ceti's
`TauCeti.le_average_toSphere_of_laplacian_nonneg` is the sub-mean value inequality for averages
over spheres in any dimension, for functions with nonnegative Laplacian. -/
theorem le_circleAverage_of_re_leviForm_nonneg {U : Set V} (hU : IsOpen U) {u : V → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {z v : V} (hz : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • v ∈ U)
    (h : ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (leviForm u (z + t • v) v v).re) :
    u z ≤ Real.circleAverage (fun t : ℂ ↦ u (z + t • v)) 0 1 := by
  have key := le_circleAverage_of_laplacian_nonneg (w := fun t : ℂ ↦ u (z + t • v))
    (U := (fun t : ℂ ↦ z + t • v) ⁻¹' U) (fun t ht ↦ hz t (mem_closedBall_zero_iff.1 ht))
    (hu.comp (by fun_prop : ContDiff ℝ 2 fun t : ℂ ↦ z + t • v).contDiffOn fun t ht ↦ ht)
    fun t ht ↦ ?_
  · simpa using key
  rw [mem_ball_zero_iff] at ht
  have hd : HasFDerivAt (fun t : ℂ ↦ z + t • v) ((1 : ℂ →L[ℂ] ℂ).smulRight v) t :=
    ((hasFDerivAt_id t).smul_const v).const_add z
  have h1 := congrArg re (leviForm_comp_apply (f := u) (g := fun t : ℂ ↦ z + t • v) (b := t)
    (hu.contDiffAt (hU.mem_nhds (hz t ht.le))) (by fun_prop) 1 1)
  have hv : ((1 : ℂ →L[ℂ] ℂ).smulRight v) 1 = v := by simp
  rw [hd.fderiv, re_leviForm_apply, hv] at h1
  have h2 := h t ht
  rw [← h1] at h2
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [smul_eq_mul, mul_one, Function.comp_def] at h2
  linarith

end AnalysisToolkit
