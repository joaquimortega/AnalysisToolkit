/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import AnalysisToolkit.Dbar.Duality
import TauCeti.Analysis.Calculus.ContDiff.Indicator

/-!
# Hörmander's theorem for `∂̄` in one variable

Weighted `L²` estimate on an arbitrary open set `Ω` of the plane, for a weight `e^{-ψ}` with `ψ` of
class `C²` and `∂∂̄ψ > 0`. Recall that `ddbar ψ = ∂²ψ/∂z∂z̄ = ¼ Δψ`.

## Main results

* `AnalysisToolkit.integral_norm_dbar_sq_mul_exp`: the Bochner–Kodaira (Morrey–Kohn–Hörmander)
  identity `∫ |∂̄γ|² e^ψ = ∫ (∂∂̄ψ) |γ|² e^ψ + ∫ |∂γ + γ ∂ψ|² e^ψ` for `γ` of class `C²` with
  compact support in `Ω`.
* `AnalysisToolkit.integral_ddbar_mul_norm_sq_mul_exp_le`: the a priori estimate
  `∫ (∂∂̄ψ) |γ|² e^ψ ≤ ∫ |∂̄γ|² e^ψ`.
* `AnalysisToolkit.exists_isWeakDbarSol_setLIntegral_le`: **Hörmander's theorem**, a weak solution
  of `∂̄U = g` with `∫_Ω |U|² e^{-ψ} ≤ ∫_Ω |g|² e^{-ψ} / Λ` if `0 < Λ ≤ ∂∂̄ψ`.
* `AnalysisToolkit.exists_isWeakDbarSol_setLIntegral_le_of_const_le_ddbar`: the case of a constant
  lower bound.
* `AnalysisToolkit.exists_isWeakDbarSol_setLIntegral_le_of_le_laplacian`: the hypothesis written as
  `4 Λ ≤ Δψ`.

**Provenance.** `BeurlingInterpolation/Dbar/Hormander.lean` of MR2218984, first written for
MR1655834 (same author, Apache-2.0); `lap` renamed to `ddbar`, shorter proof of the identity.
-/

public section

open MeasureTheory Set Complex Laplacian
open scoped ENNReal ComplexConjugate

namespace AnalysisToolkit

variable {Ω : Set ℂ} {ψ Λ : ℂ → ℝ} {γ g : ℂ → ℂ}

/-- The Bochner–Kodaira identity, pointwise on `Ω`, in divergence form. -/
private theorem dbar_sub_dz_eq (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) (hγ : ContDiff ℝ 2 γ)
    {z : ℂ} (hz : z ∈ Ω) :
    dbar (fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)) z -
        dz (fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)) z =
      (((‖dbar γ z‖ ^ 2 * Real.exp (ψ z) - ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) -
        ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z)) : ℝ) : ℂ) := by
  have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hcψ : ContDiffAt ℝ 2 (cplx ψ) z := contDiffAt_cplx hψz
  have dγ : DifferentiableAt ℝ γ z := hγ.differentiable two_ne_zero z
  have dbγ : DifferentiableAt ℝ (dbar γ) z :=
    (contDiff_dbar (m := 1) hγ (by norm_num)).differentiable one_ne_zero z
  have dzγ : DifferentiableAt ℝ (dz γ) z :=
    (contDiff_dz (m := 1) hγ (by norm_num)).differentiable one_ne_zero z
  have dψ : DifferentiableAt ℝ (cplx ψ) z := hcψ.differentiableAt two_ne_zero
  have dzψ : DifferentiableAt ℝ (dz (cplx ψ)) z :=
    differentiableAt_dz (differentiableAt_fderiv_of_contDiffAt hcψ)
  have dE : DifferentiableAt ℝ (fun w ↦ Complex.exp (cplx ψ w)) z := dψ.cexp
  have dγψ : DifferentiableAt ℝ (fun w ↦ γ w * dz (cplx ψ) w) z := dγ.mul dzψ
  have dq : DifferentiableAt ℝ (fun w ↦ dz γ w + γ w * dz (cplx ψ) w) z := dzγ.add dγψ
  have dcb : DifferentiableAt ℝ (fun w ↦ conj (dbar γ w)) z := dbγ.conj_comp
  have dcq : DifferentiableAt ℝ (fun w ↦ conj (dz γ w + γ w * dz (cplx ψ) w)) z :=
    dq.conj_comp
  have dγb : DifferentiableAt ℝ (fun w ↦ γ w * conj (dbar γ w)) z := dγ.mul dcb
  have dγq : DifferentiableAt ℝ (fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w)) z :=
    dγ.mul dcq
  rw [dbar_mul dγb dE, dbar_mul dγ dcb, dbar_conj, dbar_cexp dψ, dbar_cplx_eq_conj_dz,
    dz_dbar_comm hγ.contDiffAt, dz_mul dγq dE, dz_mul dγ dcq, dz_conj, dz_cexp dψ,
    dbar_add dzγ dγψ, dbar_mul dγ dzψ, dbar_dz_cplx hψz]
  have hE : Complex.exp (cplx ψ z) = ((Real.exp (ψ z) : ℝ) : ℂ) := (ofReal_exp _).symm
  rw [hE]
  push_cast
  rw [← mul_conj' (dbar γ z), ← mul_conj' (γ z), ← mul_conj' (dz γ z + γ z * dz (cplx ψ) z)]
  simp only [map_add, map_mul, conj_ofReal]
  ring

/-- A function continuous on the open set `Ω` and vanishing off the support of a compactly supported
`γ` with `tsupport γ ⊆ Ω` is integrable. -/
private theorem integrable_of_continuousOn_tsupport (hΩ : IsOpen Ω) (hc : HasCompactSupport γ)
    (hs : tsupport γ ⊆ Ω) {h : ℂ → ℝ} (hh : ContinuousOn h Ω) (h0 : ∀ z ∉ tsupport γ, h z = 0) :
    Integrable h := by
  have hsupp : tsupport h ⊆ tsupport γ :=
    closure_minimal (fun z hz ↦ by_contra fun h' ↦ hz (h0 z h')) (isClosed_tsupport γ)
  exact ((contDiffOn_zero (𝕜 := ℝ).2 hh).contDiff_of_tsupport_subset hΩ
    (hsupp.trans hs)).continuous.integrable_of_hasCompactSupport
    (hc.mono' ((subset_tsupport h).trans hsupp))

private theorem integrable_norm_dbar_sq_mul_exp (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    Integrable fun z ↦ ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) :=
  integrable_of_continuousOn_tsupport hΩ hc hs
    (((continuous_dbar (hγ.of_le one_le_two)).norm.pow 2).continuousOn.mul hψ.rexp)
    fun z hz ↦ by simp [dbar_eq_zero_of_notMem_tsupport hz]

private theorem integrable_ddbar_mul_norm_sq_mul_exp (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    Integrable fun z ↦ ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) :=
  integrable_of_continuousOn_tsupport hΩ hc hs
    (((continuousOn_ddbar hΩ hψ).mul (hγ.continuous.norm.pow 2).continuousOn).mul
      hψ.continuousOn.rexp)
    fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]

/-- The **Bochner–Kodaira** (Morrey–Kohn–Hörmander) identity in one variable:
`∫ |∂̄γ|² e^ψ = ∫ (∂∂̄ψ) |γ|² e^ψ + ∫ |∂γ + γ ∂ψ|² e^ψ` for `γ` of class `C²` with compact support
in the open set `Ω`, where `ψ` is of class `C²` on `Ω`. -/
theorem integral_norm_dbar_sq_mul_exp (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) =
      (∫ z, ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) +
        ∫ z, ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) := by
  set A : ℂ → ℂ := fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)
  set B : ℂ → ℂ := fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)
  -- `A` and `B` are of class `C¹` with compact support
  have hγ1 : ContDiffOn ℝ 1 γ Ω := (hγ.of_le one_le_two).contDiffOn
  have hE : ContDiffOn ℝ 1 (fun w ↦ Complex.exp (cplx ψ w)) Ω :=
    (ofRealCLM.contDiff.comp_contDiffOn (hψ.of_le one_le_two)).cexp
  have hsupp (h k : ℂ → ℂ) : tsupport (fun w ↦ γ w * h w * k w) ⊆ tsupport γ :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have hcomp (h k : ℂ → ℂ) : HasCompactSupport (fun w ↦ γ w * h w * k w) :=
    hc.mono' ((subset_tsupport _).trans (hsupp h k))
  have hbγ : ContDiffOn ℝ 1 (dbar γ) Ω := (contDiff_dbar hγ (by norm_num)).contDiffOn
  have hcbγ : ContDiffOn ℝ 1 (fun w ↦ conj (dbar γ w)) Ω := conjCLE.contDiff.comp_contDiffOn hbγ
  have hdzψ : ContDiffOn ℝ 1 (dz (cplx ψ)) Ω :=
    contDiffOn_dz hΩ (ofRealCLM.contDiff.comp_contDiffOn hψ) (by norm_num)
  have hq : ContDiffOn ℝ 1 (fun w ↦ dz γ w + γ w * dz (cplx ψ) w) Ω :=
    (contDiff_dz hγ (by norm_num)).contDiffOn.add (hγ1.mul hdzψ)
  have hcq : ContDiffOn ℝ 1 (fun w ↦ conj (dz γ w + γ w * dz (cplx ψ) w)) Ω :=
    conjCLE.contDiff.comp_contDiffOn hq
  have hA : ContDiff ℝ 1 A :=
    ((hγ1.mul hcbγ).mul hE).contDiff_of_tsupport_subset hΩ ((hsupp _ _).trans hs)
  have hB : ContDiff ℝ 1 B :=
    ((hγ1.mul hcq).mul hE).contDiff_of_tsupport_subset hΩ ((hsupp _ _).trans hs)
  -- integrability of the three terms
  have i₀ := integrable_norm_dbar_sq_mul_exp hΩ hψ.continuousOn hγ hc hs
  have i₁ := integrable_ddbar_mul_norm_sq_mul_exp hΩ hψ hγ hc hs
  have i₂ : Integrable fun z ↦ ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) :=
    integrable_of_continuousOn_tsupport hΩ hc hs
      ((((continuous_dz (hγ.of_le one_le_two)).continuousOn.add (hγ.continuous.continuousOn.mul
        hdzψ.continuousOn)).norm.pow 2).mul hψ.continuousOn.rexp)
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz, dz_eq_zero_of_notMem_tsupport hz]
  -- the pointwise identity holds everywhere
  have hpt (z : ℂ) : dbar A z - dz B z =
      (((‖dbar γ z‖ ^ 2 * Real.exp (ψ z) - ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) -
        ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z)) : ℝ) : ℂ) := by
    by_cases hz : z ∈ Ω
    · exact dbar_sub_dz_eq hΩ hψ hγ hz
    · have h0 : z ∉ tsupport γ := fun h ↦ hz (hs h)
      rw [dbar_eq_zero_of_notMem_tsupport fun h ↦ h0 (hsupp _ _ h),
        dz_eq_zero_of_notMem_tsupport fun h ↦ h0 (hsupp _ _ h)]
      simp [image_eq_zero_of_notMem_tsupport h0, dbar_eq_zero_of_notMem_tsupport h0,
        dz_eq_zero_of_notMem_tsupport h0]
  have iA : Integrable (dbar A) :=
    (continuous_dbar hA).integrable_of_hasCompactSupport (hasCompactSupport_dbar (hcomp _ _))
  have iB : Integrable (dz B) :=
    (continuous_dz hB).integrable_of_hasCompactSupport (hasCompactSupport_dz (hcomp _ _))
  have i₀₁ : Integrable fun z ↦
      ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) - ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) := i₀.sub i₁
  have h0 := integral_sub iA iB
  rw [integral_dbar_eq_zero hA (hcomp _ _), integral_dz_eq_zero hB (hcomp _ _), sub_zero,
    integral_congr_ae (.of_forall hpt), integral_complex_ofReal, ofReal_eq_zero,
    integral_sub i₀₁ i₂, integral_sub i₀ i₁, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The **a priori estimate** `∫ (∂∂̄ψ) |γ|² e^ψ ≤ ∫ |∂̄γ|² e^ψ` for `γ` of class `C²` with compact
support in the open set `Ω`, where `ψ` is of class `C²` on `Ω`. -/
theorem integral_ddbar_mul_norm_sq_mul_exp_le (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) ≤ ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) := by
  rw [integral_norm_dbar_sq_mul_exp hΩ hψ hγ hc hs]
  exact le_add_of_nonneg_right (integral_nonneg fun z ↦ by positivity)

/-- **Hörmander's theorem** in one variable. Let `ψ` be of class `C²` on the open set `Ω ⊆ ℂ` and
let `Λ` be continuous with `0 < Λ ≤ ∂∂̄ψ = ¼ Δψ` on `Ω`. If `∫_Ω |g|² e^{-ψ} / Λ < ∞`, then the
equation `∂̄U = g` has a weak solution on `Ω` with `∫_Ω |U|² e^{-ψ} ≤ ∫_Ω |g|² e^{-ψ} / Λ`. Here `g`
is assumed a.e. strongly measurable on `Ω`. -/
theorem exists_isWeakDbarSol_setLIntegral_le (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ ddbar ψ z)
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ, IsWeakDbarSol Ω U g ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) := by
  have hψc : ContinuousOn ψ Ω := hψ.continuousOn
  have hw : ContinuousOn (fun z ↦ Real.exp (-ψ z)) Ω := hψc.neg.rexp
  have hK : ContinuousOn (fun z ↦ Real.exp (-ψ z) / Λ z) Ω :=
    hw.div hΛ fun z hz ↦ (hΛ0 z hz).ne'
  simp only [mul_div_assoc] at hI ⊢
  refine exists_isWeakDbarSol_of_forall_setLIntegral_le hΩ hw (fun _ _ ↦ Real.exp_pos _) hK
    (fun z hz ↦ div_pos (Real.exp_pos _) (hΛ0 z hz)) (fun γ hγ hc hs ↦ ?_) hg hI
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (WithTop.coe_le_coe.2 le_top)
  have hi₁ := integrable_ddbar_mul_norm_sq_mul_exp hΩ hψ hγ2 hc hs
  have hi₂ := integrable_norm_dbar_sq_mul_exp hΩ hψc hγ2 hc hs
  have hnn (z : ℂ) : 0 ≤ ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) := by
    by_cases hz : z ∈ Ω
    · have := (hΛ0 z hz).trans_le (hΛψ z hz)
      positivity
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]
  calc ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / (Real.exp (-ψ z) / Λ z))
      ≤ ∫⁻ z in Ω, ENNReal.ofReal (ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) := by
        refine setLIntegral_mono' hΩ.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
        rw [div_div_eq_mul_div, Real.exp_neg, div_inv_eq_mul, mul_comm (‖γ z‖ ^ 2) (Λ z)]
        have := hΛψ z hz
        gcongr
    _ ≤ ∫⁻ z, ENNReal.ofReal (ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ z, ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) :=
        (ofReal_integral_eq_lintegral_ofReal hi₁ (.of_forall hnn)).symm
    _ ≤ ENNReal.ofReal (∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
        ENNReal.ofReal_le_ofReal (integral_ddbar_mul_norm_sq_mul_exp_le hΩ hψ hγ2 hc hs)
    _ = ∫⁻ z, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
        ofReal_integral_eq_lintegral_ofReal hi₂ (.of_forall fun z ↦ by positivity)
    _ = ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) := by
        refine (setLIntegral_eq_of_support_subset fun z hz ↦ by_contra fun hzΩ ↦ hz ?_).symm
        simp [dbar_eq_zero_of_notMem_tsupport fun h ↦ hzΩ (hs h)]
    _ = ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / Real.exp (-ψ z)) := by
        simp_rw [Real.exp_neg, div_inv_eq_mul]

/-- **Hörmander's theorem** with a constant lower bound. Let `ψ` be of class `C²` on the open
set `Ω` with `0 < c ≤ ∂∂̄ψ`, and `g` a.e. strongly measurable on `Ω` with
`∫_Ω |g|² e^{-ψ} < ∞`. Then `∂̄U = g` has
a weak solution on `Ω` with `∫_Ω |U|² e^{-ψ} ≤ c⁻¹ ∫_Ω |g|² e^{-ψ}`. -/
theorem exists_isWeakDbarSol_setLIntegral_le_of_const_le_ddbar (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 2 ψ Ω) {c : ℝ} (hc : 0 < c) (hcψ : ∀ z ∈ Ω, c ≤ ddbar ψ z)
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    ∃ U : ℂ → ℂ, IsWeakDbarSol Ω U g ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z)) := by
  have e : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / c) =
      ENNReal.ofReal c⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  obtain ⟨U, hsol, hU⟩ := exists_isWeakDbarSol_setLIntegral_le hΩ hψ (Λ := fun _ ↦ c)
    continuousOn_const (fun _ _ ↦ hc) hcψ hg (e ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
  exact ⟨U, hsol, hU.trans_eq e⟩

/-- **Hörmander's theorem**, with the hypothesis written in terms of the Laplacian. Let `ψ` be of
class `C²` on the open set `Ω`, `Λ` continuous and positive with `4 Λ ≤ Δψ`, and `g` a.e. strongly
measurable on `Ω` with `∫_Ω |g|² e^{-ψ} / Λ < ∞`. Then `∂̄U = g` has a weak solution on `Ω` with
`∫_Ω |U|² e^{-ψ} ≤ ∫_Ω |g|² e^{-ψ} / Λ`. -/
theorem exists_isWeakDbarSol_setLIntegral_le_of_le_laplacian (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 2 ψ Ω) (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z)
    (hΛψ : ∀ z ∈ Ω, 4 * Λ z ≤ Δ ψ z) (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ, IsWeakDbarSol Ω U g ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) :=
  exists_isWeakDbarSol_setLIntegral_le hΩ hψ hΛ hΛ0
    (fun z hz ↦ by have := hΛψ z hz; simp only [ddbar]; linarith) hg hI

end AnalysisToolkit
