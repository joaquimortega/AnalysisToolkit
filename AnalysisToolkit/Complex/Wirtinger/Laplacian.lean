/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Second derivatives: `∂∂̄` and the Laplacian

`∂∂̄f = ∂̄∂f = ¼ Δf`, rules for `ddbar` (including the chain rule with a holomorphic inner
function), radial functions, and `∂∂̄(|h|² e^{-ψ})`. As for `dz` and `dbar`, the rules for sums,
differences and opposites are stated for `fun w ↦ φ w + ψ w`.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0); proofs updated to Lean v4.37.0-rc2, `lap` renamed to `ddbar`.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

/-- The Laplacian is four times `∂∂̄`. -/
theorem laplacian_eq_four_mul_ddbar (φ : ℂ → ℝ) (z : ℂ) :
    Laplacian.laplacian φ z = 4 * ddbar φ z := by
  simp only [ddbar]; ring

/-- `∂∂̄` commutes with translations. -/
theorem ddbar_comp_sub (φ : ℂ → ℝ) (a z : ℂ) : ddbar (fun w ↦ φ (w - a)) z = ddbar φ (z - a) := by
  simp only [ddbar, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_comp_sub]

/-- `∂∂̄(φ + ψ) = ∂∂̄φ + ∂∂̄ψ`. -/
theorem ddbar_add {φ ψ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ddbar (fun w ↦ φ w + ψ w) z = ddbar φ z + ddbar ψ z := by
  simp only [ddbar]
  rw [show (fun w ↦ φ w + ψ w) = φ + ψ from rfl, hφ.laplacian_add hψ]
  ring

/-- `∂∂̄(c φ) = c ∂∂̄φ`, for every `φ`. -/
theorem ddbar_const_mul (c : ℝ) (φ : ℂ → ℝ) (z : ℂ) :
    ddbar (fun w ↦ c * φ w) z = c * ddbar φ z := by
  have h (f : ℂ → ℂ →L[ℝ] ℝ) : fderiv ℝ (c • f) = c • fderiv ℝ f :=
    fderiv_const_smul_field c
  have h' : fderiv ℝ (fun w ↦ c * φ w) = c • fderiv ℝ φ :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := φ) c
  simp only [ddbar, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, h', h, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- `∂∂̄(-φ) = -∂∂̄φ`. -/
@[simp]
theorem ddbar_neg (φ : ℂ → ℝ) (z : ℂ) : ddbar (fun w ↦ -φ w) z = -ddbar φ z := by
  simpa only [neg_one_mul] using ddbar_const_mul (-1) φ z

/-- `∂∂̄(φ - ψ) = ∂∂̄φ - ∂∂̄ψ`. -/
theorem ddbar_sub {φ ψ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ddbar (fun w ↦ φ w - ψ w) z = ddbar φ z - ddbar ψ z := by
  simp only [sub_eq_add_neg]
  rw [ddbar_add (ψ := fun w ↦ -ψ w) hφ hψ.neg, ddbar_neg]

/-- `∂∂̄` of a constant is `0`. -/
@[simp]
theorem ddbar_const (c : ℝ) (z : ℂ) : ddbar (fun _ ↦ c) z = 0 := by
  simp [ddbar, InnerProductSpace.laplacian_const]

/-- `∂∂̄φ = 0` where `φ` is harmonic. -/
theorem _root_.InnerProductSpace.HarmonicAt.ddbar_eq_zero {φ : ℂ → ℝ} {z : ℂ}
    (hφ : InnerProductSpace.HarmonicAt φ z) : ddbar φ z = 0 := by
  simp [ddbar, hφ.2.self_of_nhds]

/-- The topological support of `ddbar φ` is contained in the one of `φ`. -/
theorem tsupport_ddbar_subset (φ : ℂ → ℝ) : tsupport (ddbar φ) ⊆ tsupport φ := by
  refine (closure_mono fun z hz ↦ ?_).trans (TauCeti.tsupport_laplacian_subset φ)
  exact fun h ↦ hz (by simp [ddbar, h])

/-- `∂∂̄φ` is compactly supported when `φ` is. -/
theorem hasCompactSupport_ddbar {φ : ℂ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (ddbar φ) :=
  hφ.mono' ((subset_tsupport _).trans (tsupport_ddbar_subset φ))

/-- `ddbar φ z` depends only on the germ of `φ` at `z`. -/
theorem ddbar_congr {φ ψ : ℂ → ℝ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) : ddbar φ z = ddbar ψ z := by
  simp only [ddbar, (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]

/-- `ddbar φ` is continuous on the open set `Ω` if `φ` is of class `C²` there. -/
theorem continuousOn_ddbar {φ : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    ContinuousOn (ddbar φ) Ω := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ 2 φ) Ω := by
    have := hφ.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hΩ.uniqueDiffOn
    exact this.congr (fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm)
  have : ddbar φ = fun x ↦ (1 / 4 : ℝ) *
      (iteratedFDeriv ℝ 2 φ x ![1, 1] + iteratedFDeriv ℝ 2 φ x ![I, I]) := by
    ext x
    simp only [ddbar, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  rw [this]
  have hc : ∀ m : Fin 2 → ℂ, ContinuousOn (fun x ↦ iteratedFDeriv ℝ 2 φ x m) Ω := fun m ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ m).continuous.comp_continuousOn h1
  exact continuousOn_const.mul ((hc _).add (hc _))

/-- Derivative of `w ↦ Df(w) u` in the direction `v` is `D²f(z)(v, u)`. -/
private theorem fderiv_fderiv_apply_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (u v : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w u) z v = fderiv ℝ (fderiv ℝ f) z v u := by
  rw [fderiv_clm_apply hf (differentiableAt_const u)]
  simp

/-- `dbar f` is real differentiable where `fderiv ℝ f` is. -/
theorem differentiableAt_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    DifferentiableAt ℝ (dbar f) z := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  exact (h1.add (hI.const_mul I)).const_mul _

/-- `dz f` is real differentiable where `fderiv ℝ f` is. -/
theorem differentiableAt_dz {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    DifferentiableAt ℝ (dz f) z := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  exact (h1.sub (hI.const_mul I)).const_mul _

/-- The derivative of `dbar f` in terms of the second derivative of `f`. -/
theorem fderiv_dbar_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : ℂ) :
    fderiv ℝ (dbar f) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) z v 1 + I * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1 + I * fderiv ℝ f w I) z :=
    h1.add (hI.const_mul I)
  have : dbar f = fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) := rfl
  rw [this, fderiv_const_mul h2, fderiv_fun_add h1 (hI.const_mul I),
    fderiv_const_mul hI]
  simp [fderiv_fderiv_apply_const hf]
  ring

/-- The derivative of `dz f` in terms of the second derivative of `f`. -/
theorem fderiv_dz_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : ℂ) :
    fderiv ℝ (dz f) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) z v 1 - I * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1 - I * fderiv ℝ f w I) z :=
    h1.sub (hI.const_mul I)
  have : dz f = fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) := rfl
  rw [this, fderiv_const_mul h2, fderiv_fun_sub h1 (hI.const_mul I),
    fderiv_const_mul hI]
  simp [fderiv_fderiv_apply_const hf]

/-- The derivative of a function of class `C²` is differentiable. -/
theorem differentiableAt_fderiv_of_contDiffAt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {z : E} (hf : ContDiffAt 𝕜 2 f z) : DifferentiableAt 𝕜 (fderiv 𝕜 f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- `∂∂̄ f = ¼ Δf` for complex-valued `C²` functions. -/
theorem dz_dbar_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dz, fderiv_dbar_apply hd]
  linear_combination (1 / 4 * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

/-- `∂̄∂ f = ¼ Δf` for complex-valued `C²` functions. -/
theorem dbar_dz_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dbar (dz f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dbar, fderiv_dz_apply hd]
  linear_combination (-(1 / 4) * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

/-- The (standard) Laplacian commutes with complexification. -/
theorem laplacian_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    Laplacian.laplacian (cplx φ) z = (Laplacian.laplacian φ z : ℂ) := by
  have : cplx φ = ofRealCLM ∘ φ := rfl
  rw [this, hφ.laplacian_CLM_comp_left]
  simp

/-- `∂∂̄φ = ddbar φ` for real `φ`. -/
theorem dz_dbar_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dz (dbar (cplx φ)) z = (ddbar φ z : ℂ) := by
  rw [dz_dbar_eq_laplacian (contDiffAt_cplx hφ), laplacian_cplx hφ, ddbar]
  push_cast; ring

/-- `∂̄∂φ = ddbar φ` for real `φ`. -/
theorem dbar_dz_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dbar (dz (cplx φ)) z = (ddbar φ z : ℂ) := by
  rw [dbar_dz_eq_laplacian (contDiffAt_cplx hφ), laplacian_cplx hφ, ddbar]
  push_cast; ring

/-- `∂∂̄(F(|z|²)) = F'(|z|²) + |z|² F''(|z|²)`. -/
theorem ddbar_comp_norm_sq {F : ℝ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) :
    ddbar (fun w ↦ F (‖w‖ ^ 2)) z = deriv F (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) := by
  have hns : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  have hfC2 : ContDiffAt ℝ 2 (fun w ↦ F (‖w‖ ^ 2)) z := hF.comp z hns.contDiffAt
  have hFev : ∀ᶠ s in 𝓝 (‖z‖ ^ 2), DifferentiableAt ℝ F s :=
    (hF.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F (‖w‖ ^ 2) :=
    Filter.Tendsto.eventually hns.continuous.continuousAt hFev
  have hF' : DifferentiableAt ℝ (deriv F) (‖z‖ ^ 2) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hdbar : dbar (cplx (fun w ↦ F (‖w‖ ^ 2))) =ᶠ[𝓝 z]
      fun w ↦ cplx (fun u ↦ deriv F (‖u‖ ^ 2)) w * w :=
    hev.mono fun w hw ↦ dbar_cplx_comp_norm_sq hw
  have hg0 : DifferentiableAt ℝ (fun u : ℂ ↦ deriv F (‖u‖ ^ 2)) z := by
    have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z := hns.differentiable (by norm_num) z
    exact hF'.comp z h2
  have hg : DifferentiableAt ℝ (cplx (fun u ↦ deriv F (‖u‖ ^ 2))) z :=
    ofRealCLM.differentiableAt.comp z hg0
  apply Complex.ofReal_injective
  rw [← dz_dbar_cplx hfC2, dz_congr hdbar, dz_mul hg differentiableAt_fun_id, dz_id,
    dz_cplx_eq_conj_dbar, dbar_cplx_comp_norm_sq hF']
  simp only [map_mul, conj_ofReal, cplx]
  rw [mul_assoc, conj_mul']
  push_cast
  ring

/-- `log |z|²` is harmonic off the origin. -/
theorem ddbar_log_norm_sq {z : ℂ} (hz : z ≠ 0) : ddbar (fun w ↦ Real.log (‖w‖ ^ 2)) z = 0 := by
  have ht : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [ddbar_comp_norm_sq (Real.contDiffAt_log.2 ht), Real.deriv_log', deriv_inv]
  field_simp
  ring

/-- `∂∂̄(α |z|²) = α`. -/
@[simp]
theorem ddbar_const_mul_norm_sq (α : ℝ) (z : ℂ) : ddbar (fun w ↦ α * ‖w‖ ^ 2) z = α := by
  have h := ddbar_comp_norm_sq (F := fun t ↦ α * t) (z := z)
    (contDiff_const.mul contDiff_id).contDiffAt
  rw [h]
  have : deriv (fun t : ℝ ↦ α * t) = fun _ ↦ α := by
    ext t; simp
  rw [this]
  simp

/-- `∂̄` of `|h|² e^{-ψ}`, at a point where `h` is holomorphic and `ψ` is differentiable. -/
theorem dbar_norm_sq_mul_exp_neg {h : ℂ → ℂ} {ψ : ℂ → ℝ} {w : ℂ} (hh : DifferentiableAt ℂ h w)
    (hψ : DifferentiableAt ℝ ψ w) :
    dbar (cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w))) w =
      h w * Complex.exp (-(cplx ψ w)) * conj (deriv h w - h w * dz (cplx ψ) w) := by
  have hhR : DifferentiableAt ℝ h w := hh.restrictScalars ℝ
  have hcψ : DifferentiableAt ℝ (cplx ψ) w := ofRealCLM.differentiableAt.comp w hψ
  have hncψ : DifferentiableAt ℝ (fun w ↦ -(cplx ψ w)) w := hcψ.neg
  have hEw : DifferentiableAt ℝ (fun w ↦ Complex.exp (-(cplx ψ w))) w := hncψ.cexp
  have e : cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) =
      fun w ↦ h w * (conj (h w) * Complex.exp (-(cplx ψ w))) := by
    ext w
    simp only [cplx]
    push_cast
    rw [← mul_assoc, mul_conj']
  have hcE : DifferentiableAt ℝ (fun w ↦ conj (h w) * Complex.exp (-(cplx ψ w))) w :=
    hhR.conj_comp.mul hEw
  rw [e, dbar_mul hhR hcE,
    dbar_mul hhR.conj_comp hEw, dbar_conj, dz_eq_deriv hh,
    dbar_eq_zero_of_differentiableAt hh, dbar_cexp hncψ, dbar_neg,
    dbar_cplx_eq_conj_dz]
  simp only [map_sub, map_mul]
  ring

/-- `∂∂̄(|h|² e^{-ψ}) = |h' - h ∂ψ|² e^{-ψ} - |h|² e^{-ψ} ∂∂̄ψ` where `h` is holomorphic near the
point and `ψ` is of class `C²`. -/
theorem ddbar_norm_sq_mul_exp_neg {h : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ} (hh : AnalyticAt ℂ h z)
    (hψ : ContDiffAt ℝ 2 ψ z) :
    ddbar (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z =
      ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - ‖h z‖ ^ 2 * Real.exp (-ψ z) * ddbar ψ z := by
  have hhz : DifferentiableAt ℂ h z := hh.differentiableAt
  have hhR : DifferentiableAt ℝ h z := hhz.restrictScalars ℝ
  have hh' : DifferentiableAt ℂ (deriv h) z := hh.deriv.differentiableAt
  have hh'R : DifferentiableAt ℝ (deriv h) z := hh'.restrictScalars ℝ
  have hhC : ContDiffAt ℝ 2 h z := hh.contDiffAt.restrict_scalars ℝ
  have hU : ContDiffAt ℝ 2 (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z :=
    ((contDiff_norm_sq ℝ).contDiffAt.comp z hhC).mul
      (Real.contDiff_exp.contDiffAt.comp z hψ.neg)
  have hψev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ ψ w :=
    (hψ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hev : dbar (cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w))) =ᶠ[𝓝 z]
      fun w ↦ h w * Complex.exp (-(cplx ψ w)) * conj (deriv h w - h w * dz (cplx ψ) w) :=
    (hψev.and hh.eventually_analyticAt).mono fun w hw ↦
      dbar_norm_sq_mul_exp_neg hw.2.differentiableAt hw.1
  have hcψC2 : ContDiffAt ℝ 2 (cplx ψ) z := contDiffAt_cplx hψ
  have hcψ : DifferentiableAt ℝ (cplx ψ) z := hcψC2.differentiableAt (by norm_num)
  have hncψ : DifferentiableAt ℝ (fun w ↦ -(cplx ψ w)) z := hcψ.neg
  have hEz : DifferentiableAt ℝ (fun w ↦ Complex.exp (-(cplx ψ w))) z := hncψ.cexp
  have hdzψ : DifferentiableAt ℝ (dz (cplx ψ)) z :=
    differentiableAt_dz (differentiableAt_fderiv_of_contDiffAt hcψC2)
  have hGz : DifferentiableAt ℝ (fun w ↦ deriv h w - h w * dz (cplx ψ) w) z :=
    hh'R.sub (hhR.mul hdzψ)
  have hhdz : DifferentiableAt ℝ (fun w ↦ h w * dz (cplx ψ) w) z := hhR.mul hdzψ
  have hhE : DifferentiableAt ℝ (fun w ↦ h w * Complex.exp (-(cplx ψ w))) z := hhR.mul hEz
  have hdbarG : dbar (fun w ↦ deriv h w - h w * dz (cplx ψ) w) z = -(h z * (ddbar ψ z : ℂ)) := by
    rw [dbar_sub hh'R hhdz, dbar_mul hhR hdzψ,
      dbar_eq_zero_of_differentiableAt hh', dbar_eq_zero_of_differentiableAt hhz,
      dbar_dz_cplx hψ]
    ring
  apply Complex.ofReal_injective
  rw [← dz_dbar_cplx hU, dz_congr hev, dz_mul hhE hGz.conj_comp,
    dz_mul hhR hEz, dz_conj, dz_eq_deriv hhz, dz_cexp hncψ, dz_neg, hdbarG]
  push_cast
  rw [← mul_conj', ← mul_conj' (h z)]
  simp only [cplx, map_neg, map_mul, conj_ofReal]
  ring

/-- The Wirtinger derivatives commute on `C²` functions. -/
theorem dz_dbar_comm {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = dbar (dz f) z := by
  rw [dz_dbar_eq_laplacian hf, dbar_dz_eq_laplacian hf]

/-- Chain rule for `∂∂̄` with a holomorphic inner function: `∂∂̄(φ ∘ h) = (∂∂̄φ ∘ h) |h'|²`. -/
theorem ddbar_comp_of_analyticAt {φ : ℂ → ℝ} {h : ℂ → ℂ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ (h z))
    (hh : AnalyticAt ℂ h z) :
    ddbar (fun w ↦ φ (h w)) z = ddbar φ (h z) * ‖deriv h z‖ ^ 2 := by
  have hhz : DifferentiableAt ℂ h z := hh.differentiableAt
  have hh' : DifferentiableAt ℂ (deriv h) z := hh.deriv.differentiableAt
  have hU : ContDiffAt ℝ 2 (fun w ↦ φ (h w)) z := hφ.comp z (hh.contDiffAt.restrict_scalars ℝ)
  have hφev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ (h w) :=
    hhz.continuousAt.eventually
      ((hφ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num))
  have hev : dbar (cplx (fun w ↦ φ (h w))) =ᶠ[𝓝 z]
      fun w ↦ dbar (cplx φ) (h w) * conj (deriv h w) :=
    (hφev.and hh.eventually_analyticAt).mono fun w hw ↦
      dbar_comp_of_differentiableAt (f := cplx φ)
        (ofRealCLM.differentiableAt.comp (h w) hw.1) hw.2.differentiableAt
  have hd : DifferentiableAt ℝ (dbar (cplx φ)) (h z) :=
    differentiableAt_dbar (differentiableAt_fderiv_of_contDiffAt (contDiffAt_cplx hφ))
  have hdh : DifferentiableAt ℝ (fun w ↦ dbar (cplx φ) (h w)) z :=
    hd.comp z (hhz.restrictScalars ℝ)
  apply Complex.ofReal_injective
  rw [← dz_dbar_cplx hU, dz_congr hev, dz_mul hdh (hh'.restrictScalars ℝ).conj_comp,
    dz_comp_of_differentiableAt hd hhz, dz_conj, dbar_eq_zero_of_differentiableAt hh',
    dz_dbar_cplx hφ, map_zero, mul_zero, add_zero]
  push_cast
  rw [← mul_conj', mul_assoc]

end AnalysisToolkit
