/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Basic

/-!
# Second derivatives: `∂∂̄` and the Laplacian

`∂∂̄f = ∂̄∂f = ¼ Δf`, rules for `ddbar`, radial functions, and `∂∂̄(|h|² e^{-ψ})`.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0); proofs updated to Lean v4.37.0-rc2, `lap` renamed to `ddbar`.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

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

/-- `∂∂̄(c φ) = c ∂∂̄φ`. -/
theorem ddbar_const_mul (c : ℝ) {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    ddbar (fun w ↦ c * φ w) z = c * ddbar φ z := by
  simp only [ddbar]
  rw [show (fun w ↦ c * φ w) = c • φ from rfl, InnerProductSpace.laplacian_smul c hφ,
    smul_eq_mul]
  ring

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
theorem fderiv_fderiv_apply_const {f : ℂ → F} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (u v : ℂ) :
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
theorem differentiableAt_fderiv_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → F} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- `∂∂̄ f = ¼ Δ_std f` for complex-valued `C²` functions. -/
theorem dz_dbar_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dz, fderiv_dbar_apply hd]
  linear_combination (1 / 4 * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

/-- `∂̄∂ f = ¼ Δ_std f` for complex-valued `C²` functions. -/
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
theorem ddbar_comp_normSq {F : ℝ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) :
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
    hev.mono fun w hw ↦ dbar_cplx_comp_normSq hw
  have hg0 : DifferentiableAt ℝ (fun u : ℂ ↦ deriv F (‖u‖ ^ 2)) z := by
    have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z := hns.differentiable (by norm_num) z
    exact hF'.comp z h2
  have hg : DifferentiableAt ℝ (cplx (fun u ↦ deriv F (‖u‖ ^ 2))) z :=
    ofRealCLM.differentiableAt.comp z hg0
  apply Complex.ofReal_injective
  rw [← dz_dbar_cplx hfC2, dz_congr hdbar, dz_mul hg differentiableAt_fun_id, dz_id,
    dz_cplx_eq_conj_dbar, dbar_cplx_comp_normSq hF']
  simp only [map_mul, conj_ofReal, cplx]
  rw [mul_assoc, conj_mul']
  push_cast
  ring

/-- `log |z|²` is harmonic off the origin. -/
theorem ddbar_log_normSq {z : ℂ} (hz : z ≠ 0) : ddbar (fun w ↦ Real.log (‖w‖ ^ 2)) z = 0 := by
  have ht : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [ddbar_comp_normSq (Real.contDiffAt_log.2 ht), Real.deriv_log', deriv_inv]
  field_simp
  ring

/-- `∂∂̄(α |z|²) = α`. -/
theorem ddbar_const_mul_normSq (α : ℝ) (z : ℂ) : ddbar (fun w ↦ α * ‖w‖ ^ 2) z = α := by
  have h := ddbar_comp_normSq (F := fun t ↦ α * t) (z := z)
    (contDiff_const.mul contDiff_id).contDiffAt
  rw [h]
  have : deriv (fun t : ℝ ↦ α * t) = fun _ ↦ α := by
    ext t; simp
  rw [this]
  simp

/-- `∂̄` of `|h|² e^{-ψ}` for `h` entire, at a point where `ψ` is differentiable. -/
theorem dbar_normSq_mul_exp {h : ℂ → ℂ} {ψ : ℂ → ℝ} {w : ℂ} (hh : Differentiable ℂ h)
    (hψ : DifferentiableAt ℝ ψ w) :
    dbar (cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w))) w =
      h w * Complex.exp (-(cplx ψ w)) * conj (deriv h w - h w * dz (cplx ψ) w) := by
  have hhR : DifferentiableAt ℝ h w := (hh w).restrictScalars ℝ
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
    (differentiableAt_conj hhR).mul hEw
  rw [e, dbar_mul hhR hcE,
    dbar_mul (differentiableAt_conj hhR) hEw, dbar_conj hhR, dz_eq_deriv (hh w),
    dbar_eq_zero_of_differentiableAt (hh w), dbar_cexp hncψ, dbar_neg,
    dbar_cplx_eq_conj_dz]
  simp only [map_sub, map_mul]
  ring

/-- `∂∂̄(|h|² e^{-ψ}) = |h' - h ∂ψ|² e^{-ψ} - |h|² e^{-ψ} ∂∂̄ψ` for `h` entire. -/
theorem ddbar_normSq_mul_exp {h : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ} (hh : Differentiable ℂ h)
    (hψ : ContDiffAt ℝ 2 ψ z) :
    ddbar (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z =
      ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - ‖h z‖ ^ 2 * Real.exp (-ψ z) * ddbar ψ z := by
  have hhR : ∀ w, DifferentiableAt ℝ h w := fun w ↦ (hh w).restrictScalars ℝ
  have hh' : Differentiable ℂ (deriv h) := fun w ↦ (hh.analyticAt w).deriv.differentiableAt
  have hh'R : ∀ w, DifferentiableAt ℝ (deriv h) w := fun w ↦ (hh' w).restrictScalars ℝ
  have hhC : ContDiff ℝ 2 h := (hh.contDiff (n := 2)).restrict_scalars ℝ
  have hU : ContDiffAt ℝ 2 (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z :=
    ((contDiff_norm_sq ℝ).comp hhC).contDiffAt.mul
      (Real.contDiff_exp.contDiffAt.comp z hψ.neg)
  have hψev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ ψ w :=
    (hψ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hev : dbar (cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w))) =ᶠ[𝓝 z]
      fun w ↦ h w * Complex.exp (-(cplx ψ w)) * conj (deriv h w - h w * dz (cplx ψ) w) :=
    hψev.mono fun w hw ↦ dbar_normSq_mul_exp hh hw
  have hcψC2 : ContDiffAt ℝ 2 (cplx ψ) z := contDiffAt_cplx hψ
  have hcψ : DifferentiableAt ℝ (cplx ψ) z := hcψC2.differentiableAt (by norm_num)
  have hncψ : DifferentiableAt ℝ (fun w ↦ -(cplx ψ w)) z := hcψ.neg
  have hEz : DifferentiableAt ℝ (fun w ↦ Complex.exp (-(cplx ψ w))) z := hncψ.cexp
  have hdzψ : DifferentiableAt ℝ (dz (cplx ψ)) z :=
    differentiableAt_dz (differentiableAt_fderiv_of_contDiffAt hcψC2)
  have hGz : DifferentiableAt ℝ (fun w ↦ deriv h w - h w * dz (cplx ψ) w) z :=
    (hh'R z).sub ((hhR z).mul hdzψ)
  have hhdz : DifferentiableAt ℝ (fun w ↦ h w * dz (cplx ψ) w) z := (hhR z).mul hdzψ
  have hhE : DifferentiableAt ℝ (fun w ↦ h w * Complex.exp (-(cplx ψ w))) z := (hhR z).mul hEz
  have hdbarG : dbar (fun w ↦ deriv h w - h w * dz (cplx ψ) w) z = -(h z * (ddbar ψ z : ℂ)) := by
    rw [dbar_sub (hh'R z) hhdz, dbar_mul (hhR z) hdzψ,
      dbar_eq_zero_of_differentiableAt (hh' z), dbar_eq_zero_of_differentiableAt (hh z),
      dbar_dz_cplx hψ]
    ring
  apply Complex.ofReal_injective
  rw [← dz_dbar_cplx hU, dz_congr hev, dz_mul hhE (differentiableAt_conj hGz),
    dz_mul (hhR z) hEz, dz_conj hGz, dz_eq_deriv (hh z), dz_cexp hncψ, dz_neg, hdbarG]
  push_cast
  rw [← mul_conj', ← mul_conj' (h z)]
  simp only [cplx, map_neg, map_mul, conj_ofReal]
  ring

/-- The Wirtinger derivatives commute on `C²` functions. -/
theorem dz_dbar_comm {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = dbar (dz f) z := by
  rw [dz_dbar_eq_laplacian hf, dbar_dz_eq_laplacian hf]


end AnalysisToolkit
