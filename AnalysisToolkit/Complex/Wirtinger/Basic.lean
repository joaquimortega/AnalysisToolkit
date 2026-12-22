/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Wirtinger calculus

Algebraic rules, chain rules and regularity of `dz` and `dbar`.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0); proofs updated to Lean v4.37.0-rc2, `lap` renamed to `ddbar`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

/-- `dz` is Tau Ceti's Wirtinger derivative, evaluated at `1`. -/
theorem dz_eq_wirtingerDeriv (f : ℂ → ℂ) (z : ℂ) : dz f z = TauCeti.wirtingerDeriv f z 1 := by
  rw [TauCeti.wirtingerDeriv_apply]
  simp [dz]

/-- `dbar` is Tau Ceti's conjugate Wirtinger derivative, evaluated at `1`. -/
theorem dbar_eq_conjWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) :
    dbar f z = TauCeti.conjWirtingerDeriv f z 1 := by
  rw [TauCeti.conjWirtingerDeriv_apply]
  simp [dbar]

/-- The complexification of a real function. -/
def cplx (φ : ℂ → ℝ) : ℂ → ℂ := fun z ↦ (φ z : ℂ)

/-- Every real-linear map `L : ℂ → ℂ` is `w ↦ A w + B w̄` with `A = ½(L1 − iLi)`,
`B = ½(L1 + iLi)`. -/
theorem clm_apply_eq_wirtinger (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = (1 / 2 : ℂ) * (L 1 - I * L I) * w + (1 / 2 : ℂ) * (L 1 + I * L I) * conj w := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [Complex.real_smul, map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((w.im : ℂ) * L I) * I_sq

/-- `Df(z)w = ∂f(z) w + ∂̄f(z) w̄`; this holds for every real-linear map, so no differentiability
hypothesis is needed (if `f` is not differentiable at `z` both sides vanish). -/
theorem fderiv_apply_eq_dz_dbar (f : ℂ → ℂ) (z w : ℂ) :
    fderiv ℝ f z w = dz f z * w + dbar f z * conj w :=
  clm_apply_eq_wirtinger _ w

/-- A real differentiable function is complex differentiable at `z` if and only if `∂̄f(z) = 0`: the
Cauchy–Riemann equations. -/
theorem differentiableAt_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, smul_eq_mul]
  simp only [hf, true_and, dbar]
  constructor
  · intro h
    linear_combination (1 / 2 * I) * h + (1 / 2 * fderiv ℝ f z 1) * I_sq
  · intro h
    have h' : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 :=
      (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (-I) * h' + (fderiv ℝ f z I) * I_sq

/-- `∂̄f = 0` where `f` is complex differentiable. -/
theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 :=
  (differentiableAt_iff_dbar_eq_zero (hf.restrictScalars ℝ)).1 hf

/-- `∂f = f'` where `f` is complex differentiable. -/
theorem dz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z := by
  have h := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [dz, h]
  simp
  linear_combination (-(1/2) * deriv f z) * I_sq

/-- `∂̄(f + g) = ∂̄f + ∂̄g`. -/
theorem dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_fun_add hf hg, _root_.add_apply]; ring

/-- `∂̄(f - g) = ∂̄f - ∂̄g`. -/
theorem dbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar, fderiv_fun_sub hf hg, _root_.sub_apply]; ring

/-- `∂(f + g) = ∂f + ∂g`. -/
theorem dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w + g w) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, _root_.add_apply]; ring

/-- `∂(f - g) = ∂f - ∂g`. -/
theorem dz_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w - g w) z = dz f z - dz g z := by
  simp only [dz, fderiv_fun_sub hf hg, _root_.sub_apply]; ring

/-- Leibniz rule for `∂̄`. -/
theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z := by
  simp only [dbar, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

/-- Leibniz rule for `∂`. -/
theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z := by
  simp only [dz, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

/-- `∂̄(c f) = c ∂̄f`. -/
theorem dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ c * f w) z = c * dbar f z := by
  simp only [dbar, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]; ring

/-- The real derivative commutes with conjugation of the values. -/
theorem fderiv_conj_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w ↦ conj (f w)) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun w ↦ conj (f w))
      ((conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

/-- `∂̄(conj f) = conj (∂f)`. -/
theorem dbar_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ conj (f w)) z = conj (dz f z) := by
  simp only [dbar, dz, fderiv_conj_apply hf, map_mul, map_sub, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

/-- `∂(conj f) = conj (∂̄f)`. -/
theorem dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ conj (f w)) z = conj (dbar f z) := by
  simp only [dbar, dz, fderiv_conj_apply hf, map_mul, map_add, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

/-- The real derivative of `cplx φ` is the complexification of that of `φ` (unconditionally:
both sides vanish when `φ` is not differentiable). -/
theorem fderiv_cplx (φ : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ (cplx φ) z = ofRealCLM.comp (fderiv ℝ φ z) := by
  by_cases hφ : DifferentiableAt ℝ φ z
  · exact (ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  · have h : ¬ DifferentiableAt ℝ (cplx φ) z := by
      intro h
      apply hφ
      have := (reCLM.differentiableAt (x := cplx φ z)).comp z h
      simpa [Function.comp_def, cplx] using this
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hφ]
    simp

/-- `∂̄φ = conj (∂φ)` for real `φ`. -/
theorem dbar_cplx_eq_conj_dz (φ : ℂ → ℝ) (z : ℂ) : dbar (cplx φ) z = conj (dz (cplx φ) z) := by
  simp only [dbar, dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply, map_mul,
    map_sub, conj_I, map_div₀, map_one, map_ofNat, conj_ofReal]
  ring

/-- `∂(c f) = c ∂f`. -/
theorem dz_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ c * f w) z = c * dz f z := by
  simp only [dz, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]; ring

/-- `∂̄(e^f) = e^f ∂̄f`. -/
theorem dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dbar f z := by
  simp only [dbar, hf.hasFDerivAt.cexp.fderiv, _root_.smul_apply, smul_eq_mul]; ring

/-- `Dφ(z)w = 2 Re(∂φ(z) w)` for real `φ` (unconditional, since `fderiv_cplx` is). -/
theorem fderiv_real_eq_two_re_dz (φ : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ φ z w = 2 * (dz (cplx φ) z * w).re := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    apply Complex.ext <;> simp
  simp only [dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- `∂̄` commutes with translations. -/
theorem dbar_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dbar (fun w ↦ f (w - a)) z = dbar f (z - a) := by
  simp only [dbar, fderiv_comp_sub]

/-- `∂` commutes with translations. -/
theorem dz_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dz (fun w ↦ f (w - a)) z = dz f (z - a) := by
  simp only [dz, fderiv_comp_sub]

/-- `∂(e^f) = e^f ∂f`. -/
theorem dz_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dz f z := by
  simp only [dz, hf.hasFDerivAt.cexp.fderiv, _root_.smul_apply, smul_eq_mul]; ring

/-- `cplx φ` is as regular as `φ` at a point. -/
theorem contDiffAt_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ n φ z) :
    ContDiffAt ℝ n (cplx φ) z :=
  ofRealCLM.contDiff.contDiffAt.comp z hφ

/-- `dz f z` depends only on the germ of `f` at `z`. -/
theorem dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  simp only [dz, h.fderiv_eq]

/-- `dbar f z` depends only on the germ of `f` at `z`. -/
theorem dbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]

/-- `∂̄z = 0`. -/
theorem dbar_id (z : ℂ) : dbar (fun w ↦ w) z = 0 :=
  dbar_eq_zero_of_differentiableAt differentiableAt_id

/-- `∂̄` of a constant is `0`. -/
@[simp]
theorem dbar_const (c z : ℂ) : dbar (fun _ ↦ c) z = 0 := by
  simp [dbar]

/-- `∂` of a constant is `0`. -/
@[simp]
theorem dz_const (c z : ℂ) : dz (fun _ ↦ c) z = 0 := by
  simp [dz]

/-- `∂z = 1`. -/
theorem dz_id (z : ℂ) : dz (fun w ↦ w) z = 1 := by
  simp only [dz, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
  linear_combination (-(1 / 2 : ℂ)) * I_sq

/-- `∂φ = conj (∂̄φ)` for real `φ`. -/
theorem dz_cplx_eq_conj_dbar (φ : ℂ → ℝ) (z : ℂ) : dz (cplx φ) z = conj (dbar (cplx φ) z) := by
  rw [dbar_cplx_eq_conj_dz, conj_conj]

/-- `∂̄ G(|w|²) = G'(|w|²) w`. -/
theorem dbar_cplx_comp_normSq {G : ℝ → ℝ} {w : ℂ} (hG : DifferentiableAt ℝ G (‖w‖ ^ 2)) :
    dbar (cplx (fun u ↦ G (‖u‖ ^ 2))) w = ((deriv G (‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  have h : HasFDerivAt (fun u : ℂ ↦ G (‖u‖ ^ 2))
      (deriv G (‖w‖ ^ 2) • (2 • innerSL ℝ w : ℂ →L[ℝ] ℝ)) w :=
    hG.hasDerivAt.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  simp only [dbar, fderiv_cplx, h.fderiv]
  apply Complex.ext <;> simp [Complex.inner] <;> ring

/-- `∂̄u` is continuous on an open set where `u` is `C¹`. -/
theorem continuousOn_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (dbar u) Ω := by
  have h := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply continuousOn_const
  exact continuousOn_const.mul (h1.add (continuousOn_const.mul hI))

/-- `dz u` is continuous on the open set `Ω` if `u` is of class `C¹` there. -/
theorem continuousOn_dz {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (dz u) Ω := by
  have h := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply continuousOn_const
  exact continuousOn_const.mul (h1.sub (continuousOn_const.mul hI))

/-- `dbar f` is of class `C¹` if `f` is of class `C²`. -/
theorem contDiff_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dbar f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z 1) := h.clm_apply contDiff_const
  have hI : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.add (contDiff_const.mul hI))

/-- `dz f` is of class `C¹` if `f` is of class `C²`. -/
theorem contDiff_dz {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dz f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z 1) := h.clm_apply contDiff_const
  have hI : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.sub (contDiff_const.mul hI))

/-- `∂̄f` is compactly supported when `f` is. -/
theorem hasCompactSupport_dbar {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dbar f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp [dbar, hz]

/-- `dz f` has compact support when `f` has. -/
theorem hasCompactSupport_dz {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dz f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp [dz, hz]

/-- `dbar f` is continuous when `f` is of class `C¹`. -/
theorem continuous_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dbar f) :=
  continuousOn_univ.1 (continuousOn_dbar isOpen_univ hf.contDiffOn)

/-- `dz f` is continuous when `f` is of class `C¹`. -/
theorem continuous_dz {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dz f) :=
  continuousOn_univ.1 (continuousOn_dz isOpen_univ hf.contDiffOn)

/-- `dbar f` vanishes off the topological support of `f`. -/
theorem dbar_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dbar f z = 0 := by
  simp [dbar, fderiv_of_notMem_tsupport ℝ hz]

/-- `dz f` vanishes off the topological support of `f`. -/
theorem dz_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dz f z = 0 := by
  simp [dz, fderiv_of_notMem_tsupport ℝ hz]

/-- The topological support of `dbar f` is contained in the one of `f`. -/
theorem tsupport_dbar_subset (f : ℂ → ℂ) : tsupport (dbar f) ⊆ tsupport f :=
  closure_minimal (fun _ hz ↦ by_contra fun h ↦ hz (dbar_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

/-- The topological support of `dz f` is contained in the one of `f`. -/
theorem tsupport_dz_subset (f : ℂ → ℂ) : tsupport (dz f) ⊆ tsupport f :=
  closure_minimal (fun _ hz ↦ by_contra fun h ↦ hz (dz_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

/-- `cplx φ` is as regular as `φ`. -/
theorem contDiff_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (cplx φ) :=
  ofRealCLM.contDiff.comp hφ

/-- `cplx φ` has compact support if `φ` has. -/
theorem hasCompactSupport_cplx {φ : ℂ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (cplx φ) :=
  hφ.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

/-- `∂̄(-f) = -∂̄f`. -/
theorem dbar_neg (f : ℂ → ℂ) (z : ℂ) : dbar (fun w ↦ -f w) z = -dbar f z := by
  simp only [dbar, fderiv_fun_neg, _root_.neg_apply]; ring

/-- `∂(-f) = -∂f`. -/
theorem dz_neg (f : ℂ → ℂ) (z : ℂ) : dz (fun w ↦ -f w) z = -dz f z := by
  simp only [dz, fderiv_fun_neg, _root_.neg_apply]; ring

/-- `conj f` is real differentiable where `f` is. -/
theorem differentiableAt_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
  ((conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).differentiableAt


end AnalysisToolkit
