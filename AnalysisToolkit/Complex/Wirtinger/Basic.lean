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

Algebraic rules, chain rules (translations, holomorphic inner functions, `exp`, functions of `|z|²`)
and regularity of `dz` and `dbar`, and the complexification `cplx` of a real function.

The rules for sums, differences, products and opposites are stated for `fun w ↦ f w + g w` (and
`fun w ↦ f w - g w`, `fun w ↦ f w * g w`, `fun w ↦ -f w`), as in `fderiv_fun_add`: for `rw` with a
goal about `f + g`, unfold it first (`Pi.add_def`).

**Provenance.** `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0); proofs updated to Lean v4.37.0-rc2, `lap` renamed to `ddbar`.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

/-! ### Relation to Tau Ceti and to the real derivative -/

/-- `dz` is Tau Ceti's Wirtinger derivative, evaluated at `1`. -/
theorem dz_eq_wirtingerDeriv (f : ℂ → ℂ) (z : ℂ) : dz f z = TauCeti.wirtingerDeriv f z 1 := by
  rw [TauCeti.wirtingerDeriv_apply]
  simp [dz]

/-- `dbar` is Tau Ceti's conjugate Wirtinger derivative, evaluated at `1`. -/
theorem dbar_eq_conjWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) :
    dbar f z = TauCeti.conjWirtingerDeriv f z 1 := by
  rw [TauCeti.conjWirtingerDeriv_apply]
  simp [dbar]

/-- Every real-linear map `L : ℂ → ℂ` is `w ↦ A w + B w̄` with `A = ½(L1 − iLi)`,
`B = ½(L1 + iLi)`. -/
private theorem clm_apply_eq_wirtinger (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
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

/-- `dz f z` depends only on the germ of `f` at `z`. -/
theorem dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  simp only [dz, h.fderiv_eq]

/-- `dbar f z` depends only on the germ of `f` at `z`. -/
theorem dbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]

/-! ### Holomorphic functions -/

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

/-! ### Constants and the identity -/

/-- `∂` of a constant is `0`. -/
@[simp]
theorem dz_const (c z : ℂ) : dz (fun _ ↦ c) z = 0 := by
  simp [dz]

/-- `∂̄` of a constant is `0`. -/
@[simp]
theorem dbar_const (c z : ℂ) : dbar (fun _ ↦ c) z = 0 := by
  simp [dbar]

/-- `∂z = 1`. -/
@[simp]
theorem dz_id (z : ℂ) : dz (fun w ↦ w) z = 1 := by
  simp only [dz, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
  linear_combination (-(1 / 2 : ℂ)) * I_sq

/-- `∂̄z = 0`. -/
@[simp]
theorem dbar_id (z : ℂ) : dbar (fun w ↦ w) z = 0 :=
  dbar_eq_zero_of_differentiableAt differentiableAt_id

/-! ### Algebraic rules -/

/-- `∂(f + g) = ∂f + ∂g`. -/
theorem dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w + g w) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, _root_.add_apply]; ring

/-- `∂̄(f + g) = ∂̄f + ∂̄g`. -/
theorem dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_fun_add hf hg, _root_.add_apply]; ring

/-- `∂(f - g) = ∂f - ∂g`. -/
theorem dz_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w - g w) z = dz f z - dz g z := by
  simp only [dz, fderiv_fun_sub hf hg, _root_.sub_apply]; ring

/-- `∂̄(f - g) = ∂̄f - ∂̄g`. -/
theorem dbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar, fderiv_fun_sub hf hg, _root_.sub_apply]; ring

/-- `∂(-f) = -∂f`. -/
@[simp]
theorem dz_neg (f : ℂ → ℂ) (z : ℂ) : dz (fun w ↦ -f w) z = -dz f z := by
  simp only [dz, fderiv_fun_neg, _root_.neg_apply]; ring

/-- `∂̄(-f) = -∂̄f`. -/
@[simp]
theorem dbar_neg (f : ℂ → ℂ) (z : ℂ) : dbar (fun w ↦ -f w) z = -dbar f z := by
  simp only [dbar, fderiv_fun_neg, _root_.neg_apply]; ring

/-- `∂(c f) = c ∂f`, for every `f`. -/
theorem dz_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : dz (fun w ↦ c * f w) z = c * dz f z := by
  have h : fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z := by
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) z
  simp only [dz, h, _root_.smul_apply, smul_eq_mul]; ring

/-- `∂̄(c f) = c ∂̄f`, for every `f`. -/
theorem dbar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    dbar (fun w ↦ c * f w) z = c * dbar f z := by
  have h : fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z := by
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) z
  simp only [dbar, h, _root_.smul_apply, smul_eq_mul]; ring

/-- Leibniz rule for `∂`. -/
theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z := by
  simp only [dz, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

/-- Leibniz rule for `∂̄`. -/
theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z := by
  simp only [dbar, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

/-! ### Conjugation -/

/-- The conjugate of a real differentiable function is real differentiable. -/
theorem _root_.DifferentiableAt.conj_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
  ((conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).differentiableAt

/-- The real derivative commutes with conjugation of the values (also where `f` is not
differentiable, both sides being `0`). -/
theorem fderiv_conj_apply (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ (fun w ↦ conj (f w)) z v = conj (fderiv ℝ f z v) := by
  have h : fderiv ℝ (fun w ↦ conj (f w)) z =
      ((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).comp_fderiv
  rw [h]
  simp

/-- `∂(conj f) = conj (∂̄f)`, for every `f`. -/
theorem dz_conj (f : ℂ → ℂ) (z : ℂ) : dz (fun w ↦ conj (f w)) z = conj (dbar f z) := by
  simp only [dbar, dz, fderiv_conj_apply, map_mul, map_add, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

/-- `∂̄(conj f) = conj (∂f)`, for every `f`. -/
theorem dbar_conj (f : ℂ → ℂ) (z : ℂ) : dbar (fun w ↦ conj (f w)) z = conj (dz f z) := by
  simp only [dbar, dz, fderiv_conj_apply, map_mul, map_sub, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

/-! ### Real functions and their complexification -/

/-- `cplx φ` is as regular as `φ` at a point. -/
theorem contDiffAt_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ n φ z) :
    ContDiffAt ℝ n (cplx φ) z :=
  ofRealCLM.contDiff.contDiffAt.comp z hφ

/-- `cplx φ` is as regular as `φ`. -/
theorem contDiff_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (cplx φ) :=
  ofRealCLM.contDiff.comp hφ

/-- `cplx φ` has compact support if `φ` has. -/
theorem hasCompactSupport_cplx {φ : ℂ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (cplx φ) :=
  hφ.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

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

/-- `Dφ(z)w = 2 Re(∂φ(z) w)` for real `φ` (unconditional, since `fderiv_cplx` is). -/
theorem fderiv_apply_eq_two_mul_re_dz (φ : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ φ z w = 2 * (dz (cplx φ) z * w).re := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    apply Complex.ext <;> simp
  simp only [dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- `∂̄φ = conj (∂φ)` for real `φ`. -/
theorem dbar_cplx_eq_conj_dz (φ : ℂ → ℝ) (z : ℂ) : dbar (cplx φ) z = conj (dz (cplx φ) z) := by
  simp only [dbar, dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply, map_mul,
    map_sub, conj_I, map_div₀, map_one, map_ofNat, conj_ofReal]
  ring

/-- `∂φ = conj (∂̄φ)` for real `φ`. -/
theorem dz_cplx_eq_conj_dbar (φ : ℂ → ℝ) (z : ℂ) : dz (cplx φ) z = conj (dbar (cplx φ) z) := by
  rw [dbar_cplx_eq_conj_dz, conj_conj]

/-! ### Chain rules -/

/-- `∂` commutes with translations. -/
theorem dz_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dz (fun w ↦ f (w - a)) z = dz f (z - a) := by
  simp only [dz, fderiv_comp_sub]

/-- `∂̄` commutes with translations. -/
theorem dbar_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dbar (fun w ↦ f (w - a)) z = dbar f (z - a) := by
  simp only [dbar, fderiv_comp_sub]

/-- Chain rule for `∂` with a holomorphic inner function: `∂(f ∘ h) = (∂f ∘ h) h'`. -/
theorem dz_comp_of_differentiableAt {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (h z))
    (hh : DifferentiableAt ℂ h z) : dz (fun w ↦ f (h w)) z = dz f (h z) * deriv h z := by
  have hd := hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e : HasFDerivAt (fun w ↦ f (h w)) _ z := hf.hasFDerivAt.comp z hd
  rw [dz, e.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, fderiv_apply_eq_dz_dbar,
    map_mul, conj_I]
  linear_combination
    (-(1 / 2) * (dz f (h z) * deriv h z - dbar f (h z) * conj (deriv h z))) * I_sq

/-- Chain rule for `∂̄` with a holomorphic inner function: `∂̄(f ∘ h) = (∂̄f ∘ h) conj h'`. -/
theorem dbar_comp_of_differentiableAt {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (h z))
    (hh : DifferentiableAt ℂ h z) :
    dbar (fun w ↦ f (h w)) z = dbar f (h z) * conj (deriv h z) := by
  have hd := hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e : HasFDerivAt (fun w ↦ f (h w)) _ z := hf.hasFDerivAt.comp z hd
  rw [dbar, e.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, fderiv_apply_eq_dz_dbar,
    map_mul, conj_I]
  linear_combination
    (1 / 2 * (dz f (h z) * deriv h z - dbar f (h z) * conj (deriv h z))) * I_sq

/-- `∂(e^f) = e^f ∂f`. -/
theorem dz_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dz f z := by
  simp only [dz, hf.hasFDerivAt.cexp.fderiv, _root_.smul_apply, smul_eq_mul]; ring

/-- `∂̄(e^f) = e^f ∂̄f`. -/
theorem dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dbar f z := by
  simp only [dbar, hf.hasFDerivAt.cexp.fderiv, _root_.smul_apply, smul_eq_mul]; ring

/-- `∂̄ G(|w|²) = G'(|w|²) w`. -/
theorem dbar_cplx_comp_norm_sq {G : ℝ → ℝ} {w : ℂ} (hG : DifferentiableAt ℝ G (‖w‖ ^ 2)) :
    dbar (cplx (fun u ↦ G (‖u‖ ^ 2))) w = ((deriv G (‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  have h : HasFDerivAt (fun u : ℂ ↦ G (‖u‖ ^ 2))
      (deriv G (‖w‖ ^ 2) • (2 • innerSL ℝ w : ℂ →L[ℝ] ℝ)) w :=
    hG.hasDerivAt.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  simp only [dbar, fderiv_cplx, h.fderiv]
  apply Complex.ext <;> simp [Complex.inner] <;> ring

/-! ### Regularity -/

/-- `dz f` is of class `C^m` on the open set `Ω` if `f` is of class `C^n` there and `m + 1 ≤ n`. -/
theorem contDiffOn_dz {Ω : Set ℂ} {f : ℂ → ℂ} {m n : WithTop ℕ∞} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ n f Ω) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (dz f) Ω := by
  have h : ContDiffOn ℝ m (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ hmn
  have h1 : ContDiffOn ℝ m (fun z ↦ fderiv ℝ f z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ m (fun z ↦ fderiv ℝ f z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

/-- `dbar f` is of class `C^m` on the open set `Ω` if `f` is of class `C^n` there and
`m + 1 ≤ n`. -/
theorem contDiffOn_dbar {Ω : Set ℂ} {f : ℂ → ℂ} {m n : WithTop ℕ∞} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ n f Ω) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (dbar f) Ω := by
  have h : ContDiffOn ℝ m (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ hmn
  have h1 : ContDiffOn ℝ m (fun z ↦ fderiv ℝ f z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ m (fun z ↦ fderiv ℝ f z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))

/-- `dz f` is of class `C^m` if `f` is of class `C^n` and `m + 1 ≤ n`. -/
theorem contDiff_dz {f : ℂ → ℂ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (dz f) :=
  contDiffOn_univ.1 (contDiffOn_dz isOpen_univ hf.contDiffOn hmn)

/-- `dbar f` is of class `C^m` if `f` is of class `C^n` and `m + 1 ≤ n`. -/
theorem contDiff_dbar {f : ℂ → ℂ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (dbar f) :=
  contDiffOn_univ.1 (contDiffOn_dbar isOpen_univ hf.contDiffOn hmn)

/-- `dz u` is continuous on the open set `Ω` if `u` is of class `C¹` there. -/
theorem continuousOn_dz {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (dz u) Ω := by
  have h := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply continuousOn_const
  exact continuousOn_const.mul (h1.sub (continuousOn_const.mul hI))

/-- `∂̄u` is continuous on an open set where `u` is `C¹`. -/
theorem continuousOn_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (dbar u) Ω := by
  have h := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply continuousOn_const
  exact continuousOn_const.mul (h1.add (continuousOn_const.mul hI))

/-- `dz f` is continuous when `f` is of class `C¹`. -/
theorem continuous_dz {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dz f) :=
  continuousOn_univ.1 (continuousOn_dz isOpen_univ hf.contDiffOn)

/-- `dbar f` is continuous when `f` is of class `C¹`. -/
theorem continuous_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dbar f) :=
  continuousOn_univ.1 (continuousOn_dbar isOpen_univ hf.contDiffOn)

/-! ### Support -/

/-- `dz f` vanishes off the topological support of `f`. -/
theorem dz_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dz f z = 0 := by
  simp [dz, fderiv_of_notMem_tsupport ℝ hz]

/-- `dbar f` vanishes off the topological support of `f`. -/
theorem dbar_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dbar f z = 0 := by
  simp [dbar, fderiv_of_notMem_tsupport ℝ hz]

/-- The topological support of `dz f` is contained in the one of `f`. -/
theorem tsupport_dz_subset (f : ℂ → ℂ) : tsupport (dz f) ⊆ tsupport f :=
  closure_minimal (fun _ hz ↦ by_contra fun h ↦ hz (dz_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

/-- The topological support of `dbar f` is contained in the one of `f`. -/
theorem tsupport_dbar_subset (f : ℂ → ℂ) : tsupport (dbar f) ⊆ tsupport f :=
  closure_minimal (fun _ hz ↦ by_contra fun h ↦ hz (dbar_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

/-- `dz f` has compact support when `f` has. -/
theorem hasCompactSupport_dz {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dz f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp [dz, hz]

/-- `∂̄f` is compactly supported when `f` is. -/
theorem hasCompactSupport_dbar {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dbar f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp [dbar, hz]

end AnalysisToolkit
