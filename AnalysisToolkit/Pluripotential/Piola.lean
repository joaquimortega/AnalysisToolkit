/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Hessian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Integration by parts for the Monge–Ampère density

The rows of the adjugate matrix of the complex Hessian of a smooth function have divergence zero
(Piola identity, `sum_wirt_adjugate`). Hence the operator `g ↦ tr (adj H(w) H(g))` is symmetric
(`integral_mul_trace_adjugate`): both sides equal `-∑ᵢⱼ ∫ adj H(w)ⱼᵢ ∂ᵢf ∂̄ⱼg`. With Jacobi's
formula on the segment from `v` to `u` this expresses `∫ f (det H(u) - det H(v))`
(`integral_mul_det_sub`); if `u - v` has compact support, `∫ (det H(u) - det H(v)) = 0`
(`integral_det_sub_eq_zero`).

The coordinate derivatives `wirt`, `wirtBar` are Tau Ceti's `TauCeti.wirtingerDeriv` and
`TauCeti.conjWirtingerDeriv` on the basis vectors (`wirt_eq_wirtingerDeriv`,
`wirtBar_eq_conjWirtingerDeriv`).

**Provenance.** `Pluripotential/Piola.lean` of MR4348905 (same author, Apache-2.0). The two lemmas
on Tau Ceti's derivatives were private there.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- The derivative `∂f/∂zᵢ = ½ (∂f/∂xᵢ - i ∂f/∂yᵢ)`. -/
@[expose] noncomputable def wirt (i : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (fderiv ℝ f z (EuclideanSpace.single i 1) -
    Complex.I * fderiv ℝ f z (Complex.I • EuclideanSpace.single i 1)) / 2

/-- The derivative `∂f/∂z̄ᵢ = ½ (∂f/∂xᵢ + i ∂f/∂yᵢ)`. -/
@[expose] noncomputable def wirtBar (i : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (fderiv ℝ f z (EuclideanSpace.single i 1) +
    Complex.I * fderiv ℝ f z (Complex.I • EuclideanSpace.single i 1)) / 2

/-! ### Calculus of the Wirtinger derivatives -/

/-- `wirt` is Tau Ceti's Wirtinger derivative on a basis vector. -/
theorem wirt_eq_wirtingerDeriv (i : Fin n) (f : Cn n → ℂ) :
    wirt i f = fun z ↦ TauCeti.wirtingerDeriv f z (EuclideanSpace.single i 1) := by
  funext z
  simp only [wirt, TauCeti.wirtingerDeriv_apply, smul_eq_mul]
  ring

/-- `wirtBar` is Tau Ceti's conjugate Wirtinger derivative on a basis vector. -/
theorem wirtBar_eq_conjWirtingerDeriv (i : Fin n) (f : Cn n → ℂ) :
    wirtBar i f = fun z ↦ TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single i 1) := by
  funext z
  simp only [wirtBar, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
  ring

/-- The directional derivative of a smooth function in a fixed direction is smooth. -/
private theorem contDiff_fderiv_apply_const {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (v : Cn n) :
    ContDiff ℝ ∞ fun z ↦ fderiv ℝ f z v :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- `wirt` preserves smoothness. -/
private theorem contDiff_wirt {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (wirt i f) := by
  rw [wirt_eq_wirtingerDeriv]
  exact contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.wirtingerDeriv_apply le_rfl _

/-- `wirtBar` preserves smoothness. -/
private theorem contDiff_wirtBar {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (wirtBar i f) := by
  rw [wirtBar_eq_conjWirtingerDeriv]
  exact contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.conjWirtingerDeriv_apply le_rfl _

/-- `wirt` preserves compact support. -/
private theorem hasCompactSupport_wirt {g : Cn n → ℂ} (hc : HasCompactSupport g) (i : Fin n) :
    HasCompactSupport (wirt i g) :=
  (hc.fderiv ℝ).comp_left (g := fun L : Cn n →L[ℝ] ℂ ↦
    (L (EuclideanSpace.single i 1) -
      Complex.I * L (Complex.I • EuclideanSpace.single i 1)) / 2) (by simp)

/-- `wirtBar` preserves compact support. -/
private theorem hasCompactSupport_wirtBar {g : Cn n → ℂ} (hc : HasCompactSupport g) (i : Fin n) :
    HasCompactSupport (wirtBar i g) :=
  (hc.fderiv ℝ).comp_left (g := fun L : Cn n →L[ℝ] ℂ ↦
    (L (EuclideanSpace.single i 1) +
      Complex.I * L (Complex.I • EuclideanSpace.single i 1)) / 2) (by simp)

/-- The derivatives `∂/∂zᵢ` and `∂/∂zₖ` commute. -/
private theorem wirt_comm {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (i k : Fin n) (z : Cn n) :
    wirt i (wirt k f) z = wirt k (wirt i f) z := by
  simp only [wirt_eq_wirtingerDeriv]
  exact TauCeti.wirtingerDeriv_wirtingerDeriv_comm
    (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) _ _

/-- The derivatives `∂/∂zᵢ` and `∂/∂z̄ⱼ` commute. -/
private theorem wirt_wirtBar_comm {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin n) (z : Cn n) :
    wirt i (wirtBar j f) z = wirtBar j (wirt i f) z := by
  simp only [wirt_eq_wirtingerDeriv, wirtBar_eq_conjWirtingerDeriv]
  exact TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm
    (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) _ _

/-- The product rule for `wirt`. -/
private theorem wirt_mul {f g : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    wirt i (fun w ↦ f w * g w) z = wirt i f z * g z + f z * wirt i g z := by
  simp only [wirt_eq_wirtingerDeriv, ← smul_eq_mul (a := f _),
    TauCeti.wirtingerDeriv_smul_apply hf hg]
  simp only [smul_eq_mul]
  ring

/-- The product rule for `wirtBar`. -/
private theorem wirtBar_mul {f g : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    wirtBar i (fun w ↦ f w * g w) z = wirtBar i f z * g z + f z * wirtBar i g z := by
  simp only [wirtBar_eq_conjWirtingerDeriv, TauCeti.conjWirtingerDeriv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- `∂̄ (conj f) = conj (∂ f)`. -/
private theorem wirtBar_conj (f : Cn n → ℂ) (i : Fin n) (z : Cn n) :
    wirtBar i (fun w ↦ starRingEnd ℂ (f w)) z = starRingEnd ℂ (wirt i f z) := by
  simp only [wirt_eq_wirtingerDeriv, wirtBar_eq_conjWirtingerDeriv,
    TauCeti.conjWirtingerDeriv_conj_comp_apply]

/-! ### The Piola identity -/

/-- A smooth real function is smooth as a complex valued function. -/
private theorem contDiff_ofReal_comp {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun w ↦ (u w : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hu

/-- The complex Hessian is `∂ᵢ ∂̄ⱼ u`. -/
theorem complexHessian_eq_wirt {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (i j : Fin n) :
    complexHessian u z i j = wirt i (wirtBar j fun w ↦ (u w : ℂ)) z := by
  have h2 : ContDiffAt ℝ 2 u z := hu.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  simp only [wirt_eq_wirtingerDeriv, wirtBar_eq_conjWirtingerDeriv]
  rw [TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm h2,
    complexHessian_apply_leviForm h2]

/-- The complex Hessian is `∂̄ⱼ ∂ᵢ u`. -/
theorem complexHessian_eq_wirtBar {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (i j : Fin n) :
    complexHessian u z i j = wirtBar j (wirt i fun w ↦ (u w : ℂ)) z := by
  rw [complexHessian_eq_wirt hu, wirt_wirtBar_comm (contDiff_ofReal_comp hu)]

section Det

open scoped Matrix.Norms.Operator

/-- Chain rule for `wirt` and `det`, by rows. -/
private theorem wirt_det (A : Cn n → Matrix (Fin n) (Fin n) ℂ) (z : Cn n) (i : Fin n)
    (hA : ∀ k l, DifferentiableAt ℝ (fun y ↦ A y k l) z) :
    wirt i (fun y ↦ (A y).det) z =
      ∑ k, ((A z).updateRow k fun l ↦ wirt i (fun y ↦ A y k l) z).det := by
  have hd (v : Cn n) : fderiv ℝ (fun y ↦ (A y).det) z v =
      ∑ k, ((A z).updateRow k fun l ↦ fderiv ℝ (fun y ↦ A y k l) z v).det := by
    let R : (Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
    let D : Cn n →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      R.comp (ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun l ↦
          fderiv ℝ (fun y ↦ A y k l) z)
    have hAd : HasFDerivAt A D z :=
      R.hasFDerivAt.comp z (f := fun y k l ↦ A y k l)
        (hasFDerivAt_pi.2 fun k ↦ hasFDerivAt_pi.2 fun l ↦ (hA k l).hasFDerivAt)
    have h2 := (((Matrix.differentiable_det (𝕜 := ℂ) (A z)).hasFDerivAt).restrictScalars ℝ).comp
      z hAd
    have h3 : fderiv ℝ (fun y ↦ (A y).det) z v = fderiv ℂ Matrix.det (A z) (D v) := by
      have := congrArg (fun L : Cn n →L[ℝ] ℂ ↦ L v) h2.fderiv
      exact this
    rw [h3, Matrix.fderiv_det_eq_sum_updateRow]
    rfl
  simp only [wirt, hd]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin (a b : Fin n → ℂ) :
      (((A z).updateRow k a).det - Complex.I * ((A z).updateRow k b).det) / 2 =
        ((A z).updateRow k ((2 : ℂ)⁻¹ • (a + (-Complex.I) • b))).det := by
    rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    ring
  rw [hlin]
  congr 2
  ext l
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The derivative of `det` along a segment of matrices. -/
private theorem hasDerivAt_det_segment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B D : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (B + (t : ℂ) • D).det)
      (((B + (s : ℂ) • D).adjugate * D).trace) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ B + (t : ℂ) • D) D s := by
    have h := ((hasDerivAt_id s).ofReal_comp.smul_const D).const_add B
    simp only [id_eq, Complex.ofReal_one, one_smul] at h
    exact h
  have h2 := ((Matrix.differentiable_det (𝕜 := ℂ)
    (B + (s : ℂ) • D)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
  have h3 : HasDerivAt (fun t : ℝ ↦ (B + (t : ℂ) • D).det)
      (fderiv ℂ Matrix.det (B + (s : ℂ) • D) D) s := h2
  rwa [Matrix.fderiv_det_apply_adjugate] at h3

end Det

/-- The derivative of an entry of the adjugate, with one fixed row. -/
private theorem wirt_adjugate (A : Cn n → Matrix (Fin n) (Fin n) ℂ) (z : Cn n) (i j : Fin n)
    (hA : ∀ k l, DifferentiableAt ℝ (fun y ↦ A y k l) z) :
    wirt i (fun y ↦ (A y).adjugate j i) z = ∑ k, if k = i then 0 else
      (((A z).updateRow i (Pi.single j 1)).updateRow k
        fun l ↦ wirt i (fun y ↦ A y k l) z).det := by
  simp only [Matrix.adjugate_apply]
  rw [wirt_det]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · subst h
      refine Matrix.det_eq_zero_of_row_eq_zero k fun l ↦ ?_
      simp [wirt]
    · congr 2
      ext l
      simp [Matrix.updateRow_ne h]
  · intro k l
    by_cases h : k = i
    · subst h
      simp
    · simpa [Matrix.updateRow_ne h] using hA k l

/-- The Piola identity for a matrix field with `∂ᵢ A k l = ∂ₖ A i l`. -/
private theorem sum_wirt_adjugate_of_comm (A : Cn n → Matrix (Fin n) (Fin n) ℂ) (z : Cn n)
    (hA : ∀ k l, DifferentiableAt ℝ (fun y ↦ A y k l) z)
    (hc : ∀ i k l, wirt i (fun y ↦ A y k l) z = wirt k (fun y ↦ A y i l) z) (j : Fin n) :
    ∑ i, wirt i (fun y ↦ (A y).adjugate j i) z = 0 := by
  simp only [fun i ↦ wirt_adjugate A z i j hA]
  set C : Fin n → Fin n → ℂ := fun i k ↦ if k = i then 0 else
    (((A z).updateRow i (Pi.single j 1)).updateRow k
      fun l ↦ wirt i (fun y ↦ A y k l) z).det with hC
  have hanti (i k : Fin n) : C i k = -C k i := by
    by_cases h : k = i
    · subst h
      simp [hC]
    · simp only [hC, h, Ne.symm h, ite_false, hc i k]
      exact Matrix.det_updateRow_updateRow_swap (A z) i k _ _ (Ne.symm h)
  have h2 : ∑ i, ∑ k, C i k = -∑ i, ∑ k, C i k := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hanti i k
  exact self_eq_neg.1 h2

/-- **Piola identity**: the divergence of the rows of the adjugate matrix of the complex Hessian of
a smooth function is zero. -/
theorem sum_wirt_adjugate {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (j : Fin n) :
    ∑ i, wirt i (fun w ↦ (complexHessian u w).adjugate j i) z = 0 := by
  have hf := contDiff_ofReal_comp hu
  refine sum_wirt_adjugate_of_comm (fun w ↦ complexHessian u w) z (fun k l ↦
    ((contDiff_complexHessian_apply hu k l).differentiable (by simp)).differentiableAt)
    (fun i k l ↦ ?_) j
  have h (m : Fin n) : (fun y ↦ complexHessian u y m l) =
      wirt m (wirtBar l fun w ↦ (u w : ℂ)) :=
    funext fun y ↦ complexHessian_eq_wirt hu y m l
  rw [h k, h i]
  exact wirt_comm (contDiff_wirtBar hf l) i k z

/-- The Piola identity for the columns: their divergence, with the derivatives `∂/∂z̄ⱼ`, is zero. -/
theorem sum_wirtBar_adjugate {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (i : Fin n) :
    ∑ j, wirtBar j (fun w ↦ (complexHessian u w).adjugate j i) z = 0 := by
  have h (j : Fin n) : (fun w ↦ (complexHessian u w).adjugate j i) =
      fun w ↦ starRingEnd ℂ ((complexHessian u w).adjugate i j) := by
    funext w
    have hH := isHermitian_complexHessian (z := w) (u := u)
      (hu.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    exact (hH.adjugate.apply j i).symm
  simp only [h, wirtBar_conj]
  rw [← map_sum, sum_wirt_adjugate hu, map_zero]

/-- Integration by parts for the derivative `D_v + c D_w`. -/
private theorem integral_mul_fderiv_add {f g : Cn n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v w : Cn n) (c : ℂ) :
    ∫ z, f z * (fderiv ℝ g z v + c * fderiv ℝ g z w) =
      -∫ z, (fderiv ℝ f z v + c * fderiv ℝ f z w) * g z := by
  have h1 (v : Cn n) : Integrable fun z ↦ fderiv ℝ f z v * g z :=
    ((contDiff_fderiv_apply_const hf v).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h2 (v : Cn n) : Integrable fun z ↦ f z * fderiv ℝ g z v :=
    (hf.continuous.mul
      (contDiff_fderiv_apply_const hg v).continuous).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ v).mul_left
  have h3 : Integrable fun z ↦ f z * g z :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have key (v : Cn n) : ∫ z, f z * fderiv ℝ g z v = -∫ z, fderiv ℝ f z v * g z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h1 v) (h2 v) h3
      (fun x _ ↦ (hf.differentiable (by simp)).differentiableAt)
      (fun x _ ↦ (hg.differentiable (by simp)).differentiableAt)
  have hl : (fun z ↦ f z * (fderiv ℝ g z v + c * fderiv ℝ g z w)) = fun z ↦
      f z * fderiv ℝ g z v + c * (f z * fderiv ℝ g z w) := by
    funext z
    ring
  have hr : (fun z ↦ (fderiv ℝ f z v + c * fderiv ℝ f z w) * g z) = fun z ↦
      fderiv ℝ f z v * g z + c * (fderiv ℝ f z w * g z) := by
    funext z
    ring
  rw [hl, hr, integral_add (h2 v) ((h2 w).const_mul _), integral_add (h1 v) ((h1 w).const_mul _)]
  simp only [integral_const_mul, key]
  ring

/-- Integration by parts: `∫ f ∂ᵢg = -∫ (∂ᵢf) g` for smooth `f`, `g`, if `g` has compact support. -/
theorem integral_mul_wirt {f g : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin n) :
    ∫ z, f z * wirt i g z = -∫ z, wirt i f z * g z := by
  have h (φ : Cn n → ℂ) (z : Cn n) : wirt i φ z =
      (fderiv ℝ φ z (EuclideanSpace.single i 1) +
        -Complex.I * fderiv ℝ φ z (Complex.I • EuclideanSpace.single i 1)) / 2 := by
    rw [wirt]
    ring
  simp only [h, mul_div_assoc', div_mul_eq_mul_div, integral_div,
    integral_mul_fderiv_add hf hg hc, neg_div]

/-- Integration by parts: `∫ f ∂̄ᵢg = -∫ (∂̄ᵢf) g` for smooth `f`, `g`, if `g` has compact support.
-/
theorem integral_mul_wirtBar {f g : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin n) :
    ∫ z, f z * wirtBar i g z = -∫ z, wirtBar i f z * g z := by
  simp only [wirtBar, mul_div_assoc', div_mul_eq_mul_div, integral_div,
    integral_mul_fderiv_add hf hg hc, neg_div]

/-- The entries of the adjugate of the complex Hessian of a smooth function are smooth. -/
private theorem contDiff_adjugate_complexHessian {w : Cn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (a b : Fin n) : ContDiff ℝ ∞ fun z ↦ (complexHessian w z).adjugate a b := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ (contDiff_prod fun k _ ↦ ?_)
  by_cases h : σ k = b
  · simp only [h, Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact contDiff_complexHessian_apply hw _ _

/-- The trace of `adj H(w) H(h)`, written as a sum over the entries. -/
private theorem trace_adjugate_mul_complexHessian (w h : Cn n → ℝ) (z : Cn n) :
    ((complexHessian w z).adjugate * complexHessian h z).trace =
      ∑ j, ∑ i, (complexHessian w z).adjugate j i * complexHessian h z i j := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- Integration by parts in `zᵢ` of `∫ (F a) ∂ᵢ∂̄ⱼG`. -/
private theorem integral_mul_wirt_wirtBar {F a G : Cn n → ℂ} (hF : ContDiff ℝ ∞ F)
    (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (i j : Fin n) :
    ∫ z, (F z * a z) * wirt i (wirtBar j G) z =
      -(∫ z, a z * wirt i F z * wirtBar j G z) - ∫ z, F z * wirt i a z * wirtBar j G z := by
  have hint {b c : Cn n → ℂ} (hb : Continuous b) (hc : Continuous c)
      (hcc : HasCompactSupport c) : Integrable fun z ↦ b z * c z :=
    (hb.mul hc).integrable_of_hasCompactSupport hcc.mul_left
  have i3 : Integrable fun z ↦ a z * wirt i F z * wirtBar j G z :=
    hint (ha.continuous.mul (contDiff_wirt hF i).continuous)
      (contDiff_wirtBar hG j).continuous (hasCompactSupport_wirtBar hGc j)
  have i4 : Integrable fun z ↦ F z * wirt i a z * wirtBar j G z :=
    hint (hF.continuous.mul (contDiff_wirt ha i).continuous)
      (contDiff_wirtBar hG j).continuous (hasCompactSupport_wirtBar hGc j)
  rw [integral_mul_wirt (f := fun z ↦ F z * a z) (hF.mul ha) (contDiff_wirtBar hG j)
    (hasCompactSupport_wirtBar hGc j)]
  have : (fun z ↦ wirt i (fun z ↦ F z * a z) z * wirtBar j G z) = fun z ↦
      a z * wirt i F z * wirtBar j G z + F z * wirt i a z * wirtBar j G z := by
    funext z
    rw [wirt_mul ((hF.differentiable (by simp)).differentiableAt)
      ((ha.differentiable (by simp)).differentiableAt)]
    ring
  rw [this, integral_add i3 i4]
  ring

/-- Integration by parts in `z̄ⱼ` of `∫ (G a) ∂̄ⱼ∂ᵢF`. -/
private theorem integral_mul_wirtBar_wirt {F a G : Cn n → ℂ} (hF : ContDiff ℝ ∞ F)
    (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (i j : Fin n) :
    ∫ z, (G z * a z) * wirtBar j (wirt i F) z =
      -(∫ z, a z * wirt i F z * wirtBar j G z) - ∫ z, wirt i F z * wirtBar j a z * G z := by
  have hint {b c : Cn n → ℂ} (hb : Continuous b) (hc : Continuous c)
      (hcc : HasCompactSupport c) : Integrable fun z ↦ b z * c z :=
    (hb.mul hc).integrable_of_hasCompactSupport hcc.mul_left
  have i3 : Integrable fun z ↦ a z * wirt i F z * wirtBar j G z :=
    hint (ha.continuous.mul (contDiff_wirt hF i).continuous)
      (contDiff_wirtBar hG j).continuous (hasCompactSupport_wirtBar hGc j)
  have i5 : Integrable fun z ↦ wirt i F z * wirtBar j a z * G z :=
    hint ((contDiff_wirt hF i).continuous.mul (contDiff_wirtBar ha j).continuous)
      hG.continuous hGc
  have hGa : HasCompactSupport fun z ↦ G z * a z := hGc.mul_right
  have h := integral_mul_wirtBar (f := wirt i F) (g := fun z ↦ G z * a z)
    (contDiff_wirt hF i) (hG.mul ha) hGa j
  have hl : (fun z ↦ (G z * a z) * wirtBar j (wirt i F) z) = fun z ↦
      wirtBar j (wirt i F) z * (G z * a z) := by
    funext z; ring
  have hr : (fun z ↦ wirt i F z * wirtBar j (fun z ↦ G z * a z) z) = fun z ↦
      a z * wirt i F z * wirtBar j G z + wirt i F z * wirtBar j a z * G z := by
    funext z
    rw [wirtBar_mul ((hG.differentiable (by simp)).differentiableAt)
      ((ha.differentiable (by simp)).differentiableAt)]
    ring
  rw [hr, integral_add i3 i5] at h
  rw [hl]
  linear_combination h

/-- `∫ f tr (adj H(w) H(g)) = -∑ᵢⱼ ∫ adj H(w)ⱼᵢ ∂ᵢf ∂̄ⱼg`: integrate by parts in `zᵢ` and use the
Piola identity. -/
private theorem integral_mul_trace_adjugate_eq_left {w f g : Cn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z, (f z : ℂ) * ((complexHessian w z).adjugate * complexHessian g z).trace =
      -∑ j, ∑ i, ∫ z, (complexHessian w z).adjugate j i * wirt i (fun y ↦ (f y : ℂ)) z *
        wirtBar j (fun y ↦ (g y : ℂ)) z := by
  set A : Fin n → Fin n → Cn n → ℂ := fun a b z ↦ (complexHessian w z).adjugate a b with hAdef
  set F : Cn n → ℂ := fun z ↦ (f z : ℂ)
  set G : Cn n → ℂ := fun z ↦ (g z : ℂ)
  have hA (a b : Fin n) : ContDiff ℝ ∞ (A a b) := contDiff_adjugate_complexHessian hw a b
  have hF : ContDiff ℝ ∞ F := contDiff_ofReal_comp hf
  have hG : ContDiff ℝ ∞ G := contDiff_ofReal_comp hg
  have hGc : HasCompactSupport G := hc.comp_left Complex.ofReal_zero
  have hint {a b : Cn n → ℂ} (ha : Continuous a) (hb : Continuous b)
      (hbc : HasCompactSupport b) : Integrable fun z ↦ a z * b z :=
    (ha.mul hb).integrable_of_hasCompactSupport hbc.mul_left
  have i1 (i j : Fin n) : Integrable fun z ↦ (F z * A j i z) * wirt i (wirtBar j G) z :=
    hint (hF.continuous.mul (hA j i).continuous)
      (contDiff_wirt (contDiff_wirtBar hG j) i).continuous
      (hasCompactSupport_wirt (hasCompactSupport_wirtBar hGc j) i)
  have i4 (i j : Fin n) : Integrable fun z ↦ F z * wirt i (A j i) z * wirtBar j G z :=
    hint (hF.continuous.mul (contDiff_wirt (hA j i) i).continuous)
      (contDiff_wirtBar hG j).continuous (hasCompactSupport_wirtBar hGc j)
  have e1 (i j : Fin n) : ∫ z, (F z * A j i z) * wirt i (wirtBar j G) z =
      -(∫ z, A j i z * wirt i F z * wirtBar j G z) -
        ∫ z, F z * wirt i (A j i) z * wirtBar j G z :=
    integral_mul_wirt_wirtBar hF (hA j i) hG hGc i j
  have z1 (j : Fin n) : ∑ i, ∫ z, F z * wirt i (A j i) z * wirtBar j G z = 0 := by
    rw [← integral_finsetSum _ fun i _ ↦ i4 i j]
    refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hAdef, sum_wirt_adjugate hw, mul_zero,
      zero_mul, Pi.zero_apply]
  have L : ∫ z, F z * ((complexHessian w z).adjugate * complexHessian g z).trace =
      ∑ j, ∑ i, ∫ z, (F z * A j i z) * wirt i (wirtBar j G) z := by
    have : (fun z ↦ F z * ((complexHessian w z).adjugate * complexHessian g z).trace) =
        fun z ↦ ∑ j, ∑ i, (F z * A j i z) * wirt i (wirtBar j G) z := by
      funext z
      simp only [trace_adjugate_mul_complexHessian, Finset.mul_sum, complexHessian_eq_wirt hg,
        mul_assoc, A, G]
    rw [this, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ i1 i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun i _ ↦ i1 i j
  change ∫ z, F z * _ = _
  rw [L]
  simp only [e1, Finset.sum_sub_distrib, z1, Finset.sum_neg_distrib,
    sub_zero, A]

/-- `∫ g tr (adj H(w) H(f))` equals the same expression `-∑ᵢⱼ ∫ adj H(w)ⱼᵢ ∂ᵢf ∂̄ⱼg`: integrate
by parts in `z̄ⱼ`. -/
private theorem integral_mul_trace_adjugate_eq_right {w f g : Cn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z, (g z : ℂ) * ((complexHessian w z).adjugate * complexHessian f z).trace =
      -∑ j, ∑ i, ∫ z, (complexHessian w z).adjugate j i * wirt i (fun y ↦ (f y : ℂ)) z *
        wirtBar j (fun y ↦ (g y : ℂ)) z := by
  set A : Fin n → Fin n → Cn n → ℂ := fun a b z ↦ (complexHessian w z).adjugate a b with hAdef
  set F : Cn n → ℂ := fun z ↦ (f z : ℂ)
  set G : Cn n → ℂ := fun z ↦ (g z : ℂ)
  have hA (a b : Fin n) : ContDiff ℝ ∞ (A a b) := contDiff_adjugate_complexHessian hw a b
  have hF : ContDiff ℝ ∞ F := contDiff_ofReal_comp hf
  have hG : ContDiff ℝ ∞ G := contDiff_ofReal_comp hg
  have hGc : HasCompactSupport G := hc.comp_left Complex.ofReal_zero
  have hint {a b : Cn n → ℂ} (ha : Continuous a) (hb : Continuous b)
      (hbc : HasCompactSupport b) : Integrable fun z ↦ a z * b z :=
    (ha.mul hb).integrable_of_hasCompactSupport hbc.mul_left
  have i2 (i j : Fin n) : Integrable fun z ↦ (G z * A j i z) * wirtBar j (wirt i F) z := by
    refine (hint ((contDiff_wirtBar (contDiff_wirt hF i) j).continuous.mul (hA j i).continuous)
      hG.continuous hGc).congr (.of_forall fun z ↦ ?_)
    simp only [Pi.mul_apply]
    ring
  have i5 (i j : Fin n) : Integrable fun z ↦ wirt i F z * wirtBar j (A j i) z * G z :=
    hint ((contDiff_wirt hF i).continuous.mul (contDiff_wirtBar (hA j i) j).continuous)
      hG.continuous hGc
  have e2 (i j : Fin n) : ∫ z, (G z * A j i z) * wirtBar j (wirt i F) z =
      -(∫ z, A j i z * wirt i F z * wirtBar j G z) -
        ∫ z, wirt i F z * wirtBar j (A j i) z * G z :=
    integral_mul_wirtBar_wirt hF (hA j i) hG hGc i j
  have z2 (i : Fin n) : ∑ j, ∫ z, wirt i F z * wirtBar j (A j i) z * G z = 0 := by
    rw [← integral_finsetSum _ fun j _ ↦ i5 i j]
    refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hAdef, sum_wirtBar_adjugate hw, mul_zero,
      zero_mul, Pi.zero_apply]
  have R : ∫ z, G z * ((complexHessian w z).adjugate * complexHessian f z).trace =
      ∑ j, ∑ i, ∫ z, (G z * A j i z) * wirtBar j (wirt i F) z := by
    have : (fun z ↦ G z * ((complexHessian w z).adjugate * complexHessian f z).trace) =
        fun z ↦ ∑ j, ∑ i, (G z * A j i z) * wirtBar j (wirt i F) z := by
      funext z
      simp only [trace_adjugate_mul_complexHessian, Finset.mul_sum, complexHessian_eq_wirtBar hf,
        mul_assoc, A, F]
    rw [this, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ i2 i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun i _ ↦ i2 i j
  change ∫ z, G z * _ = _
  rw [R]
  simp only [e2, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ ∫ z, wirt i F z * wirtBar j (A j i) z * G z)]
  simp only [z2, Finset.sum_const_zero, sub_zero, A]

/-- The operator `g ↦ tr (adj H(w) H(g))` is symmetric:
`∫ f tr (adj H(w) H(g)) = ∫ g tr (adj H(w) H(f))` for smooth `f`, `g`, if `g` has compact
support. -/
theorem integral_mul_trace_adjugate {w f g : Cn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z, (f z : ℂ) * ((complexHessian w z).adjugate * complexHessian g z).trace =
      ∫ z, (g z : ℂ) * ((complexHessian w z).adjugate * complexHessian f z).trace := by
  rw [integral_mul_trace_adjugate_eq_left hw hf hg hc,
    integral_mul_trace_adjugate_eq_right hw hf hg hc]

/-- Jacobi's formula, integrated on a segment of matrices:
`det A - det B = ∫₀¹ tr (adj (B + s (A - B)) (A - B)) ds`. -/
theorem det_sub_det_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    A.det - B.det =
      ∫ s in (0 : ℝ)..1, ((B + (s : ℂ) • (A - B)).adjugate * (A - B)).trace := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_det_segment B (A - B) s)]
  · simp
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (Continuous.matrix_adjugate (by fun_prop)).matrix_mul continuous_const |>.matrix_trace

/-- A continuous function on `[0, 1] × ℂⁿ` which vanishes for `z` outside a compact set is
integrable. -/
private theorem integrable_uncurry_uIoc_of_hasCompactSupport {Φ : ℝ → Cn n → ℂ}
    (hΦ : Continuous (Function.uncurry Φ)) {K : Set (Cn n)} (hK : IsCompact (closure K))
    (h0 : ∀ s z, z ∉ closure K → Φ s z = 0) :
    Integrable (Function.uncurry Φ) ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  have h1 : IntegrableOn (Function.uncurry Φ) (Icc (0 : ℝ) 1 ×ˢ closure K)
      (volume.prod volume) :=
    hΦ.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  have h3 : IntegrableOn (Function.uncurry Φ) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod volume) := by
    refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) fun p hp ↦ ?_
    exact h0 p.1 p.2 fun h ↦ hp.2 ⟨hp.1.1, h⟩
  refine h3.mono_set (prod_mono ?_ Subset.rfl)
  rw [uIoc_of_le zero_le_one]
  exact Ioc_subset_Icc_self

/-- The difference of two determinants of complex Hessians, tested with a smooth `f` of compact
support: `∫ f (det H(u) - det H(v)) = ∫₀¹ ∫ (u - v) tr (adj H(w_s) H(f)) ds`, where
`w_s = v + s (u - v)`. -/
theorem integral_mul_det_sub {u v f : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z, (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det) =
      ∫ s in (0 : ℝ)..1, ∫ z, ((u z - v z : ℝ) : ℂ) *
        ((complexHessian (fun w ↦ v w + s * (u w - v w)) z).adjugate *
          complexHessian f z).trace := by
  set d : Cn n → ℝ := fun z ↦ u z - v z with hd
  have hdc : ContDiff ℝ ∞ d := hu.sub hv
  set ws : ℝ → Cn n → ℝ := fun s w ↦ v w + s * (u w - v w)
  have hwsc (s : ℝ) : ContDiff ℝ ∞ (ws s) := hv.add (contDiff_const.mul hdc)
  have h2 {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Cn n) : ContDiffAt ℝ 2 φ z :=
    hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hHu (z : Cn n) : complexHessian u z = complexHessian v z + complexHessian d z := by
    rw [← complexHessian_add (h2 hv z) (h2 hdc z)]
    congr 1
    funext w
    simp [hd]
  have hHws (s : ℝ) (z : Cn n) :
      complexHessian (ws s) z = complexHessian v z + (s : ℂ) • complexHessian d z := by
    rw [← complexHessian_const_mul s,
      ← complexHessian_add (h2 hv z) (h2 (contDiff_const.mul hdc) z)]
  set Φ : ℝ → Cn n → ℂ := fun s z ↦ (f z : ℂ) *
    ((complexHessian v z + (s : ℂ) • complexHessian d z).adjugate * complexHessian d z).trace
    with hΦ
  have hpt (z : Cn n) : (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det) =
      ∫ s in (0 : ℝ)..1, Φ s z := by
    rw [det_sub_det_eq_integral, ← intervalIntegral.integral_const_mul]
    simp only [hΦ, hHu z, add_sub_cancel_left]
  have hcont : Continuous (Function.uncurry Φ) := by
    have hM {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
        Continuous fun p : ℝ × Cn n ↦ complexHessian φ p.2 :=
      (continuous_matrix fun i j ↦ (contDiff_complexHessian_apply hφ i j).continuous).comp
        continuous_snd
    have hs : Continuous fun p : ℝ × Cn n ↦ (p.1 : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact (Complex.continuous_ofReal.comp (hf.continuous.comp continuous_snd)).mul
      (((hM hv).add (hs.smul (hM hdc))).matrix_adjugate.matrix_mul (hM hdc)).matrix_trace
  have hint : Integrable (Function.uncurry Φ)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) :=
    integrable_uncurry_uIoc_of_hasCompactSupport (K := Function.support f) hcont hc fun s z hz ↦ by
      simp [hΦ, image_eq_zero_of_notMem_tsupport hz]
  simp only [hpt]
  rw [← intervalIntegral_integral_swap hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have := integral_mul_trace_adjugate (hwsc s) hdc hf hc
  change _ = ∫ z, ((d z : ℝ) : ℂ) *
    ((complexHessian (ws s) z).adjugate * complexHessian f z).trace
  simp only [hΦ, ← hHws]
  exact this.symm

/-- If `u - v` has compact support, the integral of `det H(u) - det H(v)` is `0`, where `H` is the
complex Hessian. -/
theorem integral_det_sub_eq_zero {u v : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport fun z ↦ u z - v z) :
    ∫ z, ((complexHessian u z).det - (complexHessian v z).det) = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Cn n)
  let b : ContDiffBump (0 : Cn n) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hb1 {z : Cn n} (hz : z ∈ tsupport fun z ↦ u z - v z) : z ∈ ball (0 : Cn n) b.rIn := by
    have h1 := mem_closedBall.1 (hR hz)
    have h2 := le_max_left R 0
    exact mem_ball.2 (show dist z 0 < max R 0 + 1 by linarith)
  have key := integral_mul_det_sub (f := b) hu hv b.contDiff b.hasCompactSupport
  have hl : (fun z ↦ (b z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det)) =
      fun z ↦ (complexHessian u z).det - (complexHessian v z).det := by
    funext z
    by_cases hz : z ∈ tsupport fun z ↦ u z - v z
    · rw [b.one_of_mem_closedBall (ball_subset_closedBall (hb1 hz))]
      simp
    · have : u =ᶠ[𝓝 z] v := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        exact sub_eq_zero.1 hw
      rw [complexHessian_congr this, sub_self, mul_zero]
  rw [hl] at key
  rw [key]
  refine intervalIntegral.integral_zero_ae (.of_forall fun s _ ↦ ?_)
  refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
  by_cases hz : u z - v z = 0
  · simp [hz]
  · have hz' := hb1 (subset_tsupport _ hz)
    have h0 : complexHessian b z = 0 := by
      have : (b : Cn n → ℝ) =ᶠ[𝓝 z] fun _ ↦ 0 + 1 := by
        filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
        rw [b.one_of_mem_closedBall (ball_subset_closedBall hw), zero_add]
      rw [complexHessian_congr this, complexHessian_add_const]
      exact complexHessian_eq_zero_of_notMem_tsupport (by simp [tsupport])
    simp [h0]

end AnalysisToolkit.Pluripotential
