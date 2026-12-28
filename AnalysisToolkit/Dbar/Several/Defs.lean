/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# `(0,1)`-forms in several complex variables: definitions

The operator `∂̄` is `TauCeti.conjWirtingerDeriv`. A `(0,1)`-form on a complex normed space `V`
has two models in this library: a map `g : V → (V →L⋆[ℂ] ℂ)` to the antilinear maps and, on
`ℂⁿ`, the family `j ↦ αⱼ` of the coefficients of `∑ αⱼ dz̄ⱼ`. They are related by
`αⱼ z = g z (EuclideanSpace.single j 1)`.

## Main definitions and results

* `AnalysisToolkit.IsDbarClosed`: a `∂̄`-closed `(0,1)`-form, as a map to the antilinear maps.
* `AnalysisToolkit.isDbarClosed_conjWirtingerDeriv`: `∂̄u` of a `C²` function is `∂̄`-closed.
* `AnalysisToolkit.isDbarClosed_iff_single`: closedness in terms of the coefficients.
* `AnalysisToolkit.norm_sq_eq_sum_norm_sq_apply_single`: the norm of a `(0,1)`-covector is the
  Euclidean norm of its coefficients.
* `AnalysisToolkit.dbarAdj`: the formal adjoint of `∂̄` in `L²(e^{-φ})`, on forms given by their
  coefficients.

The file has private lemmas on forms that other modules of this folder read with `import all`.

**Provenance.** MR2217685, `WeaklyHolomorphic.lean` and `BasicEstimate.lean` (same author,
Apache-2.0); the smoothness of the form is no longer part of `IsDbarClosed`.
-/

@[expose] public noncomputable section

open Complex TauCeti
open scoped ContDiff ComplexConjugate

namespace AnalysisToolkit

section General

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The `(0,1)`-form `g`, given as a map to the antilinear maps, is `∂̄`-closed:
`∂̄ᵥ(g w) = ∂̄_w(g v)` at every point, for all vectors `v`, `w`. It is meant for differentiable
`g`: in Lean the derivatives of a function that is not differentiable are `0`. -/
def IsDbarClosed (g : V → (V →L⋆[ℂ] F)) : Prop :=
  ∀ z v w, conjWirtingerDeriv (fun y ↦ g y w) z v = conjWirtingerDeriv (fun y ↦ g y v) z w

/-- The values of a `Cⁿ` form on a fixed vector are `Cⁿ`. -/
private theorem contDiff_form_apply {n : WithTop ℕ∞} {g : V → (V →L⋆[ℂ] F)}
    (hg : ContDiff ℝ n g) (w : V) : ContDiff ℝ n fun z ↦ g z w :=
  ((ContinuousLinearMap.apply' F (starRingEnd ℂ) w).restrictScalars ℝ).contDiff.comp hg

/-- `∂̄u`, as a map to the antilinear maps, is `Cⁿ` if `u` is `Cⁿ⁺¹`. -/
theorem contDiff_conjWirtingerDeriv {n : WithTop ℕ∞} {u : V → F} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (conjWirtingerDeriv u) := by
  let Φ : (V →L[ℝ] F) →L[ℝ] (V →L⋆[ℂ] F) := LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.complexAntilinearPart
      map_add' := ContinuousLinearMap.complexAntilinearPart_add
      map_smul' := ContinuousLinearMap.complexAntilinearPart_smul } 1 fun Ψ ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h₁ := Ψ.le_opNorm v
      have h₂ := Ψ.le_opNorm (I • v)
      rw [norm_smul, norm_I, one_mul] at h₂
      have h₃ := norm_add_le (Ψ v) (I • Ψ (I • v))
      rw [norm_smul I, norm_I, one_mul] at h₃
      rw [ContinuousLinearMap.complexAntilinearPart_apply, norm_smul, norm_inv, Real.norm_two]
      linarith
  have h : conjWirtingerDeriv u = fun z ↦ Φ (fderiv ℝ u z) :=
    funext (conjWirtingerDeriv_eq_complexAntilinearPart u)
  rw [h]
  exact Φ.contDiff.comp (hu.fderiv_right le_rfl)

/-- `∂̄u` of a `C²` function `u` is `∂̄`-closed. For its smoothness see
`contDiff_conjWirtingerDeriv`. -/
theorem isDbarClosed_conjWirtingerDeriv {u : V → F} (hu : ContDiff ℝ 2 u) :
    IsDbarClosed (conjWirtingerDeriv u) := fun _ v w ↦
  conjWirtingerDeriv_conjWirtingerDeriv_comm hu.contDiffAt w v

end General

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- A `(0,1)`-covector on `ℂⁿ` is determined by its values on the coordinate vectors. -/
private theorem form_apply_eq_sum (g : EuclideanSpace ℂ ι →L⋆[ℂ] F) (w : EuclideanSpace ℂ ι) :
    g w = ∑ j, conj (w j) • g (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← show ∑ j, w j • EuclideanSpace.single j (1 : ℂ) = w by
    simpa using (EuclideanSpace.basisFun ι ℂ).sum_repr w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ContinuousLinearMap.map_smulₛₗ]

/-- **Closedness in coordinates**: a differentiable `(0,1)`-form on `ℂⁿ` is `∂̄`-closed if and only
if `∂̄ᵢgⱼ = ∂̄ⱼgᵢ` everywhere, where `gⱼ z = g z (EuclideanSpace.single j 1)` are its
coefficients. -/
theorem isDbarClosed_iff_single {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] F)}
    (hg : Differentiable ℝ g) :
    IsDbarClosed g ↔ ∀ z i j,
      conjWirtingerDeriv (fun y ↦ g y (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) =
        conjWirtingerDeriv (fun y ↦ g y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1) := by
  refine ⟨fun h z i j ↦ h z _ _, fun h z v w ↦ ?_⟩
  have hd (j : ι) : DifferentiableAt ℝ (fun y ↦ g y (EuclideanSpace.single j 1)) z :=
    ((ContinuousLinearMap.apply' F (starRingEnd ℂ)
      (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ).differentiableAt.comp z (hg z)
  have key (v w : EuclideanSpace ℂ ι) : conjWirtingerDeriv (fun y ↦ g y w) z v =
      ∑ j, ∑ i, (conj (w j) * conj (v i)) • conjWirtingerDeriv
        (fun y ↦ g y (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) := by
    have h1 : HasFDerivAt (fun y ↦ g y w)
        (∑ j, conj (w j) • fderiv ℝ (fun y ↦ g y (EuclideanSpace.single j 1)) z) z := by
      rw [show (fun y ↦ g y w) = fun y ↦ ∑ j, conj (w j) • g y (EuclideanSpace.single j 1) from
        funext fun y ↦ form_apply_eq_sum (g y) w]
      exact HasFDerivAt.fun_sum fun j _ ↦ (hd j).hasFDerivAt.const_smul _
    have h2 : conjWirtingerDeriv (fun y ↦ g y w) z v =
        ∑ j, conj (w j) • conjWirtingerDeriv (fun y ↦ g y (EuclideanSpace.single j 1)) z v := by
      simp only [conjWirtingerDeriv_apply, h1.fderiv, _root_.sum_apply, _root_.smul_apply,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_comm I, ← smul_add, smul_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [form_apply_eq_sum (conjWirtingerDeriv _ z) v, Finset.smul_sum]
    simp only [mul_smul]
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h z i j, mul_comm]

/-- The antilinear functional with given coefficients. -/
private def ofCoeff : (ι → ℂ) →ₗ[ℝ] (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ) where
  toFun a := ∑ j, a j • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp (EuclideanSpace.proj j)
  map_add' a b := by ext v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by ext v; simp [Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
private theorem ofCoeff_apply (a : ι → ℂ) (v : EuclideanSpace ℂ ι) :
    ofCoeff a v = ∑ j, a j * conj (v j) := by
  simp [ofCoeff]

private theorem ofCoeff_single (a : ι → ℂ) (j : ι) :
    ofCoeff a (EuclideanSpace.single j 1) = a j := by
  rw [ofCoeff_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

omit [DecidableEq ι] in
/-- A form with `Cⁿ` coefficients is `Cⁿ`. -/
private theorem contDiff_ofCoeff {n : WithTop ℕ∞} {f : ι → EuclideanSpace ℂ ι → ℂ}
    (hf : ∀ j, ContDiff ℝ n (f j)) : ContDiff ℝ n fun z ↦ ofCoeff fun j ↦ f j z :=
  (LinearMap.toContinuousLinearMap (ofCoeff (ι := ι))).contDiff.comp (contDiff_pi.2 hf)

/-- A `(0,1)`-form on `ℂⁿ` is `Cⁿ` if and only if its coefficients are. -/
theorem contDiff_iff_forall_apply_single {n : WithTop ℕ∞}
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} :
    ContDiff ℝ n g ↔ ∀ j, ContDiff ℝ n fun z ↦ g z (EuclideanSpace.single j 1) := by
  refine ⟨fun h j ↦ contDiff_form_apply h _, fun h ↦ ?_⟩
  have hg : g = fun z ↦ ofCoeff fun j ↦ g z (EuclideanSpace.single j 1) := by
    funext z; ext v
    rw [ofCoeff_apply, form_apply_eq_sum (g z) v]
    simp only [smul_eq_mul, mul_comm]
  rw [hg]
  exact contDiff_ofCoeff h

/-- The norm of a `(0,1)`-covector on `ℂⁿ` is the Euclidean norm of its coefficients. -/
theorem norm_sq_eq_sum_norm_sq_apply_single (g : EuclideanSpace ℂ ι →L⋆[ℂ] ℂ) :
    ‖g‖ ^ 2 = ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2 := by
  set a : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j ↦ g (EuclideanSpace.single j 1)
  have ha : ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hv (v : EuclideanSpace ℂ ι) : g v = inner ℂ v a := by
    rw [form_apply_eq_sum g v]
    simp [PiLp.inner_apply, a, mul_comm]
  rw [ha]
  congr 1
  apply le_antisymm
  · refine g.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    rw [hv, mul_comm]
    exact norm_inner_le_norm v a
  · by_cases h : a = 0
    · simp [h]
    · have h1 := g.le_opNorm a
      rw [hv, inner_self_eq_norm_sq_to_K] at h1
      have h2 : 0 < ‖a‖ := norm_pos_iff.2 h
      simp at h1
      nlinarith

/-- The **formal adjoint** of `∂̄` on `(0,1)`-forms `α = ∑ αⱼ dz̄ⱼ` in `L²(e^{-φ})`:
`dbarAdj φ α = -∑ⱼ (∂ⱼαⱼ - (∂ⱼφ) αⱼ)`, where `∂ⱼ` is `TauCeti.wirtingerDeriv` in the `j`-th
coordinate direction. See `AnalysisToolkit.integral_mul_conj_dbarAdj`. -/
def dbarAdj (φ : EuclideanSpace ℂ ι → ℝ) (α : ι → EuclideanSpace ℂ ι → ℂ)
    (z : EuclideanSpace ℂ ι) : ℂ :=
  -∑ j, (wirtingerDeriv (α j) z (EuclideanSpace.single j 1) -
    wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * α j z)

end Coordinates

end AnalysisToolkit
