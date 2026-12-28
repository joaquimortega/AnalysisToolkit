/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Lagrange functions of a family of functions

For a family `f : ι → X → K` of functions on an arbitrary set `X` with values in a field, and points
`x : ι → X`, we consider the determinant of the matrix `(f i (x k))` and the Lagrange function
`ℓⱼ(y)`, the quotient of the determinant with `y` in the place of `x j` by the determinant at `x`.

## Main definitions

* `AnalysisToolkit.lagrangeFunction f x j`: the Lagrange function `ℓⱼ` of `f` at the points `x`.

## Main results

* `AnalysisToolkit.linearIndependent_iff_exists_det_ne_zero`: a finite family of functions with
  values in an integral domain is linearly independent if and only if its determinant is not zero
  at some points.
* `AnalysisToolkit.lagrangeFunction_apply`, `AnalysisToolkit.sum_mul_lagrangeFunction`: if the
  determinant at `x` is not zero, the Lagrange functions are dual to the points and interpolate.
* `AnalysisToolkit.lagrangeFunction_basis_eq`: two bases of the same space of functions have the
  same Lagrange functions.
* `AnalysisToolkit.lagrangeFunction_pow_eq_eval_lagrangeBasis`: for the monomials, these are the
  polynomials `Lagrange.basis` of Mathlib.

**Provenance.** `FeketeManifolds/Abstract/Fekete.lean` of MR3459956, `BetaEnsembles/Lagrange.lean`
of MR3831027 and `FeketeSphere/Fekete.lean` of MR2726443 (same author, Apache-2.0); stated here over
any field and any set, for a family of functions; the bridge to `Lagrange.basis` is new.
-/

@[expose] public noncomputable section

open Module Set
open scoped Matrix

namespace AnalysisToolkit

variable {K X ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The Lagrange function `ℓⱼ` of the family `f` at the points `x`: the determinant of
`(f i (x k))` with `y` in the place of `x j`, divided by the determinant of `(f i (x k))`. It is
identically zero if the latter vanishes. -/
def lagrangeFunction (f : ι → X → K) (x : ι → X) (j : ι) (y : X) : K :=
  (Matrix.of fun i k ↦ f i (Function.update x j y k)).det / (Matrix.of fun i k ↦ f i (x k)).det

omit [Field K] [Fintype ι] in
/-- Replacing the point `x j` by `y` replaces the column `j`. -/
private theorem of_update_eq_updateCol (f : ι → X → K) (x : ι → X) (j : ι) (y : X) :
    (Matrix.of fun i k ↦ f i (Function.update x j y k)) =
      (Matrix.of fun i k ↦ f i (x k)).updateCol j fun i ↦ f i y := by
  ext i k
  simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
  split_ifs <;> rfl

private theorem linearIndependent_iff_exists_det_ne_zero_field {f : ι → X → K} :
    LinearIndependent K f ↔ ∃ x : ι → X, (Matrix.of fun i k ↦ f i (x k)).det ≠ 0 := by
  constructor
  · intro hf
    set v : X → ι → K := fun p i ↦ f i p with hv
    have htop : Submodule.span K (range v) = ⊤ := by
      by_contra h
      obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
      set c : ι → K := fun i ↦ φ (Pi.single i 1) with hc
      have hφc : ∀ w : ι → K, φ w = ∑ i, w i * c i := fun w ↦ by
        conv_lhs => rw [pi_eq_sum_univ' w]
        simp [hc]
      have h0 : ∑ i, c i • f i = 0 := by
        funext p
        have hp : φ (v p) = 0 := hker (Submodule.subset_span (mem_range_self p))
        rw [hφc] at hp
        simpa [hv, mul_comm] using hp
      have hc0 := Fintype.linearIndependent_iff.1 hf c h0
      exact hφ (LinearMap.ext fun w ↦ by simp [hφc, hc0])
    obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range v)
    have hn : finrank K (Submodule.span K (range v)) = Fintype.card ι := by
      rw [htop, finrank_top, finrank_fintype_fun_eq_card]
    let e : ι ≃ Fin (finrank K (Submodule.span K (range v))) :=
      (Fintype.equivFinOfCardEq hn.symm)
    choose p hp using hg
    refine ⟨fun k ↦ p (e k), ?_⟩
    have hcol : LinearIndependent K (Matrix.of fun i k ↦ f i (p (e k))).col := by
      have : (Matrix.of fun i k ↦ f i (p (e k))).col = g ∘ e := funext fun k ↦ hp (e k)
      rw [this]
      exact hli.comp _ e.injective
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcol
    exact hcol.ne_zero
  · rintro ⟨x, hx⟩
    have hrow : LinearIndependent K (Matrix.of fun i k ↦ f i (x k)).row :=
      Matrix.linearIndependent_row_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx))
    exact LinearIndependent.of_comp (LinearMap.funLeft K K x) hrow

/-- A finite family of functions with values in an integral domain is linearly independent if and
only if the determinant `det (f i (x k))` is not zero for some points `x`.

For square matrices with columns in a set of vectors, compare with
`Matrix.exists_det_ne_zero_cols_of_forall_dotProduct_eq_zero` of Tau Ceti;
`Matrix.exists_det_ne_zero_iff`, in the same module, is an equivalence, for the rows. -/
theorem linearIndependent_iff_exists_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : ι → X → R} :
    LinearIndependent R f ↔ ∃ x : ι → X, (Matrix.of fun i k ↦ f i (x k)).det ≠ 0 := by
  let L : (X → R) →ₗ[R] (X → FractionRing R) := (Algebra.linearMap R (FractionRing R)).compLeft X
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hL : LinearMap.ker L = ⊥ :=
    LinearMap.ker_eq_bot.2 fun g h e ↦ funext fun p ↦ hinj (congrFun e p)
  have hdet (x : ι → X) : (Matrix.of fun i k ↦ L (f i) (x k)).det =
      algebraMap R (FractionRing R) (Matrix.of fun i k ↦ f i (x k)).det := by
    rw [RingHom.map_det]
    rfl
  rw [← L.linearIndependent_iff hL, LinearIndependent.iff_fractionRing R (FractionRing R),
    linearIndependent_iff_exists_det_ne_zero_field]
  simp only [Function.comp_apply, hdet, ne_eq, map_eq_zero_iff _ hinj]

/-- The determinant of a basis of a space of functions is not zero at some points. -/
theorem exists_det_ne_zero_of_basis {V : Submodule K (X → K)} (b : Basis ι K V) :
    ∃ x : ι → X, (Matrix.of fun i k ↦ (b i : X → K) (x k)).det ≠ 0 :=
  linearIndependent_iff_exists_det_ne_zero.1 (b.linearIndependent.map' V.subtype V.ker_subtype)

/-- The Lagrange function `ℓⱼ` expanded with the cofactors of the matrix `(f i (x k))`. -/
theorem lagrangeFunction_eq_sum (f : ι → X → K) (x : ι → X) (j : ι) (y : X) :
    lagrangeFunction f x j y = (Matrix.of fun i k ↦ f i (x k)).det⁻¹ *
      ∑ i, (Matrix.of fun i k ↦ f i (x k)).adjugate j i * f i y := by
  rw [lagrangeFunction, of_update_eq_updateCol, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, div_eq_inv_mul]
  rfl

/-- The Lagrange functions of a family in a space of functions belong to the space. -/
theorem lagrangeFunction_mem {V : Submodule K (X → K)} {f : ι → X → K} (hf : ∀ i, f i ∈ V)
    (x : ι → X) (j : ι) : lagrangeFunction f x j ∈ V := by
  have : lagrangeFunction f x j = (Matrix.of fun i k ↦ f i (x k)).det⁻¹ •
      ∑ i, (Matrix.of fun i k ↦ f i (x k)).adjugate j i • f i := by
    funext y
    simp [lagrangeFunction_eq_sum]
  rw [this]
  exact V.smul_mem _ (V.sum_mem fun i _ ↦ V.smul_mem _ (hf i))

/-- `ℓⱼ (x k) = δⱼₖ` if the determinant at `x` is not zero. -/
theorem lagrangeFunction_apply {f : ι → X → K} {x : ι → X}
    (hx : (Matrix.of fun i k ↦ f i (x k)).det ≠ 0) (j k : ι) :
    lagrangeFunction f x j (x k) = if j = k then 1 else 0 := by
  unfold lagrangeFunction
  split_ifs with h
  · subst h
    rw [Function.update_eq_self, div_self hx]
  · rw [Matrix.det_zero_of_column_eq h, zero_div]
    intro i
    simp [Ne.symm h]

/-- The Lagrange interpolation formula: if the determinant at `x` is not zero, then
`∑ j, s (x j) * ℓⱼ y = s y` for every `s` in the linear span of the family. -/
theorem sum_mul_lagrangeFunction {f : ι → X → K} {x : ι → X}
    (hx : (Matrix.of fun i k ↦ f i (x k)).det ≠ 0) {s : X → K}
    (hs : s ∈ Submodule.span K (range f)) (y : X) :
    ∑ j, s (x j) * lagrangeFunction f x j y = s y := by
  set M := Matrix.of fun i k ↦ f i (x k) with hM
  have hf : ∀ i, ∑ j, f i (x j) * lagrangeFunction f x j y = f i y := fun i ↦ by
    have hl : (fun j ↦ lagrangeFunction f x j y) = M⁻¹ *ᵥ fun l ↦ f l y := by
      funext j
      rw [lagrangeFunction_eq_sum, ← hM, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_mulVec]
      rfl
    have h : M *ᵥ (fun j ↦ lagrangeFunction f x j y) = fun l ↦ f l y := by
      rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hx),
        Matrix.one_mulVec]
    exact congrFun h i
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    exact hf i
  | zero => simp
  | add s t _ _ hs ht => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hs, ht]
  | smul a s _ hs => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hs]

/-- Change of basis: the determinant of a second basis of a space of functions is the determinant of
the first one times the determinant of the change of basis, at all points. -/
theorem det_eval_basis_eq_mul {V : Submodule K (X → K)} (b b' : Basis ι K V) (y : ι → X) :
    (Matrix.of fun i k ↦ (b' i : X → K) (y k)).det =
      (b.toMatrix b').det * (Matrix.of fun i k ↦ (b i : X → K) (y k)).det := by
  have h : (Matrix.of fun i k ↦ (b' i : X → K) (y k)) =
      (b.toMatrix b')ᵀ * Matrix.of fun i k ↦ (b i : X → K) (y k) := by
    ext i k
    have := congrArg (fun s : V ↦ (s : X → K) (y k)) (b.sum_repr (b' i))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    simpa only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Basis.toMatrix_apply] using this.symm
  rw [h, Matrix.det_mul, Matrix.det_transpose]

/-- The Lagrange functions of a space of functions do not depend on the basis. -/
theorem lagrangeFunction_basis_eq {V : Submodule K (X → K)} (b b' : Basis ι K V) (x : ι → X) :
    lagrangeFunction (fun i ↦ (b' i : X → K)) x = lagrangeFunction (fun i ↦ (b i : X → K)) x := by
  have := b.invertibleToMatrix b'
  have hc : (b.toMatrix b').det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_invertible (b.toMatrix b'))).ne_zero
  funext j y
  unfold lagrangeFunction
  rw [det_eval_basis_eq_mul b b', det_eval_basis_eq_mul b b', mul_div_mul_left _ _ hc]

/-- For the monomials `1, t, …, tⁿ⁻¹` and distinct points, the Lagrange functions are the Lagrange
polynomials `Lagrange.basis` of Mathlib. -/
theorem lagrangeFunction_pow_eq_eval_lagrangeBasis {n : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (j : Fin n) (y : K) :
    lagrangeFunction (fun (i : Fin n) (t : K) ↦ t ^ (i : ℕ)) x j y =
      (Lagrange.basis Finset.univ x j).eval y := by
  set f : Fin n → K → K := fun i t ↦ t ^ (i : ℕ)
  have hdet : (Matrix.of fun i k ↦ f i (x k)).det ≠ 0 := by
    have : (Matrix.of fun i k ↦ f i (x k)) = (Matrix.vandermonde x)ᵀ := rfl
    rw [this, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hx
  have hmem : (fun t ↦ (Lagrange.basis Finset.univ x j).eval t) ∈
      Submodule.span K (range f) := by
    have hdeg : (Lagrange.basis Finset.univ x j).natDegree < n := by
      rw [Lagrange.natDegree_basis hx.injOn (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
      exact Nat.sub_lt j.pos one_pos
    have : (fun t ↦ (Lagrange.basis Finset.univ x j).eval t) =
        ∑ i : Fin n, (Lagrange.basis Finset.univ x j).coeff i • f i := by
      funext t
      rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
      simp [f]
    rw [this]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  rw [← sum_mul_lagrangeFunction hdet hmem y, Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j), one_mul]
  · intro k _ hk
    rw [Lagrange.eval_basis_of_ne (Ne.symm hk) (Finset.mem_univ k), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

end AnalysisToolkit
