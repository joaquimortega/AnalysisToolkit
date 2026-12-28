/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Polynomials
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Orthonormal bases, Bergman functions and Gram determinants

Linear algebra of the polynomials of degree at most `k` with a weighted scalar product.

A polynomial of degree at most `k` is identified with its vector of coefficients `x`; its squared
norm is `star x ⬝ᵥ (gram ν φ k *ᵥ x)`. A matrix `C` of coefficients gives an orthonormal basis if
and only if `Cᴴ * gram ν φ k * C = 1`. For an admissible pair `(ν, φ)` the Gram matrix is positive
definite (`IsAdmissible.posDef_gram`), hence orthonormal bases exist
(`IsAdmissible.exists_isPolyONB`). Conversely, if there is an orthonormal basis the pair is
admissible (`IsPolyONB.isAdmissible`), so the theorems on an orthonormal basis have no hypothesis of
integrability. The Bergman function does not depend on the basis and is the supremum of
`‖p z‖² e^{-kφ z}` over the polynomials of norm at most one.

Two inequalities for the logarithm of the Gram determinant: `logGram_le_add`, from a comparison of
the two norms and the monotonicity of the determinant; and `logGram_sub_le`, for a change of the
weight, from Jensen's inequality in a basis that is orthonormal for one weight and orthogonal for
the other.

**Provenance.** `Pluripotential/Gram.lean` of MR4348905 (same author, Apache-2.0).
`IsPolyONB.isAdmissible` replaces `IsAdmissible.of_isPolyONB`, and with it the theorems on
orthonormal bases do not assume admissibility, except `logGram_sub_le` for the second weight;
`logGram_le_add` does not assume `1 ≤ k`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder MatrixOrder ComplexConjugate Matrix

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ} {ν : Measure (Cn n)} {φ : Cn n → ℝ} {k : ℕ}

/-! ### Coefficient vectors -/

/-- The exponent of the monomial `monom s`. -/
private noncomputable def expo (s : Idx n k) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (s.val i : ℕ)

/-- Distinct indices give distinct exponents. -/
private lemma expo_injective : Function.Injective (expo (n := n) (k := k)) := fun _ _ h ↦
  Subtype.ext <| funext fun i ↦ Fin.ext <| DFunLike.congr_fun h i

/-- `monom s` is the monomial with exponent `expo s` and coefficient one. -/
private lemma monom_eq (s : Idx n k) : monom s = MvPolynomial.monomial (expo s) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

/-- The monomials `monom s` have degree at most `k`. -/
private lemma totalDegree_monom_le (s : Idx n k) : (monom s).totalDegree ≤ k := by
  rw [monom_eq, MvPolynomial.totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  exact s.property

/-- The polynomial with coefficient vector `x`. -/
private noncomputable def comb (x : Idx n k → ℂ) : MvPolynomial (Fin n) ℂ := ∑ s, x s • monom s

/-- The polynomial with coefficient vector `x` has degree at most `k`. -/
private lemma totalDegree_comb_le (x : Idx n k → ℂ) : (comb x).totalDegree ≤ k :=
  MvPolynomial.totalDegree_finsetSum_le fun s _ ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_monom_le s)

/-- The coefficients of `comb x` are the entries of `x`. -/
private lemma coeff_comb (x : Idx n k → ℂ) (s : Idx n k) : (comb x).coeff (expo s) = x s := by
  classical
  simp [comb, monom_eq, MvPolynomial.coeff_monomial,
    expo_injective.eq_iff]

/-- A polynomial of degree at most `k` is the combination of the monomials with its coefficients. -/
private lemma comb_coeff {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) :
    comb (fun s : Idx n k ↦ p.coeff (expo s)) = p := by
  classical
  ext d
  by_cases hd : ∃ s : Idx n k, expo s = d
  · obtain ⟨s, rfl⟩ := hd
    exact coeff_comb _ s
  have h1 : p.coeff d = 0 := by
    by_contra h
    have h2 : ∑ i, d i ≤ k := by
      rw [← Finsupp.sum_fintype d (fun _ a ↦ a) fun _ ↦ rfl]
      exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)).trans hp
    exact hd ⟨⟨fun i ↦ ⟨d i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h2)⟩, h2⟩,
      Finsupp.ext fun _ ↦ rfl⟩
  rw [h1, comb, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, monom_eq,
    MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hd ⟨s, h⟩, mul_zero]

/-- The value of `comb x` at a point is the combination of the values of the monomials. -/
private lemma polyEval_comb (x : Idx n k → ℂ) (z : Cn n) :
    polyEval (comb x) z = ∑ s, x s * polyEval (monom s) z := by
  simp [comb, polyEval, MvPolynomial.smul_eval]

/-! ### The scalar product -/

/-- The square integrability of the polynomials of degree at most `k`. -/
private abbrev SqIntegrable (ν : Measure (Cn n)) (φ : Cn n → ℝ) (k : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
    Integrable (fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) ν

/-- The integrand of the scalar product of two polynomials of degree at most `k` is integrable. -/
private lemma integrable_polyInner (hI : SqIntegrable ν φ k) {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    Integrable (fun z ↦ polyEval p z * conj (polyEval q z) * (Real.exp (-(k * φ z)) : ℂ)) ν := by
  have hw : AEStronglyMeasurable (fun z ↦ Real.exp (-(k * φ z))) ν := by
    simpa [polyEval] using (hI 1 (by simp)).aestronglyMeasurable
  refine Integrable.mono' (((hI p hp).add (hI q hq)).div_const 2) ?_ (Eventually.of_forall ?_)
  · exact ((continuous_polyEval p).mul
      (Complex.continuous_conj.comp (continuous_polyEval q))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw)
  intro z
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Pi.add_apply]
  have h := two_mul_le_add_sq ‖polyEval p z‖ ‖polyEval q z‖
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(k * φ z))).le
  linarith

/-- The Gram matrix is Hermitian. -/
private lemma isHermitian_gram : (gram ν φ k).IsHermitian := by
  ext s t
  rw [Matrix.conjTranspose_apply, gram, gram, polyInner, polyInner, ← starRingEnd_apply,
    ← integral_conj]
  congr 1 with z
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- The scalar product in terms of the coefficient vectors and the Gram matrix. -/
private lemma polyInner_comb (hI : SqIntegrable ν φ k) (x y : Idx n k → ℂ) :
    polyInner ν φ k (comb x) (comb y) = star y ⬝ᵥ (gram ν φ k *ᵥ x) := by
  have h (z : Cn n) : polyEval (comb x) z * conj (polyEval (comb y) z) *
      (Real.exp (-(k * φ z)) : ℂ) = ∑ t, ∑ s, conj (y t) * (x s *
        (polyEval (monom s) z * conj (polyEval (monom t) z) * (Real.exp (-(k * φ z)) : ℂ))) := by
    rw [polyEval_comb, polyEval_comb, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul]
    ring
  have hm (s t : Idx n k) := integrable_polyInner hI (totalDegree_monom_le s)
    (totalDegree_monom_le t)
  simp only [polyInner, h]
  rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _
    fun s _ ↦ ((hm s t).const_mul _).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, ← starRingEnd_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ ((hm s t).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, mul_comm (gram ν φ k t s)]
  rfl

/-- For an admissible pair the Gram matrix is positive definite. -/
theorem IsAdmissible.posDef_gram (h : IsAdmissible ν φ k) : (gram ν φ k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_gram fun x hx ↦ ?_
  have h0 : comb x ≠ 0 := fun h0 ↦ hx <| funext fun s ↦ by
    rw [← coeff_comb x s, h0]
    simp
  rw [← polyInner_comb h.integrable, polyInner_self, Complex.zero_lt_real]
  exact h.pos _ (totalDegree_comb_le x) h0

/-! ### Orthonormal bases -/

/-- An entry of `Cᴴ G C` is the form `G` evaluated on two columns of `C`. -/
private lemma conjTranspose_mul_mul_apply (C G : Matrix (Idx n k) (Idx n k) ℂ) (i j : Idx n k) :
    (Cᴴ * G * C) j i = star (C · j) ⬝ᵥ (G *ᵥ (C · i)) := by
  rw [Matrix.mul_assoc]
  rfl

/-- The matrix of coefficients of a family of polynomials. -/
private noncomputable def coeffMatrix (e : Idx n k → MvPolynomial (Fin n) ℂ) :
    Matrix (Idx n k) (Idx n k) ℂ :=
  Matrix.of fun s i ↦ (e i).coeff (expo s)

/-- The columns of `coeffMatrix e` are the coefficient vectors of the polynomials `e i`. -/
private lemma comb_coeffMatrix {e : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ i, (e i).totalDegree ≤ k) (i : Idx n k) : comb (coeffMatrix e · i) = e i :=
  comb_coeff (he i)

/-- The coefficient matrix `C` of an orthonormal basis satisfies `Cᴴ G C = 1`, where `G` is the
Gram matrix. -/
private lemma coeffMatrix_conj (hI : SqIntegrable ν φ k) {e : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : IsPolyONB ν φ k e) : (coeffMatrix e)ᴴ * gram ν φ k * coeffMatrix e = 1 := by
  ext j i
  rw [conjTranspose_mul_mul_apply, ← polyInner_comb hI, comb_coeffMatrix he.totalDegree_le,
    comb_coeffMatrix he.totalDegree_le, he.orthonormal, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- Conversely, if `Cᴴ G C = 1`, the columns of `C` give an orthonormal basis. -/
private lemma isPolyONB_comb (hI : SqIntegrable ν φ k) {C : Matrix (Idx n k) (Idx n k) ℂ}
    (hC : Cᴴ * gram ν φ k * C = 1) : IsPolyONB ν φ k fun i ↦ comb (C · i) := by
  refine ⟨fun i ↦ totalDegree_comb_le _, fun i j ↦ ?_⟩
  rw [polyInner_comb hI, ← conjTranspose_mul_mul_apply, hC, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- The expansion of a polynomial in an orthonormal basis, and Parseval's identity. -/
private lemma exists_expansion (hI : SqIntegrable ν φ k)
    {e : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB ν φ k e)
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) :
    ∃ a : Idx n k → ℂ, (∀ z, polyEval p z = ∑ i, a i * polyEval (e i) z) ∧
      ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν = ∑ i, ‖a i‖ ^ 2 := by
  set C := coeffMatrix e
  set G := gram ν φ k
  set x : Idx n k → ℂ := fun s ↦ p.coeff (expo s)
  set a : Idx n k → ℂ := (Cᴴ * G) *ᵥ x with ha
  have hC : Cᴴ * G * C = 1 := coeffMatrix_conj hI he
  have hx : C *ᵥ a = x := by
    rw [ha, Matrix.mulVec_mulVec, mul_eq_one_comm.1 hC, Matrix.one_mulVec]
  refine ⟨a, fun z ↦ ?_, ?_⟩
  · set m : Idx n k → ℂ := fun s ↦ polyEval (monom s) z
    have h1 (y : Idx n k → ℂ) : polyEval (comb y) z = m ⬝ᵥ y := by
      rw [polyEval_comb]
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    have h2 (i : Idx n k) : polyEval (e i) z = (m ᵥ* C) i := by
      rw [← comb_coeffMatrix he.totalDegree_le i, h1]
      rfl
    calc polyEval p z = m ⬝ᵥ x := by rw [← h1, comb_coeff hp]
      _ = (m ᵥ* C) ⬝ᵥ a := by rw [← hx, Matrix.dotProduct_mulVec]
      _ = ∑ i, a i * polyEval (e i) z :=
        Finset.sum_congr rfl fun i _ ↦ by rw [h2, mul_comm]
  · have h1 : polyInner ν φ k p p = star a ⬝ᵥ a := by
      conv_lhs => rw [← comb_coeff hp]
      rw [polyInner_comb hI]
      have h2 : star a = star x ᵥ* (G * C) := by
        rw [ha, Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          isHermitian_gram.eq]
      rw [h2, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hx]
    have h3 : star a ⬝ᵥ a = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' _
    rw [polyInner_self, h3] at h1
    exact_mod_cast h1

/-- For an admissible pair there is an orthonormal basis. -/
theorem IsAdmissible.exists_isPolyONB (h : IsAdmissible ν φ k) : ∃ e, IsPolyONB ν φ k e := by
  obtain ⟨B, hB, hG⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1
    h.posDef_gram.isStrictlyPositive
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  refine ⟨_, isPolyONB_comb h.integrable (C := B⁻¹) ?_⟩
  rw [hG, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Matrix.mul_nonsing_inv _ hd, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hd]

/-- The case of `IsPolyONB.isAdmissible` where the polynomials are square integrable. -/
private lemma isAdmissible_of_sqIntegrable (h : SqIntegrable ν φ k)
    {e : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB ν φ k e) : IsAdmissible ν φ k := by
  refine ⟨h, fun p hp h0 ↦ ?_⟩
  obtain ⟨a, ha, hn⟩ := exists_expansion h he hp
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h1
    refine h0 (MvPolynomial.funext fun w ↦ ?_)
    have := ha (WithLp.toLp 2 w)
    simpa [h1, polyEval] using this
  rw [hn]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- An orthonormal basis of the polynomials of degree at most `k` spans them. -/
private lemma exists_eq_sum_smul {e : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB ν φ k e)
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) :
    ∃ a : Idx n k → ℂ, p = ∑ i, a i • e i := by
  have hval (a : Idx n k → ℂ) (z : Cn n) :
      polyEval (∑ i, a i • e i) z = ∑ i, a i * polyEval (e i) z := by
    simp [polyEval, MvPolynomial.smul_eval]
  have hdeg (a : Idx n k → ℂ) : (∑ i, a i • e i).totalDegree ≤ k :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans (he.totalDegree_le i)
  have hli (a : Idx n k → ℂ) (ha : ∑ i, a i • e i = 0) : a = 0 := by
    funext j
    have h1 : polyInner ν φ k (∑ i, a i • e i) (e j) = a j := by
      simp only [polyInner, hval, Finset.sum_mul]
      have h2 (i : Idx n k) := (he.integrable_mul_conj i j).const_mul (a i)
      simp only [mul_assoc] at h2 ⊢
      rw [integral_finsetSum _ fun i _ ↦ h2 i]
      have h3 (i : Idx n k) : ∫ z, a i * (polyEval (e i) z * (conj (polyEval (e j) z) *
          (Real.exp (-(k * φ z)) : ℂ))) ∂ν = if i = j then a i else 0 := by
        have h4 := he.orthonormal i j
        simp only [polyInner, mul_assoc] at h4
        rw [integral_const_mul, h4, mul_ite, mul_one, mul_zero]
      simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← h1, ha]
    simp [polyInner, polyEval]
  let c : (Idx n k → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ := Fintype.linearCombination ℂ e
  let T : (Idx n k → ℂ) →ₗ[ℂ] (Idx n k → ℂ) :=
    LinearMap.pi fun s ↦ (MvPolynomial.lcoeff ℂ (expo s)).comp c
  have hc (a : Idx n k → ℂ) : comb (T a) = ∑ i, a i • e i := comb_coeff (hdeg a)
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    refine hli a ?_
    rw [← hc, ha]
    simp [comb]
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hT fun s ↦ p.coeff (expo s)
  exact ⟨a, by rw [← hc, ha, comb_coeff hp]⟩

/-- If the polynomials of degree at most `k` have an orthonormal basis in `L²(e^{-kφ} ν)`, the pair
`(ν, φ)` is admissible: they are square integrable, and the norm is not zero for `p ≠ 0`. -/
theorem IsPolyONB.isAdmissible {e : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB ν φ k e) :
    IsAdmissible ν φ k := by
  refine isAdmissible_of_sqIntegrable (fun p hp ↦ ?_) he
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul he hp
  have h1 : Integrable (fun z ↦ ∑ i, ∑ j, a i * conj (a j) * (polyEval (e i) z *
      conj (polyEval (e j) z) * (Real.exp (-(k * φ z)) : ℂ))) ν :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (he.integrable_mul_conj i j).const_mul _
  refine h1.norm.congr (Eventually.of_forall fun z ↦ ?_)
  have h2 : ∑ i, ∑ j, a i * conj (a j) * (polyEval (e i) z * conj (polyEval (e j) z) *
      (Real.exp (-(k * φ z)) : ℂ)) = polyEval (∑ i, a i • e i) z *
        conj (polyEval (∑ i, a i • e i) z) * (Real.exp (-(k * φ z)) : ℂ) := by
    have h3 : polyEval (∑ i, a i • e i) z = ∑ i, a i * polyEval (e i) z := by
      simp [polyEval, MvPolynomial.smul_eval]
    rw [h3, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    ring
  simp only [h2, norm_mul, RCLike.norm_conj, Complex.norm_real, sq]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]

variable {e : Idx n k → MvPolynomial (Fin n) ℂ}

/-- The Bergman function is nonnegative. -/
theorem bergmanFun_nonneg (φ : Cn n → ℝ) (k : ℕ) (e : Idx n k → MvPolynomial (Fin n) ℂ)
    (z : Cn n) : 0 ≤ bergmanFun φ k e z :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le

/-- The elements of an orthonormal basis have norm one: `∫ |eᵢ|² e^{-kφ} dν = 1`. -/
theorem IsPolyONB.integral_sq_norm (he : IsPolyONB ν φ k e) (i : Idx n k) :
    ∫ z, ‖polyEval (e i) z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν = 1 := by
  have h := he.orthonormal i i
  rw [polyInner_self, ite_eq_left rfl] at h
  exact_mod_cast h

/-- The Bergman function is integrable and its integral is the dimension `#(Idx n k)`. -/
theorem IsPolyONB.integral_bergmanFun (he : IsPolyONB ν φ k e) :
    Integrable (bergmanFun φ k e) ν ∧
      ∫ z, bergmanFun φ k e z ∂ν = Fintype.card (Idx n k) := by
  have h1 (i : Idx n k) := he.isAdmissible.integrable (e i) (he.totalDegree_le i)
  have h2 : bergmanFun φ k e =
      fun z ↦ ∑ i, ‖polyEval (e i) z‖ ^ 2 * Real.exp (-(k * φ z)) :=
    funext fun z ↦ Finset.sum_mul ..
  rw [h2]
  refine ⟨integrable_finsetSum _ fun i _ ↦ h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ h1 i]
  simp [he.integral_sq_norm]

/-- Extremal property of the Bergman function, first half: `|p|² e^{-kφ} ≤ B_k ‖p‖²` for every
polynomial `p` of degree at most `k`, where `‖p‖² = ∫ |p|² e^{-kφ} dν`. -/
theorem IsPolyONB.sq_norm_le (he : IsPolyONB ν φ k e)
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
      bergmanFun φ k e z * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂ν := by
  obtain ⟨a, ha, hn⟩ := exists_expansion he.isAdmissible.integrable he hp
  have h1 : ‖polyEval p z‖ ≤ ∑ i, ‖a i‖ * ‖polyEval (e i) z‖ := by
    rw [ha]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
  have h2 : ‖polyEval p z‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖polyEval (e i) z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq ..)
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [hn, bergmanFun]
  ring

/-- Extremal property of the Bergman function, second half: if `|p z|² e^{-kφ z} ≤ M ‖p‖²` for all
the polynomials `p` of degree at most `k`, then `B_k z ≤ M`. -/
theorem IsPolyONB.bergmanFun_le (he : IsPolyONB ν φ k e) {z : Cn n}
    {M : ℝ} (hb : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        M * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂ν) :
    bergmanFun φ k e z ≤ M := by
  have h := he.isAdmissible
  have hM : 0 ≤ M := by
    have h1 : 0 ≤ ‖polyEval (1 : MvPolynomial (Fin n) ℂ) z‖ ^ 2 * Real.exp (-(k * φ z)) := by
      positivity
    exact nonneg_of_mul_nonneg_left (h1.trans (hb 1 (by simp))) (h.pos 1 (by simp) one_ne_zero)
  set p : MvPolynomial (Fin n) ℂ := ∑ i, conj (polyEval (e i) z) • e i with hp
  set S := ∑ i, ‖polyEval (e i) z‖ ^ 2 with hS
  have hdeg : p.totalDegree ≤ k := MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans (he.totalDegree_le i)
  have hpz : polyEval p z = (S : ℂ) := by
    rw [hS]
    push_cast
    simp only [hp, polyEval, map_sum, MvPolynomial.smul_eval]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' _
  have hnorm : ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂ν = S := by
    have h1 : polyInner ν φ k p p = (S : ℂ) := by
      set C := coeffMatrix e
      set c : Idx n k → ℂ := fun i ↦ conj (polyEval (e i) z) with hc
      have h2 : p = comb (C *ᵥ c) := by
        have h3 (s : Idx n k) : p.coeff (expo s) = (C *ᵥ c) s := by
          rw [hp, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, mul_comm]
          rfl
        rw [← funext h3, comb_coeff hdeg]
      rw [h2, polyInner_comb h.integrable, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, coeffMatrix_conj h.integrable he,
        Matrix.one_mulVec, hS]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, hc]
      simp only [← starRingEnd_apply, Complex.conj_conj]
      exact Complex.mul_conj' _
    rw [polyInner_self] at h1
    exact_mod_cast h1
  have h4 := hb p hdeg
  rw [hpz, hnorm, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
  have h5 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- `bergmanFun φ k e z` is by definition `S` times the weight
  change S * Real.exp (-(k * φ z)) ≤ M
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h6, zero_mul]
    exact hM
  · refine le_of_mul_le_mul_left ?_ h6
    linarith

/-- The Bergman function does not depend on the orthonormal basis. -/
theorem IsPolyONB.bergmanFun_eq {e e' : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : IsPolyONB ν φ k e) (he' : IsPolyONB ν φ k e') : bergmanFun φ k e = bergmanFun φ k e' :=
  funext fun z ↦ le_antisymm (he.bergmanFun_le fun _ hp ↦ he'.sq_norm_le hp z)
    (he'.bergmanFun_le fun _ hp ↦ he.sq_norm_le hp z)

/-- For an admissible pair the Gram determinant is positive. -/
theorem IsAdmissible.det_gram_pos (h : IsAdmissible ν φ k) : 0 < (gram ν φ k).det.re :=
  (Complex.pos_iff.1 h.posDef_gram.det_pos).1

/-- The normalising factor `k · #(Idx n k)` of `logGram` is positive for `k ≥ 1`. -/
private lemma mul_card_idx_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) < k * Fintype.card (Idx n k) :=
  mul_pos (Nat.cast_pos.2 hk) (cast_card_idx_pos n k)

/-- Comparison of two norms: if `‖p‖²_{ν, φ} ≤ c ‖p‖²_{ν', φ'}` for the polynomials of degree at
most `k`, then `L_k(ν', φ') ≤ L_k(ν, φ) + k⁻¹ log c`, where `L_k` is `logGram`. -/
theorem logGram_le_add {ν' : Measure (Cn n)} {φ' : Cn n → ℝ}
    (h : IsAdmissible ν φ k) (h' : IsAdmissible ν' φ' k) {c : ℝ} (hc : 0 < c)
    (hle : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν ≤
        c * ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ' z)) ∂ν') :
    logGram ν' φ' k ≤ logGram ν φ k + (k : ℝ)⁻¹ * Real.log c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [logGram]
  have hGG : gram ν φ k ≤ (c : ℂ) • gram ν' φ' k := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((h'.posDef_gram.isHermitian.smul (Complex.conj_ofReal c)).sub isHermitian_gram)
      fun x ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      ← polyInner_comb h.integrable, ← polyInner_comb h'.integrable, polyInner_self,
      polyInner_self, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real, sub_nonneg]
    exact hle _ (totalDegree_comb_le x)
  have h1 := h.posDef_gram.posSemidef.det_le_det hGG
  rw [Matrix.det_smul, ← Complex.ofReal_pow] at h1
  have h2 := (Complex.le_def.1 h1).1
  rw [Complex.re_ofReal_mul] at h2
  have h3 := Real.log_le_log h.det_gram_pos h2
  rw [Real.log_mul (pow_ne_zero _ hc.ne') h'.det_gram_pos.ne', Real.log_pow] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (mul_card_idx_pos n hk).le)
  have h5 : ((k : ℝ) * Fintype.card (Idx n k))⁻¹ * (Fintype.card (Idx n k) * Real.log c) =
      (k : ℝ)⁻¹ * Real.log c := by
    have hN : (Fintype.card (Idx n k) : ℝ) ≠ 0 := (cast_card_idx_pos n k).ne'
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk)
    field_simp
  rw [mul_add, h5] at h4
  simp only [logGram, neg_mul]
  linarith

/-- Jensen's inequality for `exp` with a density. -/
private lemma exp_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w g : α → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hw : Integrable w μ) (hw1 : ∫ x, w x ∂μ = 1)
    (hg : Integrable (fun x ↦ g x * w x) μ) (he : Integrable (fun x ↦ Real.exp (g x) * w x) μ) :
    Real.exp (∫ x, g x * w x ∂μ) ≤ ∫ x, Real.exp (g x) * w x ∂μ := by
  set m := ∫ x, g x * w x ∂μ with hm
  have h1 : ∫ x, Real.exp m * (g x * w x + (1 - m) * w x) ∂μ = Real.exp m := by
    rw [integral_const_mul, integral_add hg (hw.const_mul _), integral_const_mul, hw1, ← hm]
    ring
  rw [← h1]
  refine integral_mono ((hg.add (hw.const_mul _)).const_mul _) he fun x ↦ ?_
  have h2 : Real.exp m * (g x - m + 1) ≤ Real.exp (g x) := by
    calc _ ≤ Real.exp m * Real.exp (g x - m) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc _ = Real.exp m * (g x - m + 1) * w x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (hw0 x)

/-- The step of `logGram_sub_le` for one polynomial of norm one. -/
private lemma exp_neg_le_integral {φ' : Cn n → ℝ} (h : IsAdmissible ν φ k)
    (h' : IsAdmissible ν φ' k) {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k)
    (h1 : ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν = 1)
    (hi : Integrable (fun z ↦ (φ' z - φ z) * (‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)))) ν) :
    Real.exp (-(k * ∫ z, (φ' z - φ z) * (‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) ∂ν)) ≤
      ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ' z)) ∂ν := by
  have hE (z : Cn n) : Real.exp (-k * (φ' z - φ z)) *
      (‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) =
        ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ' z)) := by
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have h2 := exp_integral_mul_le (μ := ν) (g := fun z ↦ -k * (φ' z - φ z))
    (w := fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) (fun z ↦ by positivity)
    (h.integrable p hp) h1 (by simpa only [mul_assoc] using hi.const_mul (-(k : ℝ)))
    (by simpa only [hE] using h'.integrable p hp)
  simp only [hE] at h2
  simpa only [mul_assoc, integral_const_mul, neg_mul, integral_neg] using h2

/-- A basis orthonormal for `φ` and orthogonal for `φ'`: its squared norms `ev i` for `φ'` are
positive, and the ratio of the Gram determinants is their product. -/
private lemma exists_isPolyONB_diagonal {φ' : Cn n → ℝ} (h : IsAdmissible ν φ k)
    (h' : IsAdmissible ν φ' k) (he : IsPolyONB ν φ k e) :
    ∃ (f : Idx n k → MvPolynomial (Fin n) ℂ) (ev : Idx n k → ℝ), IsPolyONB ν φ k f ∧
      (∀ i, 0 < ev i) ∧
      (∀ i, ∫ z, ‖polyEval (f i) z‖ ^ 2 * Real.exp (-(k * φ' z)) ∂ν = ev i) ∧
      Real.log (gram ν φ' k).det.re - Real.log (gram ν φ k).det.re = ∑ i, Real.log (ev i) := by
  set G := gram ν φ k
  set G' := gram ν φ' k with hG'
  set C := coeffMatrix e
  have hC : Cᴴ * G * C = 1 := coeffMatrix_conj h.integrable he
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).2
    (Matrix.isUnit_det_of_left_inverse hC)
  set M := Cᴴ * G' * C with hMdef
  have hM : M.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hCu).2 h'.posDef_gram
  set U : Matrix (Idx n k) (Idx n k) ℂ := ↑hM.isHermitian.eigenvectorUnitary
  set ev := hM.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hdiag : Uᴴ * M * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    have := hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  set D := C * U with hD
  have hD1 : Dᴴ * G * D = 1 := by
    have : Dᴴ * G * D = Uᴴ * (Cᴴ * G * C) * U := by
      simp only [hD, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hC, Matrix.mul_one, hU]
  have hD2 : Dᴴ * G' * D = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    rw [← hdiag]
    simp only [hD, hMdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  set f : Idx n k → MvPolynomial (Fin n) ℂ := fun i ↦ comb (D · i)
  have hf : IsPolyONB ν φ k f := isPolyONB_comb h.integrable hD1
  have hev' (i : Idx n k) :
      ∫ z, ‖polyEval (f i) z‖ ^ 2 * Real.exp (-(k * φ' z)) ∂ν = ev i := by
    have h1 : polyInner ν φ' k (f i) (f i) = (ev i : ℂ) := by
      rw [polyInner_comb h'.integrable, ← hG', ← conjTranspose_mul_mul_apply, hD2,
        Matrix.diagonal_apply_eq]
      rfl
    rw [polyInner_self] at h1
    exact_mod_cast h1
  refine ⟨f, ev, hf, hM.eigenvalues_pos, hev', ?_⟩
  have h1 : M.det = ((∏ i, ev i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast
    rfl
  have h2 : M.det * G.det = G'.det := by
    have h3 := congrArg Matrix.det hC
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h3
    rw [hMdef, Matrix.det_mul, Matrix.det_mul]
    linear_combination G'.det * h3
  have h4 : (∏ i, ev i) * G.det.re = G'.det.re := by
    rw [← h2, h1, Complex.re_ofReal_mul]
  rw [← h4, Real.log_mul (Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i).ne'
    h.det_gram_pos.ne', Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']
  ring

/-- Change of the weight: `L_k(ν, φ') - L_k(ν, φ) ≤ N_k⁻¹ ∫ (φ' - φ) B_k dν`, where `L_k` is
`logGram` and `B_k` the Bergman function of `φ`, if the functions `(φ' - φ) |p|² e^{-kφ}` are
integrable (otherwise the integral of the right-hand side can be `0` in Lean, and the inequality can
fail). It says that `logGram` is concave in the weight. -/
theorem logGram_sub_le {φ' : Cn n → ℝ} (hk : 1 ≤ k)
    (h' : IsAdmissible ν φ' k) (he : IsPolyONB ν φ k e)
    (hint : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → Integrable (fun z ↦
      (φ' z - φ z) * (‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)))) ν) :
    logGram ν φ' k - logGram ν φ k ≤
      (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, (φ' z - φ z) * bergmanFun φ k e z ∂ν := by
  have h := he.isAdmissible
  obtain ⟨f, ev, hf, hev, hev', hdet⟩ := exists_isPolyONB_diagonal h h' he
  have hB : bergmanFun φ k f = bergmanFun φ k e := hf.bergmanFun_eq he
  have hfint (i : Idx n k) := hint (f i) (hf.totalDegree_le i)
  have hlog (i : Idx n k) : -(k * ∫ z, (φ' z - φ z) *
      (‖polyEval (f i) z‖ ^ 2 * Real.exp (-(k * φ z))) ∂ν) ≤ Real.log (ev i) := by
    have h1 := exp_neg_le_integral h h' (hf.totalDegree_le i) (hf.integral_sq_norm i) (hfint i)
    rw [hev' i] at h1
    exact (Real.le_log_iff_exp_le (hev i)).2 h1
  have hsum : ∑ i, ∫ z, (φ' z - φ z) * (‖polyEval (f i) z‖ ^ 2 * Real.exp (-(k * φ z))) ∂ν =
      ∫ z, (φ' z - φ z) * bergmanFun φ k e z ∂ν := by
    rw [← integral_finsetSum _ fun i _ ↦ hfint i, ← hB]
    congr 1 with z
    rw [bergmanFun, Finset.sum_mul, Finset.mul_sum]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlog i
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, ← hdet] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (mul_card_idx_pos n hk).le)
  have h3 (I : ℝ) : ((k : ℝ) * Fintype.card (Idx n k))⁻¹ * -(k * I) =
      -((Fintype.card (Idx n k) : ℝ)⁻¹ * I) := by
    have hN : (Fintype.card (Idx n k) : ℝ) ≠ 0 := (cast_card_idx_pos n k).ne'
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk)
    field_simp
  rw [h3, mul_sub] at h2
  simp only [logGram, neg_mul]
  linarith

end AnalysisToolkit.Pluripotential
