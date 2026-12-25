/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Defs
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv

/-!
# Polynomials of bounded degree and weighted norms

Basic facts on the polynomials of degree at most `k` on `ℂⁿ` and their norms
`∫ |p|² e^{-kφ} dν`.

* The index set `Idx n k` of the monomials has `(n + k).choose n` elements (`card_idx`),
  asymptotically `kⁿ / n!` (`tendsto_pow_div_card_idx`).
* Continuity of the polynomials and of the densities `|p|² e^{-kφ}`, and integrability of the
  continuous functions for a finite measure carried by a compact set (`integrable_of_compl_null`).
* Criteria for `IsAdmissible`: `IsAdmissible.of_pos` and, for another weight,
  `IsAdmissible.of_isCompact`.
* The products of the elements of an orthonormal basis are integrable
  (`IsPolyONB.integrable_mul_conj`).

**Provenance.** `Pluripotential/Gram.lean` of MR4348905 (same author, Apache-2.0).
`integrable_of_compl_null` is stated on a topological space, and `IsAdmissible.of_pos` and
`IsPolyONB.integrable_mul_conj` are new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder ComplexConjugate

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- There are `(n + k).choose n` monomials of degree at most `k` in `n` variables. -/
theorem card_idx (n k : ℕ) : Fintype.card (Idx n k) = (n + k).choose n := by
  have h := TauCeti.ncard_setOf_sum_le (Fin n) k
  rw [Fintype.card_fin, add_comm] at h
  rw [← h, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun s ↦ ⟨fun i ↦ (s.val i : ℕ), s.property⟩
      invFun := fun c ↦ ⟨fun i ↦ ⟨c.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          c.property)⟩, c.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- There is at least one monomial of degree at most `k`. -/
private lemma card_idx_pos (n k : ℕ) : 0 < Fintype.card (Idx n k) := by
  rw [card_idx]
  exact Nat.choose_pos (Nat.le_add_right n k)

/-- The dimension `N_k` is positive, as a real number. -/
theorem cast_card_idx_pos (n k : ℕ) : (0 : ℝ) < Fintype.card (Idx n k) :=
  Nat.cast_pos.2 (card_idx_pos n k)

/-- `kⁿ / #(Idx n k)` tends to `n!` as `k → ∞`. -/
theorem tendsto_pow_div_card_idx (n : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n / Fintype.card (Idx n k)) atTop (𝓝 n.factorial) := by
  have h1 (i : ℕ) : Tendsto (fun k : ℕ ↦ (k : ℝ) / (k + (1 + i))) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop _
  have h2 : Tendsto (fun k : ℕ ↦ (n.factorial : ℝ) * ∏ i ∈ Finset.range n,
      (k : ℝ) / (k + (1 + i))) atTop (𝓝 n.factorial) := by
    simpa using (tendsto_finsetProd (Finset.range n) fun i _ ↦ h1 i).const_mul (n.factorial : ℝ)
  refine h2.congr fun k ↦ ?_
  have h3 : ∏ i ∈ Finset.range n, ((k : ℝ) + (1 + i)) =
      n.factorial * Fintype.card (Idx n k) := by
    have h4 := Nat.ascFactorial_eq_factorial_mul_choose k n
    rw [Nat.ascFactorial_eq_prod_range, add_comm k n, ← card_idx] at h4
    have h5 := congrArg (Nat.cast : ℕ → ℝ) h4
    push_cast at h5
    simpa only [add_assoc] using h5
  have h6 : (Fintype.card (Idx n k) : ℝ) ≠ 0 := (cast_card_idx_pos n k).ne'
  have h7 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, h3]
  field_simp

variable {ν : Measure (Cn n)} {φ : Cn n → ℝ} {k : ℕ}

/-- A polynomial is a continuous function on `ℂⁿ`. -/
theorem continuous_polyEval (p : MvPolynomial (Fin n) ℂ) : Continuous (polyEval p) :=
  (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 _)

/-- The scalar product of a polynomial with itself is the squared norm `∫ |p|² e^{-kφ} dν`. -/
theorem polyInner_self (p : MvPolynomial (Fin n) ℂ) :
    polyInner ν φ k p p = ((∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν : ℝ) : ℂ) := by
  rw [polyInner, ← integral_complex_ofReal]
  congr 1 with z
  rw [Complex.mul_conj']
  push_cast
  ring

/-- The density `|p|² e^{-kw}` is continuous if the weight `w` is. -/
theorem continuous_weighted (p : MvPolynomial (Fin n) ℂ) {w : Cn n → ℝ}
    (hw : Continuous w) (k : ℕ) :
    Continuous fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * w z)) :=
  ((continuous_polyEval p).norm.pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul hw).neg)

/-- A continuous function is integrable for a finite measure carried by a compact set. -/
theorem integrable_of_compl_null {X E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {g : X → E} (hg : Continuous g) : Integrable g μ := by
  have h := hg.continuousOn.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)] at h

/-- For the admissibility of `(ν, φ)` it is enough that `∫ |p|² e^{-kφ} dν > 0` for every `p ≠ 0`
of degree at most `k`: the integral of a function that is not integrable is `0`. -/
theorem IsAdmissible.of_pos (h : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → p ≠ 0 →
    0 < ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν) : IsAdmissible ν φ k := by
  refine ⟨fun p hp ↦ ?_, h⟩
  by_cases h0 : p = 0
  · simp [h0, polyEval]
  · by_contra hi
    exact (h p hp h0).ne' (integral_undef hi)

/-- For a finite measure carried by a compact set, admissibility for some weight implies
admissibility for every continuous weight. -/
theorem IsAdmissible.of_isCompact {μ : Measure (Cn n)} [IsFiniteMeasure μ] {K : Set (Cn n)}
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) {φ ψ : Cn n → ℝ} (hψ : Continuous ψ) {k : ℕ}
    (h : IsAdmissible μ φ k) : IsAdmissible μ ψ k := by
  have hi : ∀ p : MvPolynomial (Fin n) ℂ,
      Integrable (fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * ψ z))) μ := fun p ↦
    integrable_of_compl_null hK hμ (continuous_weighted p hψ k)
  refine ⟨fun p _ ↦ hi p, fun p hp h0 ↦ ?_⟩
  have h1 := h.pos p hp h0
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ by positivity) (h.integrable p hp)] at h1
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ by positivity) (hi p)]
  convert h1 using 2
  ext z
  simp [Real.exp_ne_zero]

/-- The products `eᵢ ēⱼ e^{-kφ}` of the elements of an orthonormal basis are integrable: this is a
consequence of `∫ |eᵢ|² e^{-kφ} dν = 1`. -/
theorem IsPolyONB.integrable_mul_conj {e : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : IsPolyONB ν φ k e) (i j : Idx n k) :
    Integrable (fun z ↦ polyEval (e i) z * conj (polyEval (e j) z) *
      (Real.exp (-(k * φ z)) : ℂ)) ν := by
  have hd (i : Idx n k) :
      Integrable (fun z ↦ ‖polyEval (e i) z‖ ^ 2 * Real.exp (-(k * φ z))) ν := by
    have h1 := he.orthonormal i i
    rw [polyInner_self, ite_eq_left rfl] at h1
    by_contra h
    rw [integral_undef h, Complex.ofReal_zero] at h1
    exact zero_ne_one h1
  have hc (i : Idx n k) : Measurable fun z ↦ conj (polyEval (e i) z) :=
    (Complex.continuous_conj.comp (continuous_polyEval (e i))).measurable
  have h1 : (fun z ↦ polyEval (e i) z * conj (polyEval (e j) z) *
      (Real.exp (-(k * φ z)) : ℂ)) = fun z ↦
        ((‖polyEval (e i) z‖ ^ 2 * Real.exp (-(k * φ z)) : ℝ) : ℂ) *
          (conj (polyEval (e j) z) / conj (polyEval (e i) z)) := by
    funext z
    by_cases h0 : polyEval (e i) z = 0
    · simp [h0]
    · have h0' : conj (polyEval (e i) z) ≠ 0 := by simpa using h0
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      field_simp
  have hm : AEStronglyMeasurable (fun z ↦ polyEval (e i) z * conj (polyEval (e j) z) *
      (Real.exp (-(k * φ z)) : ℂ)) ν := by
    rw [h1]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (hd i).aestronglyMeasurable).mul
      ((hc j).div (hc i)).aestronglyMeasurable
  refine ((hd i).add (hd j)).mono' hm (Eventually.of_forall fun z ↦ ?_)
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  nlinarith [sq_nonneg (‖polyEval (e i) z‖ - ‖polyEval (e j) z‖),
    sq_nonneg ‖polyEval (e i) z‖, sq_nonneg ‖polyEval (e j) z‖]

end AnalysisToolkit.Pluripotential
