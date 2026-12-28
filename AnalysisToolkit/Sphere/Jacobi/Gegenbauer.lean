/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Gegenbauer and Jacobi polynomials

## Main results

* `gegenbauer_eq_jacobi`: `C_k^λ = (2λ)_k / (λ + 1/2)_k · P_k^{(λ - 1/2, λ - 1/2)}` for
  `λ > -1/2`, for Tau Ceti's `Polynomial.gegenbauer` and `Polynomial.jacobi`.
* `exists_eq_C_mul_jacobi_of_orthogonal`: a polynomial of degree at most `n` orthogonal to the
  polynomials of degree less than `n` for the Jacobi measure is a multiple of `P_n^{(α,β)}`.

The first is proved by induction on `k`: both sides have the same derivative and the same value at
`1`.

**Provenance.** `HarmonicEnsemble/Kernel/Gegenbauer.lean` of MR3550366 (same author, Apache-2.0).
-/

public section

open MeasureTheory Set Polynomial

namespace AnalysisToolkit

/-- `P_k^{(α,β)}(1) = (α + 1)_k / k!`, as real numbers. -/
private theorem eval_one_jacobi_eq_div (α β : ℝ) (k : ℕ) :
    (Polynomial.jacobi α β k).eval 1 = (ascPochhammer ℝ k).eval (α + 1) / k.factorial := by
  rw [Polynomial.eval_one_jacobi, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

/-- The value at `1` of the Gegenbauer polynomial, with the rising factorial evaluated. -/
private theorem eval_one_gegenbauer_real (lam : ℝ) (k : ℕ) :
    (Polynomial.gegenbauer lam k).eval 1 = (ascPochhammer ℝ k).eval (2 * lam) / k.factorial := by
  rw [Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

private theorem gegenbauer_eq_jacobi_aux (k : ℕ) : ∀ lam : ℝ, -(1 / 2) < lam →
    Polynomial.gegenbauer lam k =
      Polynomial.C ((ascPochhammer ℝ k).eval (2 * lam) /
          (ascPochhammer ℝ k).eval (lam + 1 / 2)) *
        Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) k := by
  induction k with
  | zero =>
    intro lam _
    simp
  | succ k ih =>
    intro lam hlam
    have hpos : ∀ n, 0 < (ascPochhammer ℝ n).eval (lam + 1 / 2) := fun n ↦
      ascPochhammer_pos n _ (by linarith)
    set c := (ascPochhammer ℝ (k + 1)).eval (2 * lam) /
      (ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2) with hc
    have hsucc : ∀ x : ℝ, (ascPochhammer ℝ (k + 1)).eval x =
        x * (ascPochhammer ℝ k).eval (x + 1) := fun x ↦ by
      simp [ascPochhammer_succ_left, Polynomial.eval_comp]
    have hkey : (ascPochhammer ℝ (k + 1)).eval (2 * lam) * (2 * lam + k + 1) =
        2 * lam * (2 * lam + 1) * (ascPochhammer ℝ k).eval (2 * lam + 2) := by
      have h1 := ascPochhammer_succ_eval k (2 * lam + 1)
      rw [hsucc (2 * lam + 1), show 2 * lam + 1 + 1 = 2 * lam + 2 by ring] at h1
      rw [hsucc (2 * lam)]
      linear_combination (-2 * lam) * h1
    have hcoef : 2 * lam * ((ascPochhammer ℝ k).eval (2 * (lam + 1)) /
        (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2)) = c * (((k : ℝ) + 2 * lam + 1) / 2) := by
      have h1 : (ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2) =
          (lam + 1 / 2) * (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) := by
        rw [hsucc, show lam + 1 / 2 + 1 = lam + 1 + 1 / 2 by ring]
      have h2 : (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) ≠ 0 :=
        (ascPochhammer_pos k _ (by linarith)).ne'
      have h3 : lam + 1 / 2 ≠ 0 := by linarith
      have : lam * 2 + 1 ≠ 0 := by linarith
      rw [hc, h1, show 2 * (lam + 1) = 2 * lam + 2 by ring]
      generalize (ascPochhammer ℝ (k + 1)).eval (2 * lam) = A at hkey ⊢
      generalize (ascPochhammer ℝ k).eval (2 * lam + 2) = P at hkey ⊢
      generalize (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) = R at h2 ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h3 h2)] at *
      field_simp
      linear_combination (-1 : ℝ) * hkey
    have hder : Polynomial.derivative (Polynomial.gegenbauer lam (k + 1) -
        Polynomial.C c * Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)) = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_gegenbauer,
        Polynomial.derivative_jacobi, ih (lam + 1) (by linarith),
        show lam - 1 / 2 + 1 = lam + 1 - 1 / 2 by ring, Algebra.smul_def, sub_eq_zero]
      have h2 : algebraMap ℚ ℝ[X] (1 / 2) = Polynomial.C (1 / 2 : ℝ) := by
        rw [Polynomial.algebraMap_apply]
        norm_num
      rw [h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul, hcoef]
      congr 2
      ring
    have hC := Polynomial.eq_C_of_derivative_eq_zero hder
    have h1 : (Polynomial.gegenbauer lam (k + 1) -
        Polynomial.C c * Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)).eval 1 = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_C_mul, eval_one_gegenbauer_real,
        eval_one_jacobi_eq_div, show lam - 1 / 2 + 1 = lam + 1 / 2 by ring, hc]
      rw [div_mul_div_cancel₀ (hpos (k + 1)).ne', sub_self]
    rw [hC, Polynomial.eval_C] at h1
    rw [h1, map_zero, sub_eq_zero] at hC
    exact hC

/-- **Gegenbauer polynomials are Jacobi polynomials**:
`C_k^λ = (2λ)_k / (λ + 1/2)_k · P_k^{(λ - 1/2, λ - 1/2)}` for `λ > -1/2`. -/
theorem gegenbauer_eq_jacobi {lam : ℝ} (hlam : -(1 / 2) < lam) (k : ℕ) :
    Polynomial.gegenbauer lam k =
      Polynomial.C ((ascPochhammer ℝ k).eval (2 * lam) /
          (ascPochhammer ℝ k).eval (lam + 1 / 2)) *
        Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) k :=
  gegenbauer_eq_jacobi_aux k lam hlam

/-- A polynomial of degree at most `n` orthogonal to all polynomials of degree less than `n` is a
multiple of the Jacobi polynomial `P_n^{(α,β)}`, for `α, β > -1`. -/
theorem exists_eq_C_mul_jacobi_of_orthogonal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {g : ℝ[X]}
    (hg : g.natDegree ≤ n)
    (ho : ∀ r : ℝ[X], r.degree < n → ∫ t, g.eval t * r.eval t ∂Polynomial.jacobiMeasure α β = 0) :
    ∃ c : ℝ, g = Polynomial.C c * Polynomial.jacobi α β n := by
  have hμ := TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hn := hμ.natCast_le_encard_support n
  have hne : (Polynomial.jacobi α β n).coeff n ≠ 0 := Polynomial.coeff_jacobi_self_ne_zero
    (Polynomial.ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
  -- Subtracting a multiple of `P_n^{(α, β)}` leaves a polynomial `h` of degree less than `n`.
  set c := g.coeff n / (Polynomial.jacobi α β n).coeff n with hc
  refine ⟨c, ?_⟩
  set h := g - Polynomial.C c * Polynomial.jacobi α β n with hh
  have hdeg : h.degree < n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · rw [hh, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hc, div_mul_cancel₀ _ hne, sub_self]
    · rw [hh, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_jacobi_le α β n).trans_lt hm), mul_zero, sub_self]
  -- Then the monic orthogonal polynomial plus `h` is again monic and orthogonal.
  set p := TauCeti.OrthogonalPolynomials.monic (Polynomial.jacobiMeasure α β) n with hp
  have hint := Polynomial.integrable_eval_jacobiMeasure (α := α) (β := β) hα hβ
  have hdegp : h.degree < p.degree := by rwa [TauCeti.OrthogonalPolynomials.degree_monic]
  have key : p + h = p := by
    refine TauCeti.OrthogonalPolynomials.eq_monic hμ.integrable_pow hn
      ((TauCeti.OrthogonalPolynomials.monic_monic _ _).add_of_left hdegp)
      (by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdegp,
        TauCeti.OrthogonalPolynomials.natDegree_monic])
      fun q hq ↦ ?_
    have hqd : q.degree < n := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hq)
    have hgq : ∫ t, g.eval t * q.eval t ∂Polynomial.jacobiMeasure α β = 0 := ho q hqd
    have hJq : ∫ t, q.eval t * (Polynomial.jacobi α β n).eval t
        ∂Polynomial.jacobiMeasure α β = 0 :=
      Polynomial.integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ hqd
    have hpq : ∫ t, p.eval t * q.eval t ∂Polynomial.jacobiMeasure α β = 0 := by
      rw [hp, TauCeti.OrthogonalPolynomials.monic_jacobiMeasure hα hβ]
      simp only [Polynomial.eval_C_mul, mul_assoc, mul_comm ((Polynomial.jacobi α β n).eval _)]
      rw [integral_const_mul, hJq, mul_zero]
    have i1 : Integrable (fun t ↦ p.eval t * q.eval t) (Polynomial.jacobiMeasure α β) := by
      simpa only [Polynomial.eval_mul] using hint (p * q)
    have i2 : Integrable (fun t ↦ g.eval t * q.eval t) (Polynomial.jacobiMeasure α β) := by
      simpa only [Polynomial.eval_mul] using hint (g * q)
    have i3 : Integrable (fun t ↦ c * (q.eval t * (Polynomial.jacobi α β n).eval t))
        (Polynomial.jacobiMeasure α β) :=
      (by simpa only [Polynomial.eval_mul] using hint (q * Polynomial.jacobi α β n) :
        Integrable _ _).const_mul c
    have e : ∀ t, (p + h).eval t * q.eval t = p.eval t * q.eval t +
        (g.eval t * q.eval t - c * (q.eval t * (Polynomial.jacobi α β n).eval t)) := fun t ↦ by
      rw [hh, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C_mul]
      ring
    rw [TauCeti.OrthogonalPolynomials.pairing_def]
    simp only [e]
    have i4 : Integrable (fun t ↦ g.eval t * q.eval t -
        c * (q.eval t * (Polynomial.jacobi α β n).eval t)) (Polynomial.jacobiMeasure α β) :=
      i2.sub i3
    rw [integral_add i1 i4, integral_sub i2 i3, integral_const_mul, hpq, hgq, hJq]
    ring
  rw [← sub_eq_zero, ← hh]
  exact add_eq_left.1 key

end AnalysisToolkit
