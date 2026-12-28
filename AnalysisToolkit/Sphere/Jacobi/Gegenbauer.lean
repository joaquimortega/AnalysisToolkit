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
public import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import AnalysisToolkit.Sphere.Jacobi.Maximum
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Gegenbauer and Jacobi polynomials

## Main results

* `C_mul_gegenbauer_eq_C_mul_jacobi`: `(λ + 1/2)_k C_k^λ = (2λ)_k P_k^{(λ - 1/2, λ - 1/2)}` for
  every real `λ`, for Tau Ceti's `Polynomial.gegenbauer` and `Polynomial.jacobi`;
  `gegenbauer_eq_jacobi` is the quotient.
* `exists_eq_C_mul_of_orthogonal`, `exists_eq_C_mul_jacobi_of_orthogonal`: a polynomial of degree
  at most `n` orthogonal to the polynomials of degree less than `n` is a multiple of the orthogonal
  polynomial of degree `n`.

The first is proved by induction on `k`: both sides have the same derivative and the same value at
`1`.

**Provenance.** `HarmonicEnsemble/Kernel/Gegenbauer.lean` of MR3550366 (same author, Apache-2.0).
-/

public section

open MeasureTheory Set Polynomial TauCeti.OrthogonalPolynomials

namespace AnalysisToolkit

/-- The value at `1` of the Gegenbauer polynomial, with the rising factorial evaluated. -/
private theorem eval_one_gegenbauer_real (lam : ℝ) (k : ℕ) :
    (Polynomial.gegenbauer lam k).eval 1 = (ascPochhammer ℝ k).eval (2 * lam) / k.factorial := by
  rw [Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

/-- **Gegenbauer polynomials are Jacobi polynomials**, without division:
`(λ + 1/2)_k C_k^λ = (2λ)_k P_k^{(λ - 1/2, λ - 1/2)}` for every real `λ`. -/
theorem C_mul_gegenbauer_eq_C_mul_jacobi (lam : ℝ) (k : ℕ) :
    C ((ascPochhammer ℝ k).eval (lam + 1 / 2)) * gegenbauer lam k =
      C ((ascPochhammer ℝ k).eval (2 * lam)) * jacobi (lam - 1 / 2) (lam - 1 / 2) k := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    have hsucc : ∀ x : ℝ, (ascPochhammer ℝ (k + 1)).eval x =
        x * (ascPochhammer ℝ k).eval (x + 1) := fun x ↦ by
      simp [ascPochhammer_succ_left, eval_comp]
    have hkey : (ascPochhammer ℝ (k + 1)).eval (2 * lam) * (2 * lam + k + 1) =
        2 * lam * (2 * lam + 1) * (ascPochhammer ℝ k).eval (2 * lam + 2) := by
      have h1 := ascPochhammer_succ_eval k (2 * lam + 1)
      rw [hsucc (2 * lam + 1), show 2 * lam + 1 + 1 = 2 * lam + 2 by ring] at h1
      rw [hsucc (2 * lam)]
      linear_combination (-2 * lam) * h1
    set D := C ((ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2)) * gegenbauer lam (k + 1) -
      C ((ascPochhammer ℝ (k + 1)).eval (2 * lam)) * jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)
      with hD
    have hder : derivative D = 0 := by
      have h2 : algebraMap ℚ ℝ[X] (1 / 2) = C (1 / 2 : ℝ) := by
        rw [Polynomial.algebraMap_apply]
        norm_num
      have i := ih (lam + 1)
      rw [show lam + 1 + 1 / 2 = lam + 1 / 2 + 1 by ring, show 2 * (lam + 1) = 2 * lam + 2 by ring,
        show lam + 1 - 1 / 2 = lam - 1 / 2 + 1 by ring] at i
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, derivative_gegenbauer,
        derivative_jacobi, Algebra.smul_def, h2, hsucc (lam + 1 / 2), sub_eq_zero]
      have hk' := congrArg (C : ℝ → ℝ[X]) hkey
      simp only [map_mul, map_add, map_sub, map_ofNat, map_one, map_natCast] at i hk' ⊢
      have h3 : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by
        rw [← C_ofNat, ← C_mul]
        norm_num
      linear_combination (C lam + C (1 / 2)) * 2 * C lam * i -
        C (1 / 2) * jacobi (lam - 1 / 2 + 1) (lam - 1 / 2 + 1) k * hk' -
        (2 * C lam ^ 2 * C ((ascPochhammer ℝ k).eval (2 * lam + 2)) *
          jacobi (lam - 1 / 2 + 1) (lam - 1 / 2 + 1) k -
          C (1 / 2) * C ((ascPochhammer ℝ (k + 1)).eval (2 * lam)) *
          jacobi (lam - 1 / 2 + 1) (lam - 1 / 2 + 1) k) * h3
    have hC := eq_C_of_derivative_eq_zero hder
    have h1 : D.eval 1 = 0 := by
      rw [hD, eval_sub, eval_C_mul,
        eval_C_mul, eval_one_gegenbauer_real, eval_one_jacobi_eq_ascPochhammer_div,
        show lam - 1 / 2 + 1 = lam + 1 / 2 by ring]
      ring
    rw [hC, eval_C] at h1
    rw [h1, map_zero] at hC
    exact sub_eq_zero.1 hC

/-- **Gegenbauer polynomials are Jacobi polynomials**:
`C_k^λ = (2λ)_k / (λ + 1/2)_k · P_k^{(λ - 1/2, λ - 1/2)}` if `(λ + 1/2)_k ≠ 0`. -/
theorem gegenbauer_eq_jacobi {lam : ℝ} {k : ℕ}
    (h : (ascPochhammer ℝ k).eval (lam + 1 / 2) ≠ 0) :
    gegenbauer lam k = C ((ascPochhammer ℝ k).eval (2 * lam) /
      (ascPochhammer ℝ k).eval (lam + 1 / 2)) * jacobi (lam - 1 / 2) (lam - 1 / 2) k := by
  refine mul_left_cancel₀ (C_ne_zero.2 h) ?_
  rw [C_mul_gegenbauer_eq_C_mul_jacobi lam k, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ h]

/-- The relation `gegenbauer_eq_jacobi` for `λ > -1/2`. -/
theorem gegenbauer_eq_jacobi_of_neg_half_lt {lam : ℝ} (hlam : -(1 / 2) < lam) (k : ℕ) :
    gegenbauer lam k = C ((ascPochhammer ℝ k).eval (2 * lam) /
      (ascPochhammer ℝ k).eval (lam + 1 / 2)) * jacobi (lam - 1 / 2) (lam - 1 / 2) k :=
  gegenbauer_eq_jacobi (ascPochhammer_pos _ _ (by linarith)).ne'

/-- In an orthogonal system `p` of an orthogonality measure `μ`, a polynomial of degree at most `n`
that is orthogonal to all polynomials of degree less than `n` is a multiple of `p n`. -/
theorem exists_eq_C_mul_of_orthogonal {μ : Measure ℝ} (hμ : IsOrthogonalityMeasure μ) {p : ℕ → ℝ[X]}
    (hp : IsOrthogonal μ p) {n : ℕ} {g : ℝ[X]} (hg : g.natDegree ≤ n)
    (ho : ∀ r : ℝ[X], r.degree < n → ∫ t, g.eval t * r.eval t ∂μ = 0) :
    ∃ c : ℝ, g = C c * p n := by
  have hne : (p n).coeff n ≠ 0 := by
    rw [hp.coeff_self]; exact leadingCoeff_ne_zero.2 (hp.ne_zero n)
  refine ⟨g.coeff n / (p n).coeff n, ?_⟩
  set c := g.coeff n / (p n).coeff n with hc
  have hdeg : (g - C c * p n).degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · rw [coeff_sub, coeff_C_mul, hc, div_mul_cancel₀ _ hne, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hm),
        coeff_eq_zero_of_natDegree_lt ((hp.natDegree_eq n).le.trans_lt hm), mul_zero, sub_self]
  by_contra hcon
  have h0 : g - C c * p n ≠ 0 := sub_ne_zero.2 hcon
  have hnd := (natDegree_lt_iff_degree_lt h0).2 hdeg
  have h1 := hμ.pairing_self_pos h0
  rw [pairing_sub_left hμ.integrable_pow, pairing_C_mul_left,
    hp.pairing_eq_zero_of_natDegree_lt hμ.integrable_pow hnd, pairing_def, ho _ hdeg] at h1
  simp at h1

/-- A polynomial of degree at most `n` orthogonal to all polynomials of degree less than `n` is a
multiple of the Jacobi polynomial `P_n^{(α,β)}`, for `α, β > -1`. -/
theorem exists_eq_C_mul_jacobi_of_orthogonal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {g : ℝ[X]} (hg : g.natDegree ≤ n)
    (ho : ∀ r : ℝ[X], r.degree < n → ∫ t, g.eval t * r.eval t ∂jacobiMeasure α β = 0) :
    ∃ c : ℝ, g = C c * jacobi α β n :=
  exists_eq_C_mul_of_orthogonal
    (TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure hα hβ)
    (TauCeti.OrthogonalPolynomials.isOrthogonal_jacobi hα hβ) hg ho

end AnalysisToolkit
