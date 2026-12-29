/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.PoissonSzego.Formula

/-!
# The Cauchy–Szegő formula of the unit ball of `ℂⁿ`

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere of `ℂⁿ`,
and `⟨a, ζ⟩` of the textbooks, linear in `a`, is Mathlib's `inner ℂ ζ a`.

## Main results

* `integral_inv_one_sub_inner_pow_smul_eq`: `h(a) = ∫ h(ζ) (1 - ⟨a, ζ⟩)^(-n) dσ(ζ)` for `h`
  continuous on the closed ball and holomorphic inside.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set TauCeti.Probability

namespace AnalysisToolkit

variable {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℂ G] [CompleteSpace G]

/-- **The Cauchy–Szegő formula.** For `h` continuous on the closed ball of `ℂⁿ`, `n ≥ 1`, and
holomorphic inside, and `a` in the ball, `∫ (1 - ⟨a, ζ⟩)^(-n) h(ζ) dσ(ζ) = h(a)`, where `⟨a, ζ⟩`
is `inner ℂ ζ a`. -/
theorem integral_inv_one_sub_inner_pow_smul_eq (hn : 1 ≤ n) {h : EuclideanSpace ℂ (Fin n) → G}
    (hh : DiffContOnCl ℂ h (ball 0 1)) (ha : ‖a‖ < 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ((1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) a) ^ n)⁻¹ • h ζ
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = h a := by
  have ht : (0 : ℝ) < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have ht' : (1 - (‖a‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast ht.ne'
  set c : ℂ := ((1 - (‖a‖ : ℂ) ^ 2) ^ n)⁻¹ with hcdef
  have hin : Differentiable ℂ fun z : EuclideanSpace ℂ (Fin n) ↦ c * (1 - inner ℂ a z) ^ n :=
    (((differentiable_const 1).sub (innerSL ℂ a).differentiable).pow n).const_mul c
  -- the Poisson–Szegő formula for `c (1 - ⟨·, a⟩)^n h`
  have key := integral_poissonSzegoKernel_smul_eq hn
    (h := fun z ↦ (c * (1 - inner ℂ a z) ^ n) • h z)
    ⟨hin.differentiableOn.smul hh.differentiableOn,
      hin.continuous.continuousOn.smul hh.continuousOn⟩ ha
  have haa : inner ℂ a a = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
  rw [haa, hcdef, inv_mul_cancel₀ (pow_ne_zero n ht'), one_smul] at key
  rw [← key]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have h1 := one_sub_inner_ne_zero ha (norm_eq_of_mem_sphere ζ).le
  have h2 : (starRingEnd ℂ) (1 - inner ℂ a (ζ : EuclideanSpace ℂ (Fin n))) =
      1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) a := by
    rw [map_sub, map_one, inner_conj_symm]
  have h3 : 1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) a ≠ 0 := by
    rw [← h2]
    exact (map_ne_zero _).2 h1
  dsimp only
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  rw [poissonSzegoKernel, pow_mul]
  push_cast
  rw [← Complex.mul_conj', h2, mul_pow]
  field_simp

end AnalysisToolkit
