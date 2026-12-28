/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Complex.Measure
import AnalysisToolkit.Sphere.Euclidean.Polar
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Monomials on the unit sphere of `ℂⁿ`

The integrals of the monomials `ζ^α conj ζ^β` against the uniform probability measure `σ` of the
unit sphere of `EuclideanSpace ℂ ι`, where `ι` is a finite type with `n` elements.

## Main results

* `integral_uniformSphereMeasure_prod_norm_sq_pow`:
  `∫ ∏ i, ‖ζ i‖^(2 α i) dσ = (n-1)! α! / (|α| + n - 1)!`.
* `integral_uniformSphereMeasure_monomial_mul_conj_of_ne`: the monomials of different multidegrees
  are orthogonal.
* `integral_uniformSphereMeasure_monomial_mul_conj`: both facts in one formula for
  `∫ ζ^α conj ζ^β dσ`.

The Gaussian moments of `ℂ` are the case `E = ℂ` of Tau Ceti's
`TauCeti.integral_norm_pow_two_mul_mul_exp_neg_mul_norm_sq`
(`TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments`, not compiled in the package store);
here they are a private lemma, from Mathlib's `Complex.integral_rpow_mul_exp_neg_mul_rpow`, which
`AnalysisToolkit.Sphere.Complex.AffineChart` reads with `import all`.

The first integrals are computed with Gaussian integrals, using that the direction and the norm of
a vector are independent for a radial weight (`lintegral_comp_norm_mul_comp_direction`).

**Provenance.** arXiv 2603.14568, `Poly/Gaussian.lean` and `Sphere/Polar.lean` (moments;
there for `Fin (d + 1)`). The orthogonality is new.
-/

public section

open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal ComplexConjugate

namespace AnalysisToolkit

/-- The Gaussian moments of `ℂ`: `∫ ‖a‖^(2k) e^(-b‖a‖²) da = π k! / b^(k+1)` for `b > 0`. -/
private theorem integral_complex_norm_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ a : ℂ, ‖a‖ ^ (2 * k) * Real.exp (-b * ‖a‖ ^ 2) =
      Real.pi * k.factorial / b ^ (k + 1) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * k : ℕ)) (b := b)
    one_le_two (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) hb
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have h1 : -(((2 * k : ℕ) : ℝ) + 2) / 2 = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : (((2 * k : ℕ) : ℝ) + 2) / 2 = (k : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le, Real.rpow_natCast] at h
  rw [h]
  ring

variable {ι : Type*} [Fintype ι]

/-- The Gaussian integral of a monomial of `ℂⁿ`. -/
private theorem integral_gaussian_monomial (β : ι → ℕ) :
    ∫ x : EuclideanSpace ℂ ι, (∏ i, ‖x i‖ ^ (2 * β i)) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      (∏ i, ((β i).factorial : ℝ)) / Real.pi ^ ∑ i, β i := by
  have e : ∀ x : EuclideanSpace ℂ ι,
      (∏ i, ‖x i‖ ^ (2 * β i)) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      ∏ i, (‖x i‖ ^ (2 * β i) * Real.exp (-Real.pi * ‖x i‖ ^ 2)) := fun x ↦ by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp_rw [e]
  have h2 := (PiLp.volume_preserving_symm_measurableEquiv_toLp
    (fun _ : ι ↦ ℂ)).integral_comp' (g := fun y : ι → ℂ ↦
      ∏ i, (‖y i‖ ^ (2 * β i) * Real.exp (-Real.pi * ‖y i‖ ^ 2)))
  refine h2.trans ?_
  rw [integral_fintype_prod_volume_eq_prod (fun (i : ι) (a : ℂ) ↦
    ‖a‖ ^ (2 * β i) * Real.exp (-Real.pi * ‖a‖ ^ 2))]
  have h1 (k : ℕ) : ∫ a : ℂ, ‖a‖ ^ (2 * k) * Real.exp (-Real.pi * ‖a‖ ^ 2) =
      k.factorial / Real.pi ^ k := by
    rw [integral_complex_norm_pow_mul_exp_neg_mul_sq k Real.pi_pos, pow_succ']
    have := Real.pi_ne_zero
    field_simp
  simp_rw [h1]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

private theorem integrable_gaussian_monomial (β : ι → ℕ) :
    Integrable fun x : EuclideanSpace ℂ ι ↦
      (∏ i, ‖x i‖ ^ (2 * β i)) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gaussian_monomial]
  have : (0 : ℝ) < ∏ i, ((β i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast Nat.factorial_pos _
  have := Real.pi_pos
  positivity

/-- The Gaussian integral of `‖x‖^(2N)`. -/
private theorem integral_gaussian_norm_pow [Nonempty ι] (N : ℕ) :
    ∫ x : EuclideanSpace ℂ ι, ‖x‖ ^ (2 * N) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      (N + (Fintype.card ι - 1)).factorial /
        ((Fintype.card ι - 1).factorial * Real.pi ^ N) := by
  classical
  have hcard : (Finset.piAntidiag (Finset.univ : Finset ι) N).card =
      (N + (Fintype.card ι - 1)).choose N := by
    let e : Finset.piAntidiag (Finset.univ : Finset ι) N ≃ Sym ι N :=
      (Equiv.subtypeEquivRight fun x ↦ by simp).trans (Sym.equivNatSumOfFintype ι N).symm
    rw [← Fintype.card_coe, Fintype.card_congr e, Sym.card_sym_eq_choose]
    congr 1
    have := Fintype.card_pos (α := ι)
    omega
  have e : ∀ x : EuclideanSpace ℂ ι, ‖x‖ ^ (2 * N) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      ∑ β ∈ Finset.piAntidiag Finset.univ N, (Nat.multinomial Finset.univ β : ℝ) *
        ((∏ i, ‖x i‖ ^ (2 * β i)) * Real.exp (-Real.pi * ‖x‖ ^ 2)) := fun x ↦ by
    conv_lhs => rw [pow_mul, EuclideanSpace.norm_sq_eq, Finset.sum_pow_eq_sum_piAntidiag,
      Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [← pow_mul]
    ring
  have h : ∀ β ∈ Finset.piAntidiag (Finset.univ : Finset ι) N,
      (Nat.multinomial Finset.univ β : ℝ) *
        ((∏ i, ((β i).factorial : ℝ)) / Real.pi ^ ∑ i, β i) = N.factorial / Real.pi ^ N := by
    intro β hβ
    have hs : ∑ i, β i = N := (Finset.mem_piAntidiag.1 hβ).1
    have := Nat.multinomial_spec (s := Finset.univ) (f := β)
    rw [hs] at this
    rw [hs, ← mul_div_assoc, mul_comm (Nat.multinomial _ _ : ℝ)]
    congr 1
    exact_mod_cast this
  simp_rw [e]
  rw [integral_finsetSum _ fun β _ ↦ (integrable_gaussian_monomial β).const_mul _]
  simp_rw [integral_const_mul, integral_gaussian_monomial]
  rw [Finset.sum_congr rfl h, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_choose ℝ (Nat.le_add_right N _), Nat.add_sub_cancel_left]
  have h1 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

private theorem integrable_gaussian_norm_pow [Nonempty ι] (N : ℕ) :
    Integrable fun x : EuclideanSpace ℂ ι ↦ ‖x‖ ^ (2 * N) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gaussian_norm_pow]
  have := Real.pi_pos
  have : (0 : ℝ) < (N + (Fintype.card ι - 1)).factorial := by
    exact_mod_cast Nat.factorial_pos _
  have : (0 : ℝ) < (Fintype.card ι - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- **The moments of the uniform measure** of the unit sphere of `ℂⁿ`:
`∫ |ζ^α|² dσ = (n-1)! α! / (|α| + n - 1)!`. -/
theorem integral_uniformSphereMeasure_prod_norm_sq_pow [Nonempty ι] (α : ι → ℕ) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ ι) 1,
        ∏ i, ‖(ζ : EuclideanSpace ℂ ι) i‖ ^ (2 * α i)
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      (Fintype.card ι - 1).factorial * (∏ i, ((α i).factorial : ℝ)) /
        (∑ i, α i + (Fintype.card ι - 1)).factorial := by
  set N := ∑ i, α i with hα
  set F : EuclideanSpace ℂ ι → ℝ := fun x ↦ ∏ i, ‖x i‖ ^ (2 * α i) with hF
  set f : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ := fun ζ ↦ F ζ
  have hFc : Continuous F := by
    refine continuous_finsetProd _ fun i _ ↦ (Continuous.norm ?_).pow _
    exact PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i
  have hfc : Continuous f := hFc.comp continuous_subtypeVal
  have hf0 : ∀ ζ, 0 ≤ f ζ := fun ζ ↦ Finset.prod_nonneg fun i _ ↦ by positivity
  set g : ℝ → ℝ := fun r ↦ r ^ (2 * N) * Real.exp (-Real.pi * r ^ 2) with hg
  have hg0 : ∀ x : EuclideanSpace ℂ ι, 0 ≤ g ‖x‖ := fun x ↦ by positivity
  have key := lintegral_comp_norm_mul_comp_direction (E := EuclideanSpace ℂ ι)
    (g := fun r ↦ ENNReal.ofReal (g r)) (by fun_prop)
    (F := fun x ↦ ENNReal.ofReal (F x)) hFc.measurable.ennreal_ofReal
  have hL : ∀ᵐ x : EuclideanSpace ℂ ι,
      ENNReal.ofReal (g ‖x‖) * ENNReal.ofReal (F (‖x‖⁻¹ • x)) =
      ENNReal.ofReal ((∏ i, ‖x i‖ ^ (2 * α i)) * Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℂ ι)] with x hx
    rw [← ENNReal.ofReal_mul (hg0 _)]
    congr 1
    have h1 : F (‖x‖⁻¹ • x) = (∏ i, ‖x i‖ ^ (2 * α i)) * (‖x‖ ^ (2 * N))⁻¹ := by
      simp only [hF, PiLp.smul_apply, norm_smul, norm_inv, norm_norm, mul_pow,
        Finset.prod_mul_distrib, inv_pow]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ 2 * α i),
        ← Finset.mul_sum, ← hα, mul_comm]
    rw [h1, hg]
    field_simp
  have hint : Integrable fun x : EuclideanSpace ℂ ι ↦ g ‖x‖ := integrable_gaussian_norm_pow N
  rw [lintegral_congr_ae hL, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussian_monomial α) (ae_of_all _ fun x ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg0),
    ← ofReal_integral_eq_lintegral_ofReal
      (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (ae_of_all _ hf0), ← ENNReal.ofReal_mul (integral_nonneg hg0)] at key
  replace key := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ by positivity)
    (mul_nonneg (integral_nonneg hg0) (integral_nonneg hf0))).1 key
  rw [integral_gaussian_monomial, hg, integral_gaussian_norm_pow, ← hα] at key
  have h1 : ((N + (Fintype.card ι - 1)).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((Fintype.card ι - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have := Real.pi_ne_zero
  field_simp at key ⊢
  linear_combination -key

/-- **Orthogonality of the monomials** on the unit sphere of `ℂⁿ`: if `α ≠ β` then
`∫ ζ^α conj ζ^β dσ = 0`. -/
theorem integral_uniformSphereMeasure_monomial_mul_conj_of_ne {α β : ι → ℕ} (h : α ≠ β) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ ι) 1,
        (∏ i, (ζ : EuclideanSpace ℂ ι) i ^ α i) *
          conj (∏ i, (ζ : EuclideanSpace ℂ ι) i ^ β i)
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) = 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  -- the unitary map that multiplies the `j`-th coordinate by `c`, with `c^(α j - β j) = -1`
  set t : ℝ := Real.pi / ((α j : ℝ) - β j) with ht
  set c : ℂ := Complex.exp (t * Complex.I) with hc
  have hc1 : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  let u : ι → ℂ ≃ₗᵢ[ℂ] ℂ := fun i ↦
    if i = j then
      { toLinearEquiv := LinearEquiv.smulOfUnit (R := ℂ) (M := ℂ)
          (Units.mk0 c (Complex.exp_ne_zero _))
        norm_map' := fun z ↦ by
          simp only [LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def,
          Units.val_mk0]
          rw [norm_smul, hc1, one_mul] }
    else .refl ℂ ℂ
  let A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    LinearIsometryEquiv.piLpCongrRight 2 u
  have hA (ζ : sphere (0 : EuclideanSpace ℂ ι) 1) (i : ι) :
      ((A • ζ : sphere (0 : EuclideanSpace ℂ ι) 1) : EuclideanSpace ℂ ι) i =
        (if i = j then c else 1) * (ζ : EuclideanSpace ℂ ι) i := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere]
    simp only [A, LinearIsometryEquiv.piLpCongrRight_apply]
    rcases eq_or_ne i j with hi | hi
    · simp only [u, hi, ite_true]
      rfl
    · simp [u, hi]
  set P : (ι → ℕ) → sphere (0 : EuclideanSpace ℂ ι) 1 → ℂ := fun γ ζ ↦
    ∏ i, (ζ : EuclideanSpace ℂ ι) i ^ γ i with hP
  have hPA (γ : ι → ℕ) (ζ) : P γ (A • ζ) = c ^ γ j * P γ ζ := by
    simp only [hP, hA, mul_pow, Finset.prod_mul_distrib, ite_pow, one_pow, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
  have hcc : c ^ α j * conj (c ^ β j) = -1 := by
    have hne : ((α j : ℝ) - β j) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hj)
    have htc : (t : ℂ) * ((α j : ℂ) - β j) = Real.pi := by
      have : t * ((α j : ℝ) - β j) = Real.pi := by rw [ht, div_mul_cancel₀ _ hne]
      exact_mod_cast this
    rw [map_pow, hc, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add, ← Complex.exp_pi_mul_I, ← htc]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hinv := (measurePreserving_smul_uniformSphereMeasure A).integral_comp
    (measurableEmbedding_const_smul A) (fun ζ ↦ P α ζ * conj (P β ζ))
  have heq (ζ) : P α (A • ζ) * conj (P β (A • ζ)) = -(P α ζ * conj (P β ζ)) := by
    rw [hPA, hPA, map_mul, mul_mul_mul_comm, hcc, neg_one_mul]
  simp_rw [heq, integral_neg] at hinv
  exact self_eq_neg.1 hinv.symm

open scoped Classical in
/-- **The integrals of the monomials** on the unit sphere of `ℂⁿ`: `∫ ζ^α conj ζ^β dσ` is
`(n-1)! α! / (|α| + n - 1)!` if `α = β`, and `0` otherwise. -/
theorem integral_uniformSphereMeasure_monomial_mul_conj [Nonempty ι] (α β : ι → ℕ) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ ι) 1,
        (∏ i, (ζ : EuclideanSpace ℂ ι) i ^ α i) *
          conj (∏ i, (ζ : EuclideanSpace ℂ ι) i ^ β i)
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      if α = β then ((Fintype.card ι - 1).factorial * ∏ i, (α i).factorial : ℂ) /
        (∑ i, α i + (Fintype.card ι - 1)).factorial else 0 := by
  split_ifs with h
  · subst h
    have h1 := congrArg ((↑) : ℝ → ℂ) (integral_uniformSphereMeasure_prod_norm_sq_pow α)
    rw [← integral_complex_ofReal] at h1
    push_cast at h1
    push_cast
    rw [← h1]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [map_prod, ← Finset.prod_mul_distrib, Complex.mul_conj]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, Complex.normSq_eq_norm_sq, ← pow_mul]
    push_cast
    ring
  · exact integral_uniformSphereMeasure_monomial_mul_conj_of_ne h

end AnalysisToolkit
