/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Space
public import AnalysisToolkit.Disc.Hardy.Coefficients
public import AnalysisToolkit.Disc.TaylorCoeff
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The norm of `A²_α` of the disc in terms of the Taylor coefficients

## Main results

For `α > -1` and `f z = ∑ a_n z^n` in the disc,

`‖f‖²_{2,α} = ∑ |a_n|² n! Γ(α+2) / Γ(n+α+2)`;

for `α = 0` this is `∑ |a_n|² / (n+1)`. The coefficient is the inverse of the coefficient
`Ring.multichoose (α+2) n` of `(1-x)^{-(α+2)}`. Accordingly

`∫ f conj g dA_α = ∑ a_n conj b_n n! Γ(α+2) / Γ(n+α+2)`

for `f, g ∈ A²_α` with coefficients `a_n`, `b_n`, and the monomials are orthogonal.

**Provenance.** `ContractiveBergman/OneVar.lean` of MR3885157,
`ContractiveHardy/Bergman/Basic.lean` of MR3858278 and `MZPolynomials/BergmanNorm.lean` of
MR4289270 (same author, Apache-2.0). The statement is now for every `α > -1`; Parseval's identity
on the circles is the one of `Disc/Hardy/Coefficients`.
-/

public section

open MeasureTheory Metric Set Filter AddCircle Complex
open scoped ENNReal Real Topology ComplexConjugate

namespace AnalysisToolkit

variable {α r : ℝ} {f : ℂ → ℂ} {a : ℕ → ℂ}

private theorem multichoose_eq_prod (α : ℝ) (n : ℕ) :
    Ring.multichoose α n = ∏ i ∈ Finset.range n, (α + i) / (i + 1) := by
  have h : (n.factorial : ℝ) * Ring.multichoose α n = ∏ i ∈ Finset.range n, (α + i) := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  have h2 : (∏ i ∈ Finset.range n, ((i : ℝ) + 1)) = n.factorial := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  rw [Finset.prod_div_distrib, h2, ← h, mul_div_cancel_left₀]
  exact_mod_cast n.factorial_ne_zero

/-- The coefficient `n! Γ(α+2) / Γ(n+α+2)`, which is `∫ |z|^{2n} dA_α` for `α > -1`, is the inverse
of the coefficient `Ring.multichoose (α+2) n` of `x^n` in `(1-x)^{-(α+2)}`, `α > -2`. -/
theorem factorial_mul_Gamma_div_Gamma_eq_inv_multichoose (hα : -2 < α) (n : ℕ) :
    (n.factorial : ℝ) * Real.Gamma (α + 2) / Real.Gamma (n + α + 2) =
      (Ring.multichoose (α + 2) n)⁻¹ := by
  have hpos (m : ℕ) : 0 < (m : ℝ) + α + 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [multichoose_eq_prod]
  induction n with
  | zero =>
    have h : 0 < Real.Gamma (α + 2) := Real.Gamma_pos_of_pos (by linarith)
    simp [h.ne']
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) + α + 2 = (n + α + 2) + 1 := by push_cast; ring
    have h' : α + 2 + (n : ℝ) = n + α + 2 := by ring
    rw [Finset.prod_range_succ, mul_inv, ← ih, h, h', Real.Gamma_add_one (hpos n).ne',
      Nat.factorial_succ, inv_div]
    have := (Real.Gamma_pos_of_pos (hpos n)).ne'
    have := (hpos n).ne'
    push_cast
    field_simp

/-- Parseval's identity on the circle of radius `r < 1`, for lower integrals. -/
private theorem lintegral_circle_enorm_sq (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫⁻ t : UnitAddCircle, ‖f (r * toCircle t)‖ₑ ^ 2 ∂haarAddCircle =
      ∑' n, ‖taylorCoeff f n‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * n)) := by
  have h0 : ENNReal.ofReal 2 ≠ 0 := by norm_num
  have h1 := lintegral_rpow_enorm_eq_eLpNorm_rpow (μ := haarAddCircle) h0 ENNReal.ofReal_ne_top
    (continuous_comp_mul_toCircle hf.continuousOn hr).aestronglyMeasurable
  rw [ENNReal.toReal_ofReal zero_le_two, eLpNorm_circle_rpow_eq_circleAverage two_pos
    (continuous_comp_mul_toCircle hf.continuousOn hr)] at h1
  have h2 := hasSum_norm_sq_taylorCoeff_circleAverage hf hr
  simp only [Real.rpow_two, ENNReal.rpow_two] at h1
  rw [h1, ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h2.summable]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ← pow_mul, mul_comm n, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The norm of `A²_α` in terms of the Taylor coefficients**, as an integral:
`∫ |f|² dA_α = ∑ |a_n|² n! Γ(α+2) / Γ(n+α+2)` for `α > -1` and `f` holomorphic in the disc. -/
theorem lintegral_eNorm_sq_bergmanMeasure (hα : -1 < α)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂bergmanMeasure α = ∑' n : ℕ, ‖taylorCoeff f n‖ₑ ^ 2 *
      ENNReal.ofReal (n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2)) := by
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) with hw
  have hwm : Measurable w := by fun_prop
  have hmom (n : ℕ) : ∫⁻ r in Ioo (0 : ℝ) 1, w r * ENNReal.ofReal (r ^ (2 * n)) =
      ENNReal.ofReal (n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2)) := by
    rw [← lintegral_norm_pow_bergmanMeasure hα n,
      lintegral_bergmanMeasure_eq_lintegral_circle α (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp [hw, abs_of_pos hr.1]
  have h1 : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, ∑' n,
        ‖taylorCoeff f n‖ₑ ^ 2 * (w r * ENNReal.ofReal (r ^ (2 * n))) := by
    rw [lintegral_eNorm_rpow_bergmanMeasure α 2 hf.continuousOn]
    simp only [ENNReal.rpow_two]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [lintegral_circle_enorm_sq hf (Ioo_subset_Ico_self hr), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ mul_left_comm _ _ _
  simp only [ENNReal.rpow_two] at h1
  rw [h1, lintegral_tsum fun n ↦ by fun_prop]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), hmom]

/-- **The norm of `A²_α` in terms of the Taylor coefficients**:
`‖f‖²_{2,α} = ∑ |a_n|² n! Γ(α+2) / Γ(n+α+2)` for `α > -1` and `f` holomorphic in the disc. -/
theorem bergmanNorm_two_sq_eq_tsum (hα : -1 < α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm 2 α f ^ 2 = ∑' n : ℕ, ‖taylorCoeff f n‖ₑ ^ 2 *
      ENNReal.ofReal (n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2)) := by
  rw [← lintegral_eNorm_sq_bergmanMeasure hα hf]
  exact (TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero
    (aestronglyMeasurable_bergmanMeasure α hf.continuousOn)).symm

/-- The norm of `A²_α`, `α > -1`, of the sum of a power series: `‖∑ a_n z^n‖²_{2,α}` is
`∑ |a_n|² n! Γ(α+2) / Γ(n+α+2)`. -/
theorem bergmanNorm_two_sq_of_hasSum (hα : -1 < α)
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    bergmanNorm 2 α f ^ 2 = ∑' n : ℕ, ‖a n‖ₑ ^ 2 *
      ENNReal.ofReal (n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2)) := by
  simp only [bergmanNorm_two_sq_eq_tsum hα (differentiableOn_of_hasSum h),
    taylorCoeff_eq_of_hasSum h]

/-- The norm of the unweighted Bergman space: `‖f‖²_{2,0} = ∑ |a_n|² / (n+1)`. -/
theorem bergmanNorm_two_zero_sq_of_hasSum
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    bergmanNorm 2 0 f ^ 2 = ∑' n : ℕ, ‖a n‖ₑ ^ 2 / ((n : ℝ≥0∞) + 1) := by
  rw [bergmanNorm_two_sq_of_hasSum (by norm_num) h]
  refine tsum_congr fun n ↦ ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : (n.factorial : ℝ) * Real.Gamma (0 + 2) / Real.Gamma (n + 0 + 2) = (n + 1 : ℝ)⁻¹ := by
    have h2 : (n : ℝ) + 0 + 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [zero_add, Real.Gamma_two, mul_one, h2, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    push_cast
    field_simp
  rw [h1, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, div_eq_mul_inv]

/-! ## The inner product -/

variable {g : ℂ → ℂ}

/-- The norm formula with a real integral and a real sum. -/
private theorem hasSum_norm_sq_taylorCoeff_mul (hα : -1 < α) (hf : MemBergman 2 α f) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeff f n‖ ^ 2 *
        (n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2)))
      (∫ z, ‖f z‖ ^ 2 ∂bergmanMeasure α) := by
  set c : ℕ → ℝ := fun n ↦ n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2)
  have hc0 (n : ℕ) : 0 ≤ c n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.Gamma_nonneg_of_nonneg (by linarith))) (Real.Gamma_nonneg_of_nonneg (by linarith))
  have hm := hf.memLp.integrable_norm_pow two_ne_zero
  have h : ENNReal.ofReal (∫ z, ‖f z‖ ^ 2 ∂bergmanMeasure α) =
      ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * c n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hm (.of_forall fun _ ↦ sq_nonneg _)]
    simp only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    exact lintegral_eNorm_sq_bergmanMeasure hα hf.differentiableOn
  have hnn (n : ℕ) : 0 ≤ ‖taylorCoeff f n‖ ^ 2 * c n := mul_nonneg (sq_nonneg _) (hc0 n)
  have hs : Summable fun n ↦ ‖taylorCoeff f n‖ ^ 2 * c n := by
    refine (ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)).congr fun n ↦ ?_
    exact ENNReal.toReal_ofReal (hnn n)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg hnn)] at h
  exact h ▸ hs.hasSum

/-- Polarization of the squared modulus. -/
private theorem mul_conj_eq_polarization (u v : ℂ) :
    u * conj v = (((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u + -1 * v‖ ^ 2 : ℝ) : ℂ) +
      I * ((‖u + I * v‖ ^ 2 : ℝ) : ℂ) - I * ((‖u + -I * v‖ ^ 2 : ℝ) : ℂ)) / 4 := by
  push_cast
  simp only [← mul_conj', map_add, map_mul, map_neg, map_one, conj_I]
  linear_combination ((u * conj v - v * conj u) / 2) * I_sq

private theorem taylorCoeff_add_mul (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (c : ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ f z + c * g z) n = taylorCoeff f n + c * taylorCoeff g n := by
  refine taylorCoeff_eq_of_hasSum
    (a := fun n ↦ taylorCoeff f n + c * taylorCoeff g n) (fun z hz ↦ ?_) n
  refine ((hasSum_taylorCoeff hf hz).add ((hasSum_taylorCoeff hg hz).mul_left c)).congr_fun
    fun k ↦ ?_
  rw [add_mul, mul_assoc]

/-- **The inner product of `A²_α` in terms of the Taylor coefficients**:
`∫ f conj g dA_α = ∑ a_n conj b_n n! Γ(α+2) / Γ(n+α+2)` for `α > -1` and `f, g ∈ A²_α`. -/
theorem hasSum_taylorCoeff_mul_conj_bergmanMeasure (hα : -1 < α) (hf : MemBergman 2 α f)
    (hg : MemBergman 2 α g) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * conj (taylorCoeff g n) *
        ((n.factorial * Real.Gamma (α + 2) / Real.Gamma (n + α + 2) : ℝ) : ℂ))
      (∫ z, f z * conj (g z) ∂bergmanMeasure α) := by
  have hm (c : ℂ) : MemBergman 2 α fun z ↦ f z + c * g z := hf.add (hg.const_mul c)
  have hi (c : ℂ) : Integrable (fun z ↦ ((‖f z + c * g z‖ ^ 2 : ℝ) : ℂ)) (bergmanMeasure α) :=
    ((hm c).memLp.integrable_norm_pow two_ne_zero).ofReal
  have hs (c : ℂ) := Complex.hasSum_ofReal.2 (hasSum_norm_sq_taylorCoeff_mul hα (hm c))
  simp only [← integral_complex_ofReal,
    taylorCoeff_add_mul hf.differentiableOn hg.differentiableOn] at hs
  have h := ((((hs 1).sub (hs (-1))).add ((hs I).mul_left I)).sub
    ((hs (-I)).mul_left I)).div_const 4
  rw [← integral_sub (hi 1) (hi (-1)), ← integral_const_mul, ← integral_const_mul,
    ← integral_add, ← integral_sub, ← integral_div] at h
  · simp only [one_mul, ← mul_conj_eq_polarization] at h
    refine h.congr_fun fun n ↦ ?_
    rw [mul_conj_eq_polarization]
    push_cast
    ring
  exacts [((hi 1).sub (hi (-1))).add ((hi I).const_mul I), (hi (-I)).const_mul I,
    (hi 1).sub (hi (-1)), (hi I).const_mul I]

/-- **The monomials are orthogonal** in `A²_α`, `α > -1`: `∫ z^m conj (z^n) dA_α` is
`m! Γ(α+2) / Γ(m+α+2)` if `m = n`, and `0` otherwise. -/
theorem integral_pow_mul_conj_pow_bergmanMeasure (hα : -1 < α) (m n : ℕ) :
    ∫ z : ℂ, z ^ m * conj (z ^ n) ∂bergmanMeasure α =
      if m = n then ((m.factorial * Real.Gamma (α + 2) / Real.Gamma (m + α + 2) : ℝ) : ℂ)
      else 0 := by
  have hmem (k : ℕ) : MemBergman 2 α fun z : ℂ ↦ z ^ k := by
    simpa using memBergman_polynomial (Polynomial.X ^ k) 2 α
  have hcoeff (k j : ℕ) : taylorCoeff (fun z : ℂ ↦ z ^ k) j = if j = k then 1 else 0 := by
    refine taylorCoeff_eq_of_hasSum (a := fun j ↦ if j = k then 1 else 0) (fun z _ ↦ ?_) j
    have h := hasSum_single (f := fun j ↦ (if j = k then (1 : ℂ) else 0) * z ^ j) k
      fun j hj ↦ by simp [hj]
    simpa using h
  rw [← (hasSum_taylorCoeff_mul_conj_bergmanMeasure hα (hmem m) (hmem n)).tsum_eq,
    tsum_eq_single m fun k hk ↦ by simp [hcoeff, hk]]
  simp [hcoeff]

end AnalysisToolkit
