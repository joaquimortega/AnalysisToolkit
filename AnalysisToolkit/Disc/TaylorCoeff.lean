/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.PowerSeries.Approximation

/-!
# Taylor coefficients of functions of the unit disc

## Main definitions

* `AnalysisToolkit.taylorCoeff f n`: the Taylor coefficient `f^(n)(0) / n!`.
* `AnalysisToolkit.taylorPoly f N`: the Taylor polynomial `∑_{n < N} a_n X^n`.

## Main results

* `AnalysisToolkit.hasSum_taylorCoeff`, `differentiableOn_of_hasSum`, `taylorCoeff_eq_of_hasSum`.
* `AnalysisToolkit.taylorCoeff_eq_coeff_taylorSeries`: the relation with
  `TauCeti.taylorSeries f 0`, the same notion as a formal power series.
* `AnalysisToolkit.taylorCoeff_congr`, `taylorCoeff_add`, `taylorCoeff_const_mul`,
  `taylorCoeff_mul`, `taylorCoeff_dilate`, `forall_taylorCoeff_eq_zero_iff`.
* `AnalysisToolkit.exists_polynomial_norm_dilate_sub_le`: uniform approximation of the dilations
  by polynomials.

**Provenance.** `ContractiveHardy/{Defs,Coefficients}.lean` of MR3858278 (same author,
Apache-2.0). Changed: the coefficients of a product and the approximation by polynomials come
from Tau Ceti.
-/

@[expose] public noncomputable section

open Metric Set
open scoped ENNReal NNReal Topology

namespace AnalysisToolkit

variable {f g : ℂ → ℂ}

/-- The Taylor coefficient of order `n` of `f` at `0`: `a_n = f^(n)(0) / n!`, so that
`f(z) = ∑ a_n z^n` if `f` is holomorphic in a disc centred at `0`. For `f` analytic at `0` these
are the coefficients of `TauCeti.taylorSeries f 0` (`taylorCoeff_eq_coeff_taylorSeries`). -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

/-! ### Taylor coefficients -/

/-- A power series that converges in the disc is the power series of its sum, in the sense of
`HasFPowerSeriesOnBall`. -/
private theorem hasFPowerSeriesOnBall_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  refine ⟨?_, one_pos, fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hr' : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((h r hr').summable.norm.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg]
  · rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h y hy

/-- An analytic function in the disc is the sum of its Taylor series. -/
theorem hasSum_taylorCoeff (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ taylorCoeff f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- A power series that converges in the disc has an analytic sum. -/
theorem differentiableOn_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  have := (hasFPowerSeriesOnBall_of_hasSum h).differentiableOn
  rwa [← ENNReal.ofReal_one, Metric.eball_ofReal] at this

/-- Uniqueness of the coefficients of a power series. -/
theorem taylorCoeff_eq_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) (n : ℕ) :
    taylorCoeff f n = a n := by
  have hf := differentiableOn_of_hasSum h
  have h₁ := (hasFPowerSeriesOnBall_of_hasSum h).hasFPowerSeriesAt
  have h₂ := (hasFPowerSeriesOnBall_of_hasSum
    fun z hz ↦ hasSum_taylorCoeff hf hz).hasFPowerSeriesAt
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h₂.eq_formalMultilinearSeries h₁)) n

/-- The power series of a polynomial. -/
theorem hasSum_coeff_mul_pow (h : Polynomial ℂ) (z : ℂ) :
    HasSum (fun n ↦ h.coeff n * z ^ n) (h.eval z) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [Polynomial.notMem_support_iff.1 hm, zero_mul]

/-- The Taylor coefficients of a polynomial are its coefficients. -/
theorem taylorCoeff_eval (h : Polynomial ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ h.eval z) n = h.coeff n :=
  taylorCoeff_eq_of_hasSum (fun z _ ↦ hasSum_coeff_mul_pow h z) n

/-- `taylorCoeff` is the coefficient of Tau Ceti's Taylor series `TauCeti.taylorSeries f 0`. -/
theorem taylorCoeff_eq_coeff_taylorSeries (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeff f n = PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
  rw [hf.coeff_taylorSeries_eq_iteratedDeriv_div, taylorCoeff]

/-- The coefficients of a product of functions analytic at `0`. -/
theorem taylorCoeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeff (fun z ↦ f z * g z) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, taylorCoeff f ij.1 * taylorCoeff g ij.2 := by
  have h : taylorCoeff (f * g) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, taylorCoeff f ij.1 * taylorCoeff g ij.2 := by
    simp only [taylorCoeff_eq_coeff_taylorSeries (hf.mul hg),
      taylorCoeff_eq_coeff_taylorSeries hf, taylorCoeff_eq_coeff_taylorSeries hg,
      TauCeti.taylorSeries_mul hf hg, PowerSeries.coeff_mul]
  exact h

/-- The coefficients depend only on the values near `0`. -/
theorem taylorCoeff_congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : taylorCoeff f n = taylorCoeff g n := by
  rw [taylorCoeff, taylorCoeff, h.iteratedDeriv_eq]

/-- The coefficients of a sum of functions analytic at `0`. -/
theorem taylorCoeff_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeff (fun z ↦ f z + g z) n = taylorCoeff f n + taylorCoeff g n := by
  have h := taylorCoeff_eq_coeff_taylorSeries (hf.add hg) n
  rw [TauCeti.taylorSeries_add hf hg, map_add, ← taylorCoeff_eq_coeff_taylorSeries hf,
    ← taylorCoeff_eq_coeff_taylorSeries hg] at h
  exact h

/-- The coefficients of a multiple: `a_n(c f) = c a_n(f)`. -/
theorem taylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ c * f z) n = c * taylorCoeff f n := by
  rw [taylorCoeff, iteratedDeriv_const_mul_field, taylorCoeff, mul_div_assoc]

/-- The coefficients of a dilation: `a_n(f(ρ ·)) = ρ^n a_n(f)`. -/
theorem taylorCoeff_dilate (f : ℂ → ℂ) (ρ : ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ f (ρ * z)) n = ρ ^ n * taylorCoeff f n := by
  have key : ∀ m : ℕ, iteratedDeriv m (fun z ↦ f (ρ * z)) =
      fun z ↦ ρ ^ m * iteratedDeriv m f (ρ * z) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      funext z
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, deriv_const_mul_field,
        deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]
  simp only [taylorCoeff, key, mul_zero, mul_div_assoc]

/-- All the coefficients vanish only for the zero function. -/
theorem forall_taylorCoeff_eq_zero_iff (hf : DifferentiableOn ℂ f (ball 0 1)) :
    (∀ n, taylorCoeff f n = 0) ↔ EqOn f 0 (ball 0 1) := by
  constructor
  · intro h z hz
    have := hasSum_taylorCoeff hf hz
    simp only [h, zero_mul] at this
    exact this.unique hasSum_zero
  · intro h n
    refine taylorCoeff_eq_of_hasSum (a := fun _ ↦ 0) (fun z hz ↦ ?_) n
    simp [h hz, hasSum_zero]

/-! ### The Taylor polynomials -/

/-- The Taylor polynomial `∑_{n < N} a_n X^n` of `f` at `0`, with the terms of degree `< N`. -/
def taylorPoly (f : ℂ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range N, Polynomial.C (taylorCoeff f n) * Polynomial.X ^ n

/-- The coefficients of the Taylor polynomial: `a_n` for `n < N`, and `0` otherwise. -/
theorem coeff_taylorPoly (f : ℂ → ℂ) (N n : ℕ) :
    (taylorPoly f N).coeff n = if n < N then taylorCoeff f n else 0 := by
  simp [taylorPoly]

/-- A dilation `f(ρ ·)`, `0 ≤ ρ < 1`, of a function holomorphic in the disc is uniformly close to
a polynomial in the disc. -/
theorem exists_polynomial_norm_dilate_sub_le (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, ‖f (ρ * z) - P.eval z‖ ≤ ε := by
  obtain ⟨h, hh, hfh⟩ := hf.exists_differentiable_norm_sub_lt hρ.2 (half_pos hε)
  obtain ⟨P, hP⟩ := (hh.comp (differentiable_id.const_mul (ρ : ℂ))).exists_polynomial_norm_sub_lt
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) (half_pos hε)
  refine ⟨P, fun z hz ↦ ?_⟩
  have h1 := hfh (ρ * z) (by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1]
    exact mul_le_of_le_one_right hρ.1 (mem_ball_zero_iff.1 hz).le)
  have h2 := hP z hz
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f (ρ * z)) (h (ρ * z)) (P.eval z)
  simp only [Function.comp_apply, id_eq] at h2
  linarith

end AnalysisToolkit
