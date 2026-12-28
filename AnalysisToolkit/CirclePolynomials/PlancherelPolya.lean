/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.CirclePolynomials.Arcs
public import AnalysisToolkit.CirclePolynomials.Basic
public import AnalysisToolkit.CirclePolynomials.Dilation
public import AnalysisToolkit.Complex.Polar
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# The Plancherel-Pólya inequality for polynomials on the circle

The upper Marcinkiewicz-Zygmund inequality `∑ |q(z_j)| ^ p ≤ C A n ‖q‖_p ^ p`, `0 < p < ∞`, for the
polynomials `q` of degree at most `n` and points `z_j` of the unit circle with at most `A` of them
in each arc of length `1 / n`, its converse, and the same upper bound for points near the circle.
The norm `‖q‖_p ^ p` is the circle average of `|q| ^ p`.

## Main results

* `exists_sum_norm_eval_rpow_le_of_ncard_ball_le`: points near the circle.
* `exists_sum_norm_eval_rpow_le_of_ncard_arc_le`, `exists_sum_norm_eval_rpow_le_of_separated`:
  points of the circle.
* `exists_norm_eval_rpow_le_mul_circleAverage`, `exists_circleAverage_norm_eval_rpow_le_rpow_mul`:
  Nikolskii's inequalities.
* `circleAverage_norm_eval_rpow_pos`: the norm of a nonzero polynomial is positive.
* `exists_ncard_arc_le_of_sum_norm_eval_rpow_le`: the converse.

## Implementation notes

* Upper bound: the submean property of `|q| ^ p` on discs of radius `1 / n`, and the integrals of
  `|q| ^ p` on the circles of radius close to `1`.
* Converse: it is tested on a rotation of a power, at least `1 / p`, of the square of a Fejér-type
  mean, of degree at most `n`, which is bounded from below on an arc of length of order `1 / n`.

**Provenance.** `MarcinkiewiczZygmund/PlancherelPolya.lean` and parts of `Basic.lean` of MR2312468
(same author, Apache-2.0). The statements no longer refer to triangular families; the norms are
circle averages, and the numbers of points are written with `Set.ncard`.
-/

public section

open MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

universe u

variable {p : ℝ}

/-! ## A localizing polynomial -/

/-- The sum of the first `k + 1` powers of `e^{iθ}` is large if `k |θ| ≤ 1 / 2`. -/
private lemma half_le_norm_sum_exp_pow (k : ℕ) {θ : ℝ} (hkθ : (k : ℝ) * |θ| ≤ 1 / 2) :
    ((k + 1 : ℕ) : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j‖ := by
  have hsum : ‖(∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j) - (k + 1 : ℕ)‖ ≤
      (k + 1 : ℕ) * (1 / 2) := by
    have h : (∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j) - (k + 1 : ℕ) =
        ∑ j ∈ Finset.range (k + 1), ((Circle.exp θ : ℂ) ^ j - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h]
    refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 / 2 : ℝ)) fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have he : (Circle.exp θ : ℂ) ^ j = Circle.exp (j * θ) := by
      rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    have h1 := norm_circleExp_sub_circleExp_le (j * θ) 0
    rw [Circle.exp_zero, Circle.coe_one, sub_zero, abs_mul, Nat.abs_cast] at h1
    rw [he]
    exact h1.trans ((mul_le_mul_of_nonneg_right hj' (abs_nonneg _)).trans hkθ)
  have := norm_sub_norm_le ((k + 1 : ℕ) : ℂ) (∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j)
  rw [Complex.norm_natCast, norm_sub_rev] at this
  linarith

/-- The sum of the first `k + 1` powers of `X` has degree at most `k`. -/
private lemma natDegree_geomSum_le (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), X ^ j : ℂ[X]).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_X_pow_le j).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hj))

/-- The mean of the square of the sum of the first `k + 1` powers on the circle, by Parseval. -/
private lemma circleAverage_norm_sq_geomSum (k : ℕ) :
    Real.circleAverage (fun z ↦ ‖(∑ j ∈ Finset.range (k + 1), X ^ j : ℂ[X]).eval z‖ ^ 2) 0 1 =
      (k + 1 : ℕ) := by
  set D : ℂ[X] := ∑ j ∈ Finset.range (k + 1), X ^ j with hD
  have hcoeff (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : ‖D.coeff j‖ ^ 2 = 1 := by
    rw [hD, finsetSum_coeff]
    simp only [coeff_X_pow, Finset.sum_ite_eq, ite_eq_left hj, norm_one, one_pow]
  have hsum : ∑ j ∈ D.support, ‖D.coeff j‖ ^ 2 =
      ∑ j ∈ Finset.range (k + 1), ‖D.coeff j‖ ^ 2 := by
    refine Finset.sum_subset (supp_subset_range (Nat.lt_succ_of_le (natDegree_geomSum_le k)))
      fun j _ hj ↦ ?_
    rw [notMem_support_iff.1 hj, norm_zero, zero_pow two_ne_zero]
  rw [← sum_sq_norm_coeff_eq_circleAverage, hsum, Finset.sum_congr rfl hcoeff,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The mean of the first `k + 1` powers of a point of the circle is in the closed unit disc. -/
private lemma norm_inv_mul_sum_pow_le_one (k : ℕ) (z : Circle) :
    ‖((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (z : ℂ) ^ j‖ ≤ 1 := by
  have h : ‖∑ j ∈ Finset.range (k + 1), (z : ℂ) ^ j‖ ≤ (k + 1 : ℕ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [Circle.norm_coe]
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_one₀ (by positivity)]
  exact h

/-- There is a polynomial `a` of degree at most `K`, bounded by `1` on the circle, with `a(1) = 1`,
`|a| ≥ 1/4` on the arc `|θ| ≤ 1 / K`, and mean of `|a| ^ p` at most `2 / (K + 1)` for all
`p ≥ 1`. -/
private theorem exists_localizer (K : ℕ) :
    ∃ a : ℂ[X], a.natDegree ≤ K ∧ a.eval 1 = 1 ∧ (∀ z : Circle, ‖a.eval (z : ℂ)‖ ≤ 1) ∧
      (∀ θ : ℝ, |θ| * K ≤ 1 → 1 / 4 ≤ ‖a.eval (Circle.exp θ : ℂ)‖) ∧
      ∀ p : ℝ, 1 ≤ p → Real.circleAverage (fun z ↦ ‖a.eval z‖ ^ p) 0 1 ≤ 2 / (K + 1) := by
  set k := K / 2
  set D : ℂ[X] := ∑ j ∈ Finset.range (k + 1), X ^ j with hD
  set c : ℂ := ((k + 1 : ℕ) : ℂ)⁻¹ with hc
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hcn : ‖c‖ = ((k + 1 : ℕ) : ℝ)⁻¹ := by rw [hc, norm_inv, Complex.norm_natCast]
  have hDev (w : ℂ) : D.eval w = ∑ j ∈ Finset.range (k + 1), w ^ j := by
    simp only [hD, eval_finsetSum, eval_pow, eval_X]
  have hb (z : Circle) : ‖c * D.eval (z : ℂ)‖ ≤ 1 := by
    rw [hDev]
    exact norm_inv_mul_sum_pow_le_one k z
  have ha (w : ℂ) : ((C c * D) ^ 2).eval w = (c * D.eval w) ^ 2 := by
    rw [eval_pow, eval_mul, eval_C]
  refine ⟨(C c * D) ^ 2, ?_, ?_, fun z ↦ ?_, fun θ hθ ↦ ?_, fun p hp ↦ ?_⟩
  · refine natDegree_pow_le.trans ?_
    have := (natDegree_C_mul_le c D).trans (natDegree_geomSum_le k)
    omega
  · have h1 : c * D.eval 1 = 1 := by
      simp only [hDev, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hc]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero)
    rw [ha, h1, one_pow]
  · rw [ha, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hb z)
  · have hkθ : (k : ℝ) * |θ| ≤ 1 / 2 := by
      have h2 : (2 : ℝ) * k ≤ K := by exact_mod_cast (show 2 * k ≤ K by omega)
      nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg θ)]
    have hhalf : 1 / 2 ≤ ‖c * D.eval (Circle.exp θ : ℂ)‖ := by
      rw [norm_mul, hcn, hDev, le_inv_mul_iff₀ hk1, mul_one_div]
      exact half_le_norm_sum_exp_pow k hkθ
    rw [ha, norm_pow]
    nlinarith
  · have hp0 : 0 ≤ p := zero_le_one.trans hp
    have hle : Real.circleAverage (fun z ↦ ‖((C c * D) ^ 2).eval z‖ ^ p) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖c‖ ^ 2 • ‖D.eval z‖ ^ 2) 0 1 := by
      refine Real.circleAverage_mono
        (((Polynomial.continuous _).norm.rpow_const fun _ ↦ Or.inr hp0).continuousOn
          |>.circleIntegrable zero_le_one)
        (Continuous.continuousOn (by fun_prop) |>.circleIntegrable zero_le_one) fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      rw [ha, norm_pow, smul_eq_mul, ← mul_pow, ← norm_mul]
      refine (Real.rpow_le_rpow_of_exponent_ge' (by positivity)
        (pow_le_one₀ (norm_nonneg _) (hb ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩))
        zero_le_one hp).trans_eq (Real.rpow_one _)
    refine hle.trans ?_
    rw [Real.circleAverage_fun_smul, circleAverage_norm_sq_geomSum k, hcn, smul_eq_mul]
    have h2 : (K : ℝ) + 1 ≤ 2 * (k + 1 : ℕ) := by
      exact_mod_cast (show K + 1 ≤ 2 * (k + 1) by omega)
    rw [show (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 * (k + 1 : ℕ) = 1 / (k + 1 : ℕ) by field_simp,
      div_le_div_iff₀ hk1 (by positivity)]
    linarith

/-! ## The inequality -/

/-- The submean property of `|q|^p` on the disc of radius `1 / n`. -/
private theorem norm_eval_rpow_le_integral_ball (hp : 0 ≤ p) {n : ℕ} (hn : 1 ≤ n) (q : ℂ[X])
    (w : ℂ) :
    ‖q.eval w‖ ^ p ≤ (n : ℝ) ^ 2 / π * ∫ z in ball w (1 / n), ‖q.eval z‖ ^ p := by
  have : (0 : ℝ) < n := by positivity
  have hr : (0 : ℝ) < 1 / n := by positivity
  have han : AnalyticOnNhd ℂ (fun z ↦ q.eval z) (closedBall w (1 / n)) :=
    (q.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have h := han.norm_rpow_le_setAverage_ball hr hp
  have hvol : volume.real (ball w (1 / n)) = π / (n : ℝ) ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rwa [setAverage_eq, smul_eq_mul, hvol, inv_div] at h

/-- The points within distance `1 / n` of a given point are at most `9 A`. -/
private theorem card_filter_le {n : ℕ} (hn : 1 ≤ n) {ι : Type u} [Fintype ι] (z : ι → Circle)
    {A : ℝ} (hA : ∀ x, ({j | z j ∈ Circle.exp '' Ioo x (x + 1 / n)}.ncard : ℝ) ≤ A) (ζ : ℂ)
    [DecidablePred fun j ↦ ζ ∈ ball (z j : ℂ) (1 / n)] :
    ((Finset.univ.filter fun j ↦ ζ ∈ ball (z j : ℂ) (1 / n)).card : ℝ) ≤ 9 * A := by
  have hn0 : (0 : ℝ) < n := by positivity
  set S := Finset.univ.filter fun j ↦ ζ ∈ ball (z j : ℂ) (1 / n) with hS
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA 0)
  rcases S.eq_empty_or_nonempty with h | ⟨j₀, hj₀⟩
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  set x₀ := Complex.arg (z j₀ : ℂ)
  have hz₀ : Circle.exp x₀ = z j₀ := Circle.exp_arg _
  have hsub : ∀ j ∈ S, ∃ t ∈ Ioo (x₀ - 4 / n) (x₀ - 4 / n + 8 / n), Circle.exp t = z j := by
    intro j hj
    have h1 : dist ζ (z j : ℂ) < 1 / n := by
      simpa [hS] using hj
    have h2 : dist ζ (z j₀ : ℂ) < 1 / n := by
      simpa [hS] using hj₀
    have h3 : ‖(z j : ℂ) - z j₀‖ < 2 / n := by
      rw [← dist_eq_norm, show (2 : ℝ) / n = 1 / n + 1 / n by ring]
      exact (dist_triangle_left _ _ ζ).trans_lt (add_lt_add h1 h2)
    obtain ⟨t, ht, hzt⟩ := exists_eq_mul_circleExp_of_norm_le (z := z j₀) (w := z j)
      (δ := 2 / n) (by rw [norm_sub_rev]; exact h3.le)
    have h4 : π / 2 * (2 / n) < 4 / n := by
      rw [show π / 2 * (2 / n) = π / n by ring]
      exact div_lt_div_of_pos_right Real.pi_lt_four hn0
    obtain ⟨h5, h6⟩ := abs_lt.1 (ht.trans_lt h4)
    have h7 : x₀ - 4 / n + 8 / n = x₀ + 4 / n := by ring
    refine ⟨x₀ + t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Circle.exp_add, hz₀, ← hzt]
  have hcard : S.card ≤
      {j | z j ∈ Circle.exp '' Ioo (x₀ - 4 / n) (x₀ - 4 / n + 8 / n)}.ncard := by
    rw [← ncard_coe_finset]
    exact ncard_le_ncard (fun j hj ↦ hsub j hj) (toFinite _)
  refine (Nat.cast_le.2 hcard).trans ?_
  have h := ncard_arc_le_mul (z := z) (L := 8 / n) (L' := 1 / n) (A := A) (N := 9)
    (by rw [Nat.cast_ofNat, mul_one_div]; gcongr; norm_num) hA (x₀ - 4 / n)
  simpa using h

/-- If every point lies in at most `A` of the discs `ball (z j) r`, all contained in `K`, then the
sum of the integrals over the discs is at most `A` times the integral over `K`. -/
private theorem sum_setIntegral_ball_le_mul {ι : Type u} [Fintype ι] (z : ι → ℂ) {r A : ℝ}
    {g : ℂ → ℝ} {K : Set ℂ} (hg0 : ∀ ζ, 0 ≤ g ζ) (hgK : IntegrableOn g K)
    (hsub : ∀ j, ball (z j) r ⊆ K) (hA : ∀ w, ({j | z j ∈ ball w r}.ncard : ℝ) ≤ A) :
    ∑ j, ∫ ζ in ball (z j) r, g ζ ≤ A * ∫ ζ in K, g ζ := by
  classical
  have h1 : ∀ j, ∫ ζ in ball (z j) r, g ζ = ∫ ζ in K, (ball (z j) r).indicator g ζ := by
    intro j
    rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right (hsub j)]
  have hint (j) : IntegrableOn ((ball (z j) r).indicator g) K :=
    hgK.indicator measurableSet_ball
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← integral_finsetSum _ fun j _ ↦ hint j,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint j) (hgK.const_mul _) fun ζ ↦ ?_
  simp only [indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hA ζ)) (hg0 ζ)
  rw [← ncard_coe_finset]
  simp [mem_ball, dist_comm]

/-- The integral of `|q| ^ p` over a thin annulus close to the unit circle, in polar coordinates. -/
private theorem setIntegral_annulus_norm_eval_rpow_le (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n)
    {q : ℂ[X]} (hq : q.natDegree ≤ n) {β a b : ℝ} (hβ0 : 0 ≤ β) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbn : b ≤ 1 + β / n) (hba : b - a ≤ 2 * β / n) :
    ∫ ζ in ball (0 : ℂ) b \ ball 0 a, ‖q.eval ζ‖ ^ p ≤ 2 * π * (1 + β) *
      (Real.exp (p * β) * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1) * (2 * β / n) := by
  set I := Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1
  have hI : 0 ≤ I :=
    Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set g : ℂ → ℝ := fun ζ ↦ ‖q.eval ζ‖ ^ p
  have hb1 : b ≤ 1 + β := hbn.trans (by gcongr; exact div_le_self hβ0 (by exact_mod_cast hn))
  have hgc : Continuous g := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le
  have hg0 : ∀ ζ, 0 ≤ g ζ := fun ζ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hgi (r : ℝ) : IntegrableOn g (ball 0 r) :=
    (hgc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have h1 : ∫ ζ in ball (0 : ℂ) b \ ball 0 a, g ζ =
      ∫ s in a..b, (2 * π * s) • Real.circleAverage g 0 s := by
    have : Continuous fun s ↦ Real.circleAverage g 0 s := by
      simp only [Real.circleAverage_def, smul_eq_mul]
      refine continuous_const.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ : ℝ ↦ g (circleMap 0 s θ)) ?_ _ _
      exact hgc.comp (by unfold circleMap; fun_prop)
    have hii (c d : ℝ) : IntervalIntegrable
        (fun s ↦ (2 * π * s) • Real.circleAverage g 0 s) volume c d :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [setIntegral_sdiff measurableSet_ball (hgi b) (ball_subset_ball hab),
      setIntegral_ball_eq_intervalIntegral_circleAverage 0 (ha0.trans hab) (hgi b),
      setIntegral_ball_eq_intervalIntegral_circleAverage 0 ha0 (hgi a),
      intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s ↦ (2 * π * s) • Real.circleAverage g 0 s)
    (C := 2 * π * (1 + β) * (Real.exp (p * β) * I)) fun s hs ↦ by
      rw [uIoc_of_le hab] at hs
      have hs0 : 0 ≤ s := ha0.trans hs.1.le
      have h3 : 0 ≤ Real.circleAverage g 0 s :=
        Real.circleAverage_nonneg_of_nonneg fun z _ ↦ hg0 z
      rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (by gcongr; exact hs.2.trans hb1)
        (circleAverage_norm_eval_rpow_le_exp_mul hp hn hq hβ0 hs0 (hs.2.trans hbn)) h3 (by
        positivity)
  rw [h1]
  refine (le_abs_self _).trans (h2.trans ?_)
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  gcongr

/-- **The Plancherel-Pólya inequality for polynomials, points near the circle**: if the points `z_j`
lie in the annulus `||z| - 1| ≤ γ / n` and every disc of radius `1 / n` contains at most `A` of
them, then `∑ |q(z_j)| ^ p ≤ C A n ‖q‖_p ^ p` for the polynomials of degree at most `n`, with `C`
depending only on `p` and `γ`. Here `‖q‖_p ^ p` is the mean over the unit circle. -/
theorem exists_sum_norm_eval_rpow_le_of_ncard_ball_le (hp : 0 < p) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type u} [Fintype ι] (z : ι → ℂ) (A : ℝ),
      (∀ j, |‖z j‖ - 1| ≤ γ / n) →
      (∀ w, ({j | z j ∈ ball w (1 / n)}.ncard : ℝ) ≤ A) →
      ∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j)‖ ^ p ≤
          C * A * n * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  classical
  set β := γ + 1 with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨4 * β * (1 + β) * Real.exp (p * β), by positivity, fun n hn ι _ z A hz hA q hq ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA 0)
  set I := Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1
  set g : ℂ → ℝ := fun ζ ↦ ‖q.eval ζ‖ ^ p
  have hgc : Continuous g := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le
  have hg0 : ∀ ζ, 0 ≤ g ζ := fun ζ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set a := max 0 (1 - β / n)
  set b := 1 + β / n with hb
  have ha0 : 0 ≤ a := le_max_left _ _
  have hab : a ≤ b := max_le (by positivity) (by rw [hb]; linarith [div_pos hβ0 hn0])
  have hba : b - a ≤ 2 * β / n := by
    have : 1 - β / n ≤ a := le_max_right _ _
    rw [hb, mul_div_assoc]; linarith
  have hgi (r : ℝ) : IntegrableOn g (ball 0 r) :=
    (hgc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  set K := ball (0 : ℂ) b \ ball 0 a
  have hgK : IntegrableOn g K := (hgi b).mono_set sdiff_subset
  have hsub (j) : ball (z j) (1 / n) ⊆ K := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have h1 := abs_lt.1 ((abs_norm_sub_norm_le ζ (z j)).trans_lt hζ)
    have h2 := abs_le.1 (hz j)
    have h3 : β / n = γ / n + 1 / n := by rw [hβ, add_div]
    refine ⟨by rw [mem_ball_zero_iff]; linarith [h1.2, h2.2], ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    exact max_le (norm_nonneg _) (by linarith [h1.1, h2.1])
  have hsum : ∑ j, ∫ ζ in ball (z j) (1 / n), g ζ ≤ A * ∫ ζ in K, g ζ :=
    sum_setIntegral_ball_le_mul (fun j ↦ (z j)) hg0 hgK hsub hA
  have hK : ∫ ζ in K, g ζ ≤ 2 * π * (1 + β) * (Real.exp (p * β) * I) * (2 * β / n) :=
    setIntegral_annulus_norm_eval_rpow_le hp hn hq hβ0.le ha0 hab le_rfl hba
  calc ∑ j, ‖q.eval (z j)‖ ^ p
      ≤ ∑ j, (n : ℝ) ^ 2 / π * ∫ ζ in ball (z j) (1 / n), g ζ := Finset.sum_le_sum fun j _ ↦
        norm_eval_rpow_le_integral_ball hp.le hn q _
    _ = (n : ℝ) ^ 2 / π * ∑ j, ∫ ζ in ball (z j) (1 / n), g ζ := by rw [Finset.mul_sum]
    _ ≤ (n : ℝ) ^ 2 / π *
        (A * (2 * π * (1 + β) * (Real.exp (p * β) * I) * (2 * β / n))) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hK hA0
    _ = 4 * β * (1 + β) * Real.exp (p * β) * A * n * I := by
        field_simp
        ring

/-- **The Plancherel-Pólya inequality for polynomials**: if every arc of length `1 / n` contains at
most `A` of the points `z_j`, then `∑ |q(z_j)| ^ p ≤ C A n ‖q‖_p ^ p` for the polynomials of degree
at most `n`, with `C` depending only on `p`. Here `‖q‖_p ^ p` is the mean over the unit circle. -/
theorem exists_sum_norm_eval_rpow_le_of_ncard_arc_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type u} [Fintype ι] (z : ι → Circle) (A : ℝ),
      (∀ x, ({j | z j ∈ Circle.exp '' Ioo x (x + 1 / n)}.ncard : ℝ) ≤ A) →
      ∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤
          C * A * n * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  classical
  obtain ⟨C, hC, h⟩ := exists_sum_norm_eval_rpow_le_of_ncard_ball_le.{u} hp le_rfl
  refine ⟨9 * C, by positivity, fun n hn ι _ z A hA q hq ↦ ?_⟩
  have h9 := h n hn (fun j ↦ (z j : ℂ)) (9 * A) (fun j ↦ by simp) (fun w ↦ by
    have e : {j | (z j : ℂ) ∈ ball w (1 / n)} =
        ↑(Finset.univ.filter fun j ↦ w ∈ ball (z j : ℂ) (1 / n)) := by
      ext j
      simp [mem_ball, dist_comm]
    rw [e, ncard_coe_finset]
    exact card_filter_le hn z hA w) q hq
  exact h9.trans_eq (by ring)

/-- The Plancherel-Pólya (upper Marcinkiewicz-Zygmund) inequality for separated points: if the
points `z_j` are at distance at least `δ / n` from each other, then
`∑ |q(z_j)| ^ p ≤ C (1 + δ⁻¹) n ‖q‖_p ^ p` for the polynomials of degree at most `n`. -/
theorem exists_sum_norm_eval_rpow_le_of_separated (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type u} [Fintype ι] (z : ι → Circle) (δ : ℝ),
      0 < δ → (Pairwise fun j k ↦ δ / n ≤ dist (z j) (z k)) → ∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤
          C * (δ⁻¹ + 1) * n * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_eval_rpow_le_of_ncard_arc_le.{u} hp
  refine ⟨C, hC, fun n hn ι _ z δ hδ hz q hq ↦ h n hn z _ (fun x ↦ ?_) q hq⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (ncard_arc_le_of_separated (div_pos hδ hn0) hz (by positivity) x).trans_eq ?_
  field_simp

/-- **Nikolskii's inequality**: `|q(w)| ^ p ≤ C (n + 1) ‖q‖_p ^ p` on the unit circle, for the
polynomials of degree at most `n`. -/
theorem exists_norm_eval_rpow_le_mul_circleAverage (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ^ p ≤
        C * (n + 1) * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  obtain ⟨C, -, h⟩ := exists_sum_norm_eval_rpow_le_of_ncard_arc_le.{0} hp
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun n q hq w ↦ ?_⟩
  have hI : 0 ≤ Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc := eq_C_of_natDegree_le_zero hq
    have h0 : Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 = ‖q.eval (w : ℂ)‖ ^ p := by
      rw [hc]
      simp only [eval_C]
      exact Real.circleAverage_const _ _ _
    rw [Nat.cast_zero, zero_add, mul_one]
    exact h0.symm.le.trans (le_mul_of_one_le_left hI (le_max_right _ _))
  · have h1 := h n hn (ι := Unit) (fun _ ↦ w) 1 (fun x ↦ by
      have : {_j : Unit | w ∈ Circle.exp '' Ioo x (x + 1 / n)}.ncard ≤ 1 :=
        (ncard_le_card _).trans_eq (by simp)
      exact_mod_cast this) q hq
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
      mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hI)
    exact mul_le_mul (le_max_left _ _) (by linarith) (Nat.cast_nonneg _)
      (le_max_of_le_right zero_le_one)

/-- **Nikolskii's inequality** between two exponents `p ≤ s`, for the polynomials of degree at most
`n`, with `C` depending only on `p`. For `1 ≤ p` Tau Ceti has such an inequality on the torus
(`TauCeti.UnitAddTorus.exists_eLpNorm_le_of_mFourierCoeff_eq_zero_of_lt_norm`). -/
theorem exists_circleAverage_norm_eval_rpow_le_rpow_mul (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ), p ≤ s → ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
      Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ s) 0 1 ≤
        (C * (n + 1) * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1) ^ (s / p - 1) *
          Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_norm_eval_rpow_le_mul_circleAverage hp
  refine ⟨C, hC, fun s hs n q hq ↦ ?_⟩
  set I := Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1
  have hci {t : ℝ} (ht : 0 ≤ t) : CircleIntegrable (fun z ↦ ‖q.eval z‖ ^ t) 0 1 :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ht).continuousOn.circleIntegrable'
  have hconst : (C * (n + 1) * I) ^ (s / p - 1) * I =
      Real.circleAverage (fun z ↦ (C * (n + 1) * I) ^ (s / p - 1) * ‖q.eval z‖ ^ p) 0 1 := by
    simp only [← smul_eq_mul (a := (C * (n + 1) * I) ^ (s / p - 1))]
    rw [Real.circleAverage_fun_smul]
  rw [hconst]
  refine Real.circleAverage_mono (hci (hp.le.trans hs)) ((hci hp.le).const_mul _) fun z hz ↦ ?_
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have h1 := h n q hq ⟨z, by simpa [Submonoid.unitSphere] using hz1⟩
  have he : ‖q.eval z‖ ^ s = (‖q.eval z‖ ^ p) ^ (s / p - 1) * ‖q.eval z‖ ^ p := by
    rcases (norm_nonneg (q.eval z)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans_le hs).ne', mul_zero]
    · rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]
      congr 1
      field_simp
      ring
  rw [he]
  gcongr
  rw [sub_nonneg, one_le_div hp]
  exact hs

/-- The `L^p` norm on the circle of a nonzero polynomial is positive. -/
theorem circleAverage_norm_eval_rpow_pos (hp : 0 < p) {q : ℂ[X]} (hq : q ≠ 0) :
    0 < Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  refine lt_of_le_of_ne (Real.circleAverage_nonneg_of_nonneg fun z _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) fun h ↦ hq ?_
  obtain ⟨C, -, hC⟩ := exists_norm_eval_rpow_le_mul_circleAverage hp
  refine q.eq_zero_of_infinite_isRoot (Set.Infinite.mono (s := sphere (0 : ℂ) 1) (fun w hw ↦ ?_) ?_)
  · have h1 := hC _ q le_rfl ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
    rw [← h, mul_zero] at h1
    have h2 := (Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1
      (h1.antisymm (Real.rpow_nonneg (norm_nonneg _) _))
    exact norm_eq_zero.1 h2.1
  · exact (NormedSpace.sphere_nonempty (E := ℂ) (x := 0) (r := 1)).2 zero_le_one |>.elim
      fun _ _ ↦ (isPreconnected_sphere (by simp) (0 : ℂ) 1).infinite_of_nontrivial
        ⟨1, by simp, -1, by simp, by norm_num⟩

/-- The test polynomial of the converse inequality: degree at most `n`, mean of `|q| ^ p` of
order `1 / n`, and bounded below on a given arc of length `1 / n`. -/
private theorem exists_testPolynomial (hp : 0 < p) {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hmp : 1 ≤ m * p) (x : ℝ) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 ≤ 2 * m / n ∧
      ∀ z ∈ Circle.exp '' Ioo x (x + 1 / n), (1 / 4 : ℝ) ^ (m * p) ≤ ‖q.eval (z : ℂ)‖ ^ p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨a, hadeg, -, -, halow, haint⟩ := exists_localizer (n / m)
  set w := Circle.exp (x + 1 / (2 * n))
  set q : ℂ[X] := (a ^ m).comp (C ((w⁻¹ : Circle) : ℂ) * X) with hqdef
  have hpow (y : ℂ) : ‖y ^ m‖ ^ p = ‖y‖ ^ (m * p) := by
    rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have hqeval : ∀ y : ℂ, ‖q.eval y‖ ^ p = ‖a.eval (((w⁻¹ : Circle) : ℂ) * y)‖ ^ (m * p) := by
    intro y
    rw [← hpow]
    simp [hqdef]
  have hqdeg : q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans ?_)
    rw [mul_one]
    exact (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hadeg)).trans (Nat.mul_div_le _ _)
  have hqI : Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 =
      Real.circleAverage (fun z ↦ ‖a.eval z‖ ^ (m * p)) 0 1 := by
    simp only [hqeval]
    exact circleAverage_comp_circle_mul (fun z ↦ ‖a.eval z‖ ^ (m * p)) w⁻¹
  have hK : 2 / (((n / m : ℕ) : ℝ) + 1) ≤ 2 * m / n := by
    have h5 : (n : ℝ) ≤ m * ((n / m : ℕ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hm1).le
    rw [div_le_div_iff₀ (by positivity) hn0]
    linarith
  refine ⟨q, hqdeg, hqI.trans_le ((haint _ hmp).trans hK), fun z ⟨t, ht, htz⟩ ↦ ?_⟩
  have h1 : ((w⁻¹ : Circle) : ℂ) * z = Circle.exp (t - (x + 1 / (2 * n))) := by
    rw [← htz, ← Circle.coe_mul, Circle.exp_sub, div_eq_inv_mul]
  rw [hqeval, h1]
  refine Real.rpow_le_rpow (by norm_num) (halow _ ?_) (by positivity)
  have h2 : |t - (x + 1 / (2 * n))| ≤ 1 / (2 * n) := by
    have h3 : (1 : ℝ) / n = 1 / (2 * n) + 1 / (2 * n) := by
      field_simp
      ring
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hdiv : ((n / m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
  refine (mul_le_mul h2 hdiv (Nat.cast_nonneg _) (by positivity)).trans ?_
  have h4 : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
  rw [h4]
  norm_num

/-- The converse of the Plancherel-Pólya inequality, `0 < p`: if `∑ |q(z_j)| ^ p ≤ B ‖q‖_p ^ p`
for the polynomials of degree at most `n`, then every arc of length `1 / n` contains at most
`C B / n` points. -/
theorem exists_ncard_arc_le_of_sum_norm_eval_rpow_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type u} [Fintype ι] (z : ι → Circle) (B : ℝ),
      (∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤ B * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1) →
      ∀ x, ({j | z j ∈ Circle.exp '' Ioo x (x + 1 / n)}.ncard : ℝ) ≤ C * B / n := by
  classical
  -- the localizing polynomial is raised to a power `m ≥ 1 / p`
  set m := ⌈1 / p⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (by positivity)
  have : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmp : 1 ≤ m * p := by
    have := Nat.le_ceil (1 / p)
    rwa [div_le_iff₀ hp] at this
  refine ⟨4 ^ (m * p) * (2 * m), by positivity, fun n hn ι _ z B hB x ↦ ?_⟩
  have hB0 : 0 ≤ B := by
    have h := hB 1 (by simp)
    simp only [eval_one, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    rw [Real.circleAverage_const, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  obtain ⟨q, hqdeg, hqI, hlow⟩ := exists_testPolynomial hp hn hm1 hmp x
  set S := Finset.univ.filter fun j ↦ z j ∈ Circle.exp '' Ioo x (x + 1 / n)
  have hScard : {j | z j ∈ Circle.exp '' Ioo x (x + 1 / n)}.ncard = S.card := by
    rw [← ncard_coe_finset]
    simp [S]
  have h1 : (S.card : ℝ) * (1 / 4) ^ (m * p) ≤ B * (2 * m / n) := by
    calc (S.card : ℝ) * (1 / 4) ^ (m * p) = ∑ _j ∈ S, (1 / 4 : ℝ) ^ (m * p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, ‖q.eval (z j : ℂ)‖ ^ p :=
          Finset.sum_le_sum fun j hj ↦ hlow _ (Finset.mem_filter.1 hj).2
      _ ≤ ∑ j, ‖q.eval (z j : ℂ)‖ ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ B * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := hB q hqdeg
      _ ≤ B * (2 * m / n) := mul_le_mul_of_nonneg_left hqI hB0
  rw [one_div, Real.inv_rpow (by norm_num), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at h1
  rw [hScard]
  exact h1.trans_eq (by ring)

end AnalysisToolkit
