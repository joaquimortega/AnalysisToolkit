/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.PseudoHyperbolic
public import TauCeti.Analysis.Complex.Conformal.Poincare.Ball

/-!
# Hyperbolic discs

The hyperbolic distance is `TauCeti.hyperbolicDist z w = artanh (pseudoHyperbolicExpr z w)`
(metric `|dz| / (1 - |z|²)`). Its triangle inequality, its invariance and the description of the
hyperbolic discs as Euclidean discs (`TauCeti.sep_ball_hyperbolicDist_lt_eq_ball`) are in Tau Ceti.

## Main results

* `tanh` of the distance, invariance under `discInvolution`, radial distances, continuity;
* for `0 < r ≤ 1` the hyperbolic disc of radius `r` around `a` lies between the Euclidean discs of
  radii `r (1 - |a|) / 10` and `18 r (1 - |a|)`;
* `|1 - z̄ w|` changes at most by the factor `e^{2s}` when `w` moves a hyperbolic distance `s`.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/{Hyperbolic, HyperbolicExtra}.lean` of MR1949832
(same author, Apache-2.0). `tanh_hyperbolicDist` is also in
`TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm`, which the package store does not have
compiled.
-/

public section

open Metric Set Complex
open scoped ComplexConjugate Topology

namespace AnalysisToolkit

open TauCeti (pseudoHyperbolicExpr hyperbolicDist)

variable {a z w : ℂ} {r s t : ℝ}

/-- `tanh` of the hyperbolic distance is the pseudohyperbolic distance. -/
theorem tanh_hyperbolicDist (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.tanh (hyperbolicDist z w) = pseudoHyperbolicExpr z w := by
  rw [TauCeti.hyperbolicDist_def,
    Real.tanh_artanh (TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hz hw)]

/-- The hyperbolic distance is invariant under `discInvolution a`. -/
theorem hyperbolicDist_discInvolution (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hyperbolicDist (discInvolution a z) (discInvolution a w) = hyperbolicDist z w := by
  simp only [TauCeti.hyperbolicDist_def, pseudoHyperbolicExpr_discInvolution ha hz hw]

private theorem artanh_sub {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.artanh t - Real.artanh s = Real.artanh ((t - s) / (1 - s * t)) := by
  have h : Real.tanh (Real.artanh t - Real.artanh s) = (t - s) / (1 - s * t) := by
    have hc := (Real.cosh_pos (Real.artanh t)).ne'
    have hc' := (Real.cosh_pos (Real.artanh s)).ne'
    conv_rhs => rw [← Real.tanh_artanh hs, ← Real.tanh_artanh ht]
    simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_sub, Real.cosh_sub]
    field_simp
  rw [← h, Real.artanh_tanh]

/-- Hyperbolic distances add up along a radius: `β(s u, t u) = artanh t - artanh s` for `|u| = 1`
and `0 ≤ s ≤ t < 1`. Tau Ceti has the general form,
`TauCeti.hyperbolicDist_mul_ofReal_of_norm_eq_one`
(`TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic`), which is not compiled in the package
store. -/
theorem hyperbolicDist_radial (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    hyperbolicDist (s * u) (t * u) = Real.artanh t - Real.artanh s := by
  have hs1 : s < 1 := hst.trans_lt ht
  have hst1 : 0 < 1 - s * t := by nlinarith
  have hρ : pseudoHyperbolicExpr (s * u) (t * u) = (t - s) / (1 - s * t) := by
    have e1 : (s : ℂ) * u - t * u = ((s - t : ℝ) : ℂ) * u := by push_cast; ring
    have e2 : 1 - conj ((t : ℂ) * u) * (s * u) = ((1 - s * t : ℝ) : ℂ) := by
      have huu : conj u * u = 1 := by rw [Complex.conj_mul', hu]; simp
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination (-(s : ℂ) * t) * huu
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, e1, e2, norm_mul, hu, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), abs_of_pos hst1, neg_sub]
  rw [TauCeti.hyperbolicDist_def, hρ,
    artanh_sub ⟨by linarith, hs1⟩ ⟨by linarith, ht⟩]

/-- The hyperbolic distance is continuous on the product of the disc with itself. -/
theorem continuousOn_hyperbolicDist :
    ContinuousOn (fun p : ℂ × ℂ ↦ hyperbolicDist p.1 p.2)
      (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
  have h : ContinuousOn Real.artanh (Ioo (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (1 + x) / (1 - x)) (Ioo (-1 : ℝ) 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (sub_pos.2 hx.2).ne'
    exact h1.sqrt.log fun x hx ↦
      (Real.sqrt_pos.2 (div_pos (by linarith [hx.1]) (sub_pos.2 hx.2))).ne'
  exact (h.comp TauCeti.continuousOn_pseudoHyperbolicExpr fun p hp ↦
    TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one (mem_ball_zero_iff.1 hp.1)
      (mem_ball_zero_iff.1 hp.2)).congr fun _ _ ↦ TauCeti.hyperbolicDist_def _ _

/-! ## Euclidean size of hyperbolic discs -/

private theorem tanh_eq_exp (r : ℝ) :
    Real.tanh r = (Real.exp (2 * r) - 1) / (Real.exp (2 * r) + 1) := by
  have h1 : Real.exp (2 * r) = Real.exp r * Real.exp r := by
    rw [← Real.exp_add, two_mul]
  have h2 : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have := Real.exp_pos r
  rw [Real.tanh_eq, h1, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * Real.exp r) * h2

private theorem exp_two_mul_lt_nine (hr : r ≤ 1) : Real.exp (2 * r) < 9 := by
  have h : Real.exp (2 * r) ≤ Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

private theorem div_five_le_tanh (hr₀ : 0 ≤ r) (hr : r ≤ 1) : r / 5 ≤ Real.tanh r := by
  have h9 := exp_two_mul_lt_nine hr
  have h1 := Real.add_one_le_exp (2 * r)
  rw [tanh_eq_exp, le_div_iff₀ (by positivity)]
  nlinarith

private theorem tanh_div_one_sub_tanh_le (hr₀ : 0 ≤ r) (hr : r ≤ 1) :
    Real.tanh r / (1 - Real.tanh r) ≤ 9 * r := by
  have h9 := exp_two_mul_lt_nine hr
  have hE : Real.exp (2 * r) - 1 ≤ 2 * r * Real.exp (2 * r) := by
    have h := Real.add_one_le_exp (-(2 * r))
    have hm : Real.exp (-(2 * r)) * Real.exp (2 * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (2 * r)]
  have h2 : Real.tanh r / (1 - Real.tanh r) = (Real.exp (2 * r) - 1) / 2 := by
    have h1 : 1 - Real.tanh r = 2 / (Real.exp (2 * r) + 1) := by
      rw [tanh_eq_exp]
      field_simp
      ring
    rw [h1, tanh_eq_exp]
    field_simp
  rw [h2]
  nlinarith

/-- For `r ≤ 1`, the hyperbolic disc of radius `r` around `a` is contained in the Euclidean
disc of radius `18 r (1 - |a|)`. -/
theorem setOf_hyperbolicDist_lt_subset_ball (ha : ‖a‖ < 1) (hr : r ≤ 1) :
    {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w a < r} ⊆ ball a (18 * r * (1 - ‖a‖)) := by
  rcases lt_or_ge r 0 with hr₀ | hr₀
  · exact fun w hw ↦ absurd (hw.2.trans hr₀) (TauCeti.hyperbolicDist_nonneg _ _).not_gt
  rintro w ⟨hw, h⟩
  have h' := (TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh
    ha (mem_ball_zero_iff.1 hw)).1 h
  refine ball_subset_ball ?_ (setOf_pseudoHyperbolicExpr_lt_subset_ball ha
    (Real.tanh_lt_one r) ⟨hw, h'⟩)
  have := norm_nonneg a
  have h1 : 0 < 1 - ‖a‖ := sub_pos.2 ha
  calc Real.tanh r * (1 - ‖a‖ ^ 2) / (1 - Real.tanh r)
      = Real.tanh r / (1 - Real.tanh r) * ((1 + ‖a‖) * (1 - ‖a‖)) := by ring
    _ ≤ 9 * r * (2 * (1 - ‖a‖)) :=
        mul_le_mul (tanh_div_one_sub_tanh_le hr₀ hr)
          (mul_le_mul_of_nonneg_right (by linarith) h1.le) (by positivity) (by positivity)
    _ = 18 * r * (1 - ‖a‖) := by ring

/-- For `r ≤ 1`, the hyperbolic disc of radius `r` around `a` contains the Euclidean disc of
radius `r (1 - |a|) / 10`. -/
theorem ball_subset_setOf_hyperbolicDist_lt (ha : ‖a‖ < 1) (hr : r ≤ 1) :
    ball a (r * (1 - ‖a‖) / 10) ⊆ {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w a < r} := by
  rcases le_or_gt r 0 with hr₀' | hr₀'
  · rw [ball_eq_empty.2 (by nlinarith [sub_pos.2 ha])]
    exact empty_subset _
  have hr₀ := hr₀'.le
  have h5 := div_five_le_tanh hr₀ hr
  have h0 := norm_nonneg a
  intro w hw
  have h1 : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by nlinarith
  have h2 : r * (1 - ‖a‖) / 10 ≤ Real.tanh r * (1 - ‖a‖ ^ 2) / 2 := by
    calc r * (1 - ‖a‖) / 10 = r / 5 * (1 - ‖a‖) / 2 := by ring
      _ ≤ Real.tanh r * (1 - ‖a‖ ^ 2) / 2 := by
          gcongr
          linarith
  have h3 := ball_subset_setOf_pseudoHyperbolicExpr_lt ha (Real.tanh_lt_one r).le
    (ball_subset_ball h2 hw)
  exact ⟨h3.1, (TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh
    ha (mem_ball_zero_iff.1 h3.1)).2 h3.2⟩

/-- **Comparability of `|1 - z̄ w|`**: for `z` in the closed disc, moving `w` a hyperbolic distance
at most `s` changes `|1 - z̄ w|` at most by the factor `e^{2s}`. -/
theorem norm_one_sub_conj_mul_le_exp_of_hyperbolicDist_le (hz : ‖z‖ ≤ 1) (ha : ‖a‖ < 1)
    (hw : ‖w‖ < 1) (h : hyperbolicDist w a ≤ s) :
    ‖1 - conj z * w‖ ≤ Real.exp (2 * s) * ‖1 - conj z * a‖ := by
  have e : (1 + Real.tanh s) / (1 - Real.tanh s) = Real.exp (2 * s) := by
    rw [tanh_eq_exp]
    field_simp
    ring
  rw [← e]
  exact norm_one_sub_conj_mul_le_of_pseudoHyperbolicExpr_le hz ha hw (Real.tanh_lt_one s)
    ((TauCeti.hyperbolicDist_le_iff_pseudoHyperbolicExpr_le_tanh ha hw).1 h)

end AnalysisToolkit
