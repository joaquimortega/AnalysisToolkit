/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry

/-!
# The involutive Möbius maps of the disc and pseudohyperbolic discs

The pseudohyperbolic distance is `TauCeti.pseudoHyperbolicExpr z w = |(z - w) / (1 - w̄ z)|`; it is
symmetric, satisfies the strong triangle inequality and is invariant under the disc automorphisms
(all in Tau Ceti). This file adds what Tau Ceti does not have.

## Main definitions

* `AnalysisToolkit.discInvolution a z = (a - z) / (1 - ā z)`: the automorphism of the disc that
  exchanges `0` and `a`. It is the opposite of Tau Ceti's Möbius factor `(z - a) / (1 - ā z)`.

## Main results

* the algebra and the derivative of `discInvolution`, and the invariance of the pseudohyperbolic
  distance under it;
* a pseudohyperbolic disc of radius `t < 1` around `a` contains the Euclidean disc of radius
  `t (1 - |a|²) / 2` and is contained in the one of radius `t (1 - |a|²) / (1 - t)`;
* `1 - |z|²` and `|1 - z̄ w|` are essentially constant for `w` in a pseudohyperbolic disc.

The description of a pseudohyperbolic disc as a Euclidean disc with explicit centre and radius is
`TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball` (and `…_le_eq_closedBall`).

**Provenance.**
`OrtegaCerdaMultipliers/Foundations/{DiscGeometry, Hyperbolic, HyperbolicExtra}.lean` of MR1949832
(first `BerndtssonOrtegaCerda/Disc/Geometry.lean` of MR1340337) and
`HarmonicMeasureDensities/Disc.lean` of MR2086705 (same author, Apache-2.0). The sources' `mobius`
and `mob` are `discInvolution`; their `pseudoHyp` and `rho` are `TauCeti.pseudoHyperbolicExpr`.
-/

@[expose] public noncomputable section

open Metric Set Complex
open scoped ComplexConjugate Topology

namespace AnalysisToolkit

open TauCeti (pseudoHyperbolicExpr)

variable {a z w : ℂ} {t : ℝ}

/-! ## The involutions -/

/-- The automorphism `z ↦ (a - z) / (1 - ā z)` of the unit disc, `|a| < 1`: an involution which
exchanges `0` and `a`. It is `-TauCeti.unitDiscMoebius a`. -/
def discInvolution (a z : ℂ) : ℂ :=
  (a - z) / (1 - conj a * z)

/-- `discInvolution a` is the opposite of the Möbius factor `(z - a) / (1 - ā z)` of Tau Ceti. -/
theorem discInvolution_eq_neg (a z : ℂ) :
    discInvolution a z = -((z - a) / (1 - conj a * z)) := by
  rw [discInvolution, ← neg_div, neg_sub]

/-- On the bundled unit disc, `discInvolution a` is `-TauCeti.unitDiscMoebius a`. -/
theorem discInvolution_coe (a z : Complex.UnitDisc) :
    discInvolution a z = -(TauCeti.unitDiscMoebius a z : ℂ) := by
  rw [discInvolution_eq_neg, TauCeti.coe_unitDiscMoebius]

/-- `discInvolution a` sends `a` to `0`. -/
@[simp]
theorem discInvolution_self (a : ℂ) : discInvolution a a = 0 := by
  simp [discInvolution]

/-- `discInvolution a` sends `0` to `a`. -/
@[simp]
theorem discInvolution_zero_right (a : ℂ) : discInvolution a 0 = a := by
  simp [discInvolution]

/-- `discInvolution 0` is `z ↦ -z`. -/
@[simp]
theorem discInvolution_zero_left (z : ℂ) : discInvolution 0 z = -z := by
  simp [discInvolution]

/-- `|discInvolution a z|` is the pseudohyperbolic distance from `z` to `a`. -/
theorem norm_discInvolution (a z : ℂ) : ‖discInvolution a z‖ = pseudoHyperbolicExpr z a := by
  rw [discInvolution_eq_neg, norm_neg, TauCeti.pseudoHyperbolicExpr_def]

/-- `discInvolution a` maps the unit disc into itself. -/
theorem mapsTo_discInvolution (ha : ‖a‖ < 1) :
    MapsTo (discInvolution a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_discInvolution]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (mem_ball_zero_iff.1 hz) ha

/-- `discInvolution a` is an involution of the closed disc. -/
theorem discInvolution_discInvolution (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    discInvolution a (discInvolution a z) = z := by
  have h := TauCeti.unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha)
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha)
  rwa [← neg_neg ((z - a) / _), ← discInvolution_eq_neg, mul_neg, ← sub_eq_add_neg,
    neg_add_eq_sub] at h

/-- `discInvolution a` is a bijection of the unit disc. -/
theorem bijOn_discInvolution (ha : ‖a‖ < 1) :
    BijOn (discInvolution a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  have h : LeftInvOn (discInvolution a) (discInvolution a) (ball (0 : ℂ) 1) := fun _ hz ↦
    discInvolution_discInvolution ha (mem_ball_zero_iff.1 hz).le
  InvOn.bijOn ⟨h, h⟩ (mapsTo_discInvolution ha) (mapsTo_discInvolution ha)

/-- `1 - |discInvolution a z|² = (1 - |a|²) (1 - |z|²) / |1 - ā z|²`. -/
theorem one_sub_norm_sq_discInvolution (h : 1 - conj a * z ≠ 0) :
    1 - ‖discInvolution a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  rw [norm_discInvolution, TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero h, mul_comm]

/-- The derivative of `discInvolution a` where its denominator does not vanish. -/
theorem hasDerivAt_discInvolution (h : 1 - conj a * z ≠ 0) :
    HasDerivAt (discInvolution a) (-(1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
  have h' := (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z h).neg
  rw [← neg_div] at h'
  exact h'.congr_of_eventuallyEq (.of_forall (discInvolution_eq_neg a))

/-- `discInvolution a` is holomorphic in the unit disc. -/
theorem differentiableOn_discInvolution (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (discInvolution a) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_discInvolution (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.1 hz).le ha)).differentiableAt.differentiableWithinAt

/-- `|φ'(z)| = (1 - |φ z|²) / (1 - |z|²)` for `φ = discInvolution a`. -/
theorem norm_deriv_discInvolution (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖deriv (discInvolution a) z‖ = (1 - ‖discInvolution a z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha
  have h1 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz).ne'
  rw [(hasDerivAt_discInvolution h).deriv, one_sub_norm_sq_discInvolution h, norm_div, norm_neg,
    norm_pow, TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha.le]
  field_simp

/-- The pseudohyperbolic distance is invariant under `discInvolution a`. -/
theorem pseudoHyperbolicExpr_discInvolution (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoHyperbolicExpr (discInvolution a z) (discInvolution a w) =
      pseudoHyperbolicExpr z w := by
  rw [discInvolution_eq_neg, discInvolution_eq_neg, ← neg_one_mul, ← neg_one_mul (_ / _),
    TauCeti.pseudoHyperbolicExpr_const_mul (by simp),
    TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one ha
      (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 hw)]

/-- The pseudohyperbolic disc of radius `t ≤ 1` around `a` is the image under `discInvolution a` of
the disc of radius `t` around `0`. -/
theorem image_discInvolution_ball_zero (ha : ‖a‖ < 1) (ht : t ≤ 1) :
    discInvolution a '' ball 0 t = {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < t} := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ < 1 := (mem_ball_zero_iff.1 hv).trans_le ht
    refine ⟨mapsTo_discInvolution ha (mem_ball_zero_iff.2 hv1), ?_⟩
    rw [← norm_discInvolution, discInvolution_discInvolution ha hv1.le]
    exact mem_ball_zero_iff.1 hv
  · rintro ⟨hw, h⟩
    refine ⟨discInvolution a w, ?_, discInvolution_discInvolution ha (mem_ball_zero_iff.1 hw).le⟩
    rwa [mem_ball_zero_iff, norm_discInvolution]

/-! ## Pseudohyperbolic discs -/

/-- A point at pseudohyperbolic distance at most `t < 1` from `a` is at Euclidean distance at most
`t (1 - |a|²) / (1 - t)` from `a`. -/
theorem norm_sub_le_of_pseudoHyperbolicExpr_le (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) (ht : t < 1)
    (h : pseudoHyperbolicExpr w a ≤ t) : ‖w - a‖ ≤ t * (1 - ‖a‖ ^ 2) / (1 - t) := by
  set v := discInvolution a w with hv
  have hvt : ‖v‖ ≤ t := by rwa [hv, norm_discInvolution]
  have hv1 : ‖v‖ < 1 := hvt.trans_lt ht
  have hD := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv1.le ha
  have e : w - a = -(v * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - conj a * v) := by
    conv_lhs => rw [← discInvolution_discInvolution ha hw.le, ← hv]
    rw [discInvolution, div_sub' hD, ← TauCeti.one_sub_mul_conj_eq_ofReal]
    ring
  have hD' : 1 - t ≤ ‖1 - conj a * v‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (conj a * v)
    rw [norm_one, norm_mul, norm_conj] at h1
    linarith [mul_le_of_le_one_left (norm_nonneg v) ha.le]
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  rw [e, norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hA.le]
  exact div_le_div₀ (mul_nonneg ((norm_nonneg v).trans hvt) hA.le)
    (mul_le_mul_of_nonneg_right hvt hA.le) (sub_pos.2 ht) hD'

/-- The pseudohyperbolic disc of radius `t < 1` around `a` is contained in the Euclidean disc of
radius `t (1 - |a|²) / (1 - t)`. -/
theorem setOf_pseudoHyperbolicExpr_lt_subset_ball (ha : ‖a‖ < 1) (ht : t < 1) :
    {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < t} ⊆
      ball a (t * (1 - ‖a‖ ^ 2) / (1 - t)) := by
  rintro w ⟨hw, h⟩
  have hρ := TauCeti.pseudoHyperbolicExpr_nonneg w a
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  rw [mem_ball, dist_eq_norm]
  refine (norm_sub_le_of_pseudoHyperbolicExpr_le ha (mem_ball_zero_iff.1 hw) (h.trans ht)
    le_rfl).trans_lt ?_
  exact div_lt_div₀ (mul_lt_mul_of_pos_right h hA) (by linarith)
    (mul_nonneg (hρ.trans h.le) hA.le) (sub_pos.2 ht)

/-- The pseudohyperbolic disc of radius `t ≤ 1` around `a` contains the Euclidean disc of radius
`t (1 - |a|²) / 2`. -/
theorem ball_subset_setOf_pseudoHyperbolicExpr_lt (ha : ‖a‖ < 1) (ht : t ≤ 1) :
    ball a (t * (1 - ‖a‖ ^ 2) / 2) ⊆
      {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < t} := by
  rcases le_or_gt t 0 with ht₀ | ht₀
  · rw [ball_eq_empty.2 (by nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha])]
    exact empty_subset _
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hwa : ‖w‖ ≤ ‖a‖ + ‖w - a‖ := norm_le_norm_add_norm_sub' w a
  have h0 := norm_nonneg a
  have hd := norm_nonneg (w - a)
  have htA : t * (1 - ‖a‖ ^ 2) ≤ 1 - ‖a‖ ^ 2 := mul_le_of_le_one_left hA.le ht
  have hw1 : ‖w‖ < 1 := by nlinarith
  refine ⟨mem_ball_zero_iff.2 hw1, ?_⟩
  have hD : 1 - ‖a‖ ^ 2 - ‖a‖ * ‖w - a‖ ≤ ‖1 - conj a * w‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (conj a * w)
    rw [norm_one, norm_mul, norm_conj] at h1
    nlinarith [mul_le_mul_of_nonneg_left hwa h0]
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_lt_iff₀
    (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw1.le ha)]
  have htd : t * ‖a‖ * ‖w - a‖ ≤ ‖w - a‖ :=
    mul_le_of_le_one_left hd ((mul_le_of_le_one_left h0 ht).trans ha.le)
  nlinarith [mul_le_mul_of_nonneg_left hD ht₀.le]

/-- **Comparability of `1 - |z|²`**, lower bound: `1 - |w|² ≥ (1 - t) / (1 + t) * (1 - |a|²)` if
the pseudohyperbolic distance from `w` to `a` is at most `t`. -/
theorem mul_one_sub_norm_sq_le_of_pseudoHyperbolicExpr_le (ha : ‖a‖ < 1) (hw : ‖w‖ < 1)
    (h : pseudoHyperbolicExpr w a ≤ t) :
    (1 - t) / (1 + t) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖w‖ ^ 2 := by
  set v := discInvolution a w with hv
  have hvt : ‖v‖ ≤ t := by rwa [hv, norm_discInvolution]
  have hv1 : ‖v‖ < 1 := by
    rw [hv, norm_discInvolution]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw ha
  have hD := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv1.le ha
  have hDle : ‖1 - conj a * v‖ ≤ 1 + ‖v‖ := by
    have h1 := norm_sub_le (1 : ℂ) (conj a * v)
    rw [norm_one, norm_mul, norm_conj] at h1
    linarith [mul_le_of_le_one_left (norm_nonneg v) ha.le]
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have h0 := norm_nonneg v
  have : 0 ≤ t := h0.trans hvt
  have e : 1 - ‖w‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 - conj a * v‖ ^ 2 := by
    rw [← one_sub_norm_sq_discInvolution hD, hv, discInvolution_discInvolution ha hw.le]
  have key : (1 - t) / (1 + t) ≤ (1 - ‖v‖ ^ 2) / ‖1 - conj a * v‖ ^ 2 :=
    calc (1 - t) / (1 + t) ≤ (1 - ‖v‖) / (1 + ‖v‖) :=
          div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
      _ = (1 - ‖v‖ ^ 2) / (1 + ‖v‖) ^ 2 := by
          field_simp
          ring
      _ ≤ (1 - ‖v‖ ^ 2) / ‖1 - conj a * v‖ ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (pow_pos (norm_pos_iff.2 hD) 2)
            (pow_le_pow_left₀ (norm_nonneg _) hDle 2)
  rw [e, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left key hA.le

/-- **Comparability of `1 - |z|²`**, upper bound: `1 - |w|² ≤ (1 + t) / (1 - t) * (1 - |a|²)` if
the pseudohyperbolic distance from `w` to `a` is at most `t < 1`. -/
theorem one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le (ha : ‖a‖ < 1) (hw : ‖w‖ < 1)
    (ht : t < 1) (h : pseudoHyperbolicExpr w a ≤ t) :
    1 - ‖w‖ ^ 2 ≤ (1 + t) / (1 - t) * (1 - ‖a‖ ^ 2) := by
  have h' := mul_one_sub_norm_sq_le_of_pseudoHyperbolicExpr_le hw ha
    (TauCeti.pseudoHyperbolicExpr_comm a w ▸ h)
  have ht0 : 0 ≤ t := (TauCeti.pseudoHyperbolicExpr_nonneg w a).trans h
  have h1 : 0 < 1 - t := sub_pos.2 ht
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

/-- **Comparability of `|1 - z̄ w|`** in the second variable, for `z` in the closed disc: moving `w`
by at most `t < 1` in the pseudohyperbolic distance changes it at most by the factor
`(1 + t) / (1 - t)`. -/
theorem norm_one_sub_conj_mul_le_of_pseudoHyperbolicExpr_le (hz : ‖z‖ ≤ 1) (ha : ‖a‖ < 1)
    (hw : ‖w‖ < 1) (ht : t < 1) (h : pseudoHyperbolicExpr w a ≤ t) :
    ‖1 - conj z * w‖ ≤ (1 + t) / (1 - t) * ‖1 - conj z * a‖ := by
  have ht0 : 0 ≤ t := (TauCeti.pseudoHyperbolicExpr_nonneg w a).trans h
  have : 0 < 1 - t := sub_pos.2 ht
  have hD : 1 - ‖a‖ ≤ ‖1 - conj z * a‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (conj z * a)
    rw [norm_one, norm_mul, norm_conj] at h2
    linarith [mul_le_of_le_one_left (norm_nonneg a) hz]
  have hA : 1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - conj z * a‖ := by nlinarith [norm_nonneg a]
  have htri : ‖1 - conj z * w‖ ≤ ‖1 - conj z * a‖ + ‖w - a‖ := by
    calc ‖1 - conj z * w‖ = ‖(1 - conj z * a) - conj z * (w - a)‖ := by ring_nf
      _ ≤ ‖1 - conj z * a‖ + ‖conj z * (w - a)‖ := norm_sub_le _ _
      _ ≤ ‖1 - conj z * a‖ + ‖w - a‖ := by
        rw [norm_mul, norm_conj]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) hz
  calc ‖1 - conj z * w‖ ≤ ‖1 - conj z * a‖ + t * (1 - ‖a‖ ^ 2) / (1 - t) :=
        htri.trans (add_le_add_right (norm_sub_le_of_pseudoHyperbolicExpr_le ha hw ht h) _)
    _ ≤ ‖1 - conj z * a‖ + t * (2 * ‖1 - conj z * a‖) / (1 - t) := by gcongr
    _ = (1 + t) / (1 - t) * ‖1 - conj z * a‖ := by
        field_simp
        ring

end AnalysisToolkit
