/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.LocallyDoubling

/-!
# The radius `ρ(x)` of the ball of mass one

## Main definitions and results

* `massRadius μ x = inf {r > 0 | 1 ≤ μ (ball x r)}` (open balls; `0` if no ball has mass `≥ 1`).

For every measure:

* `measure_ball_massRadius_le_one`, `one_le_measure_closedBall_massRadius`: the value `1` is
  attained, `μ(B(x,ρ)) ≤ 1 ≤ μ(B̄(x,ρ))`;
* `lipschitzWith_massRadius`: `ρ` is `1`-Lipschitz;
* `massRadius_comap`: `ρ` for a measure pulled back by an isometry (the line in `ℂ`).

For locally doubling measures in a space with `BallGeometry`:

* `massRadius_pos`, `measure_ball_massRadius`: `ρ > 0` and `μ(B(x,ρ(x))) = 1`;
* `exists_measure_ball_bounds_massRadius`: `μ(B(x,r))` between two powers of `r/ρ(x)`;
* `exists_massRadius_le_mul`: `ρ(x) ≍ ρ(y)` if `dist x y ≤ K max(ρ(x), ρ(y))`;
* `exists_massRadius_div_dist_le`: `ρ(y)/d ≤ A (ρ(x)/d)^α` with `d = dist x y ≥ ρ(x)`;
* `exists_massRadius_le_mul_massRadius_smul`: multiplying `μ` by a constant keeps the size of `ρ`.

The constants of the `exists_…` statements depend only on the doubling constant and on the listed
parameters, not on the measure.

**Provenance.** `OrtegaCerdaMultipliers/{Defs, Doubling/Abstract, Doubling/Quant}.lean` of
MR1949832 and `MarcoMassanedaOrtega/Doubling/Basic.lean` of MR2006561 (same author, Apache-2.0).
`OC.massRadius` and `MMO.massRadius` are the case `X = ℂ`; `OC.massRadiusDisc` is the case of the
Poincaré disc (`massRadius_comap_toUnitDisc` in `AnalysisToolkit.Measures.PoincareDisc`);
`OC.massRadiusLine` is `massRadius (μ.comap (↑))` on `ℝ`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisToolkit

/-! ### Arbitrary measures -/

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X} {x y : X}
  {r R : ℝ}

/-- The radius of the ball of mass one centred at `x`: the infimum of the `r > 0` with
`1 ≤ μ (ball x r)`; it is `0` if there is no such `r`, and also if every ball around `x` of positive
radius has mass `≥ 1` (a point mass at `x`). -/
def massRadius (μ : Measure X) (x : X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ 1 ≤ μ (ball x r)}

private theorem bddBelow_massRadius_set (μ : Measure X) (x : X) :
    BddBelow {r : ℝ | 0 < r ∧ 1 ≤ μ (ball x r)} := ⟨0, fun _ h ↦ h.1.le⟩

/-- `ρ ≥ 0`. -/
theorem massRadius_nonneg (μ : Measure X) (x : X) : 0 ≤ massRadius μ x :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

private theorem pos_of_one_le_measure_ball (h : 1 ≤ μ (ball x r)) : 0 < r := by
  by_contra hr
  simp [ball_eq_empty.2 (not_lt.1 hr)] at h

/-- A ball of mass `≥ 1` has radius `≥ ρ`. -/
theorem massRadius_le (h : 1 ≤ μ (ball x r)) : massRadius μ x ≤ r :=
  csInf_le (bddBelow_massRadius_set μ x) ⟨pos_of_one_le_measure_ball h, h⟩

/-- Balls of radius smaller than `ρ` have mass `< 1`. -/
theorem measure_ball_lt_one_of_lt_massRadius (h : r < massRadius μ x) : μ (ball x r) < 1 :=
  not_le.1 fun h' ↦ (massRadius_le h').not_gt h

/-- Balls of radius larger than `ρ` have mass `≥ 1`, if some ball has. -/
theorem one_le_measure_ball_of_massRadius_lt (hx : ∃ s, 1 ≤ μ (ball x s))
    (h : massRadius μ x < r) : 1 ≤ μ (ball x r) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (s := {r : ℝ | 0 < r ∧ 1 ≤ μ (ball x r)})
    ⟨s, pos_of_one_le_measure_ball hs, hs⟩ h
  exact ht.2.trans (measure_mono (ball_subset_ball htr.le))

/-- The open ball of radius `ρ` has mass at most `1`. -/
theorem measure_ball_massRadius_le_one (μ : Measure X) (x : X) :
    μ (ball x (massRadius μ x)) ≤ 1 := by
  set ρ := massRadius μ x
  have h : ⋃ n : ℕ, ball x (ρ - 1 / (n + 1)) = ball x ρ := by
    refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball
      (sub_le_self _ (by positivity))) fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hz))
    exact mem_iUnion.2 ⟨n, mem_ball.2 (by linarith)⟩
  have := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n : ℕ ↦ ball x (ρ - 1 / (n + 1)))
    fun n m hnm ↦ ball_subset_ball (by gcongr)
  rw [h] at this
  exact le_of_tendsto' this fun n ↦
    (measure_ball_lt_one_of_lt_massRadius (sub_lt_self ρ (by positivity))).le

/-- The closed ball of radius `ρ` has mass at least `1`, if some ball has and balls are finite. -/
theorem one_le_measure_closedBall_massRadius [OpensMeasurableSpace X]
    (hfin : ∀ r, μ (ball x r) ≠ ∞) (hx : ∃ s, 1 ≤ μ (ball x s)) :
    1 ≤ μ (closedBall x (massRadius μ x)) := by
  set ρ := massRadius μ x
  have h : ⋂ n : ℕ, ball x (ρ + 1 / (n + 1)) = closedBall x ρ := by
    refine subset_antisymm (fun z hz ↦ mem_closedBall.2 (le_of_forall_pos_lt_add fun ε hε ↦ ?_))
      (subset_iInter fun n ↦ closedBall_subset_ball (lt_add_of_pos_right _ (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (mem_ball.1 (mem_iInter.1 hz n)).trans (by linarith)
  have := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ ball x (ρ + 1 / (n + 1)))
    (fun n ↦ measurableSet_ball.nullMeasurableSet)
    (fun n m hnm ↦ ball_subset_ball (by gcongr)) ⟨0, hfin _⟩
  rw [h] at this
  exact ge_of_tendsto' this fun n ↦ one_le_measure_ball_of_massRadius_lt hx
    (lt_add_of_pos_right ρ (by positivity))

/-- `ρ(x) ≤ ρ(y) + d(x,y)`, for every measure. -/
theorem massRadius_le_add_dist (μ : Measure X) (x y : X) :
    massRadius μ x ≤ massRadius μ y + dist x y := by
  have hsub : ∀ (a b : X) (s : ℝ), ball a s ⊆ ball b (s + dist a b) := fun a b s ↦
    ball_subset_ball' le_rfl
  by_cases hy : ∃ s, 1 ≤ μ (ball y s)
  · obtain ⟨s, hs⟩ := hy
    have : massRadius μ x - dist x y ≤ massRadius μ y := by
      refine le_csInf ⟨s, pos_of_one_le_measure_ball hs, hs⟩ fun t ht ↦ ?_
      have := massRadius_le (ht.2.trans (measure_mono (hsub y x t)))
      rw [dist_comm] at this
      linarith
    linarith
  · have hx : {r : ℝ | 0 < r ∧ 1 ≤ μ (ball x r)} = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ hy ⟨_, ht.2.trans (measure_mono (hsub x y t))⟩
    rw [massRadius, hx, Real.sInf_empty]
    exact add_nonneg (massRadius_nonneg _ _) dist_nonneg

/-- `ρ` is `1`-Lipschitz, for every measure. -/
theorem lipschitzWith_massRadius (μ : Measure X) : LipschitzWith 1 (massRadius μ) :=
  LipschitzWith.of_le_add (massRadius_le_add_dist μ)

/-- `ρ` is continuous. -/
theorem continuous_massRadius (μ : Measure X) : Continuous (massRadius μ) :=
  (lipschitzWith_massRadius μ).continuous

/-- A larger measure has a smaller mass radius, where the smaller one has a ball of mass `≥ 1`. -/
theorem massRadius_anti (h : μ ≤ ν) (hx : ∃ s, 1 ≤ μ (ball x s)) :
    massRadius ν x ≤ massRadius μ x := by
  obtain ⟨s, hs⟩ := hx
  exact csInf_le_csInf (bddBelow_massRadius_set ν x) ⟨s, pos_of_one_le_measure_ball hs, hs⟩
    fun t ht ↦ ⟨ht.1, ht.2.trans (h _)⟩

omit [PseudoMetricSpace X] in
/-- The mass radius of a pulled-back measure, in terms of images of balls. For the line in `ℂ`,
`e = (↑)` and `e '' ball x r` is the interval `(x - r, x + r)` of the line. -/
theorem massRadius_comap {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {e : Y → X}
    (he : MeasurableEmbedding e) (μ : Measure X) (y : Y) :
    massRadius (μ.comap e) y = sInf {r : ℝ | 0 < r ∧ 1 ≤ μ (e '' ball y r)} := by
  simp only [massRadius, he.comap_apply]

end Pseudo

/-! ### Locally doubling measures -/

variable {X : Type*} [MetricSpace X] [BallGeometry X] [MeasurableSpace X]

/-- A nonzero globally doubling measure has a ball of mass at least `1` around every point, so that
`ρ` is positive and attained everywhere. -/
theorem exists_one_le_measure_ball [OpensMeasurableSpace X] {μ : Measure X} {C : ℝ≥0}
    (hD : ∀ x : X, ∀ r : ℝ, μ (ball x (2 * r)) ≤ C * μ (ball x r)) (hμ : μ ≠ 0) (x : X) :
    ∃ s, 1 ≤ μ (ball x s) := by
  wlog hC : 1 ≤ C generalizing C
  · exact this (C := max C 1)
      (fun x r ↦ (hD x r).trans (by gcongr; exact le_max_left _ _)) (le_max_right _ _)
  have := isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (r₀ := 1) one_pos
    fun x r _ ↦ hD x r
  have h0 := (IsUnifLocDoublingMeasure.measure_ball_pos hμ x one_pos).ne'
  set q : ℝ≥0∞ := 1 + ((C : ℝ≥0∞) ^ 3)⁻¹
  have hq : 1 < q := ENNReal.lt_add_right ENNReal.one_ne_top
    (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  have htend : Tendsto (fun k : ℕ ↦ q ^ k * μ (ball x 1)) atTop (𝓝 ∞) := by
    have := ENNReal.Tendsto.mul_const (b := μ (ball x 1))
      (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hq) (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul h0] at this
  obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds ENNReal.one_lt_top)).exists
  refine ⟨2 ^ k * 1, hk.le.trans (measure_ball_reverse_doubling_pow (R := 2 ^ k)
    (fun x r _ ↦ hD x r) x zero_le_one k ?_)⟩
  linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

section Qualitative

variable [BorelSpace X] {μ : Measure X} [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ]
  {x : X}

/-- `ρ > 0` for a locally doubling measure. -/
theorem massRadius_pos (hx : ∃ s, 1 ≤ μ (ball x s)) : 0 < massRadius μ x := by
  refine (massRadius_nonneg μ x).lt_of_ne fun h ↦ ?_
  have := one_le_measure_closedBall_massRadius
    (fun r ↦ (IsUnifLocDoublingMeasure.measure_ball_lt_top x r).ne) hx
  rw [← h, IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball, ball_zero,
    measure_empty] at this
  exact not_lt.2 this zero_lt_one

/-- `μ(B(x,ρ(x))) = 1` for a locally doubling measure. -/
theorem measure_ball_massRadius (hx : ∃ s, 1 ≤ μ (ball x s)) :
    μ (ball x (massRadius μ x)) = 1 := by
  refine le_antisymm (measure_ball_massRadius_le_one μ x) ?_
  rw [← IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball]
  exact one_le_measure_closedBall_massRadius
    (fun r ↦ (IsUnifLocDoublingMeasure.measure_ball_lt_top x r).ne) hx

end Qualitative

/-- The mass of `B(x,r)`, `ρ(x) ≤ r ≤ R`, is between two powers of `r/ρ(x)`. -/
theorem exists_measure_ball_bounds_massRadius [BorelSpace X] (C : ℝ≥0) :
    ∃ c A δ s : ℝ, 0 < c ∧ 0 < A ∧ 0 < δ ∧ 0 < s ∧
      ∀ (μ : Measure X) [IsLocallyFiniteMeasure μ] (R : ℝ),
        (∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
        ∀ (x : X) (r : ℝ), (∃ s, 1 ≤ μ (ball x s)) → massRadius μ x ≤ r → r ≤ R →
          ENNReal.ofReal (c * (r / massRadius μ x) ^ δ) ≤ μ (ball x r) ∧
            μ (ball x r) ≤ ENNReal.ofReal (A * (r / massRadius μ x) ^ s) := by
  set D : ℝ≥0 := max C 2
  have hD1 : 1 ≤ D := le_trans one_le_two (le_max_right _ _)
  have hD2 : (1 : ℝ) < D := by exact_mod_cast one_lt_two.trans_le (le_max_right C 2)
  have ha : 1 < 1 + ((D : ℝ) ^ 3)⁻¹ := lt_add_of_pos_right _ (by positivity)
  refine ⟨(D * (1 + ((D : ℝ) ^ 3)⁻¹))⁻¹, (D : ℝ) ^ 2, Real.logb 2 (1 + ((D : ℝ) ^ 3)⁻¹),
    Real.logb 2 D, by positivity, by positivity, Real.logb_pos one_lt_two ha,
    Real.logb_pos one_lt_two hD2, fun μ _ R hC x r hx hρr hrR ↦ ?_⟩
  have hD : ∀ x : X, ∀ r ≤ 2 * R, μ (ball x (2 * r)) ≤ D * μ (ball x r) := fun x r hr ↦
    (hC x r hr).trans (by gcongr; exact le_max_left _ _)
  have hr0 : 0 ≤ r := (massRadius_nonneg μ x).trans hρr
  have hR : 0 ≤ R := hr0.trans hrR
  rcases hR.eq_or_lt with hR0 | hR0
  · obtain rfl : r = 0 := le_antisymm (hR0 ▸ hrR) hr0
    have h0 : massRadius μ x = 0 := le_antisymm hρr (massRadius_nonneg _ _)
    simp [h0, Real.zero_rpow (Real.logb_pos one_lt_two ha).ne']
  have : IsUnifLocDoublingMeasure μ :=
    isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (by linarith : 0 < 2 * R) hD
  have hρ := massRadius_pos hx
  have h1 := measure_ball_massRadius hx
  have hxx : dist x x ≤ r := by rwa [dist_self]
  constructor
  · simpa [h1] using rpow_le_measure_ball hD1 hD hρ hρr hrR hxx
  · have := measure_ball_le_rpow (R := R) hD1 (fun x r hr ↦ hD x r (by linarith)) hρ hρr hrR hxx
    simpa [h1] using this

/-- The comparison of `ρ` at two points in the only nontrivial case `ρ(y) < ρ(x) / 2`, with an
explicit constant. -/
private theorem massRadius_le_of_two_mul_lt [BorelSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ] {D : ℝ≥0} (hD1 : 1 ≤ D) {K' R : ℝ}
    (hD : ∀ x : X, ∀ r ≤ 2 * ((K' + 1) * R), μ (ball x (2 * r)) ≤ D * μ (ball x r))
    (hK' : 0 ≤ K') {x y : X} (hy : ∃ s, 1 ≤ μ (ball y s)) (hxR : massRadius μ x ≤ R)
    (h2 : 2 * massRadius μ y < massRadius μ x)
    (hxy : dist x y ≤ K' * max (massRadius μ x) (massRadius μ y)) :
    massRadius μ x ≤ 2 * (((D : ℝ) ^ 2 * (K' + 1) ^ Real.logb 2 D) /
      ((D : ℝ) * (1 + ((D : ℝ) ^ 3)⁻¹))⁻¹) ^ (Real.logb 2 (1 + ((D : ℝ) ^ 3)⁻¹))⁻¹ *
        massRadius μ y := by
  set a : ℝ := 1 + ((D : ℝ) ^ 3)⁻¹
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  set δ := Real.logb 2 a
  have hδ : 0 < δ := Real.logb_pos one_lt_two ha
  set c : ℝ := (D * a)⁻¹
  have hc : 0 < c := by positivity
  set U : ℝ := (D : ℝ) ^ 2 * (K' + 1) ^ Real.logb 2 D
  have hU : 0 < U := by positivity
  set A := 2 * (U / c) ^ δ⁻¹
  have hρx : 0 < massRadius μ x :=
    (mul_nonneg zero_le_two (massRadius_nonneg _ _)).trans_lt h2
  have hR : 0 < R := hρx.trans_le hxR
  have hRS : R ≤ (K' + 1) * R := le_mul_of_one_le_left hR.le (by linarith)
  have hρy := massRadius_pos hy
  set ρx := massRadius μ x
  set ρy := massRadius μ y
  have hd : dist x y ≤ K' * ρx := by
    rwa [max_eq_left (by linarith : ρy ≤ ρx)] at hxy
  have hy2 : 1 ≤ μ (ball y (2 * ρy)) :=
    one_le_measure_ball_of_massRadius_lt hy (by linarith)
  have hL := rpow_le_measure_ball hD1 hD (x := y) (y := y) (r := ρx) (r' := 2 * ρy)
    (by positivity) h2.le (hxR.trans hRS) (by rw [dist_self]; positivity)
  have hsub : ball y ρx ⊆ ball x ((K' + 1) * ρx) :=
    ball_subset_ball' (by rw [dist_comm]; linarith)
  have hρxK : ρx ≤ (K' + 1) * ρx := le_mul_of_one_le_left hρx.le (by linarith)
  have hup := measure_ball_le_rpow (R := (K' + 1) * R) hD1 (fun x r hr ↦ hD x r (by linarith))
    (x := x) (y := x) (r := (K' + 1) * ρx) (r' := ρx) hρx hρxK
    (by gcongr) (by rw [dist_self]; positivity)
  rw [mul_div_cancel_right₀ _ hρx.ne'] at hup
  have hchain : ENNReal.ofReal (c * (ρx / (2 * ρy)) ^ δ) ≤ ENNReal.ofReal U :=
    calc ENNReal.ofReal (c * (ρx / (2 * ρy)) ^ δ)
        ≤ ENNReal.ofReal (c * (ρx / (2 * ρy)) ^ δ) * μ (ball y (2 * ρy)) :=
          le_mul_of_one_le_right' hy2
      _ ≤ μ (ball x ((K' + 1) * ρx)) := hL.trans (measure_mono hsub)
      _ ≤ ENNReal.ofReal U * μ (ball x ρx) := hup
      _ ≤ ENNReal.ofReal U := mul_le_of_le_one_right' (measure_ball_massRadius_le_one μ x)
  rw [ENNReal.ofReal_le_ofReal_iff hU.le] at hchain
  have h3 : ρx / (2 * ρy) ≤ (U / c) ^ δ⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hδ).2
      ((le_div_iff₀' hc).2 hchain)
  rw [div_le_iff₀ (by positivity)] at h3
  calc ρx ≤ (U / c) ^ δ⁻¹ * (2 * ρy) := h3
    _ = A * ρy := by simp only [A]; ring

/-- **Comparability of `ρ`**: if `dist x y ≤ K max(ρ(x), ρ(y))` then `ρ(x) ≤ A ρ(y)`. -/
theorem exists_massRadius_le_mul [BorelSpace X] (C : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure X) [IsLocallyFiniteMeasure μ] (R : ℝ),
      (∀ x : X, ∀ r ≤ 2 * (max K 0 + 1) * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      ∀ x y : X, (∃ s, 1 ≤ μ (ball y s)) → massRadius μ x ≤ R →
        dist x y ≤ K * max (massRadius μ x) (massRadius μ y) →
        massRadius μ x ≤ A * massRadius μ y := by
  set D : ℝ≥0 := max C 2
  have hD1 : 1 ≤ D := le_trans one_le_two (le_max_right _ _)
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  set A := 2 * (((D : ℝ) ^ 2 * (K' + 1) ^ Real.logb 2 D) /
    ((D : ℝ) * (1 + ((D : ℝ) ^ 3)⁻¹))⁻¹) ^ (Real.logb 2 (1 + ((D : ℝ) ^ 3)⁻¹))⁻¹
  refine ⟨max 2 A, lt_max_of_lt_left two_pos, fun μ _ R hC x y hy hxR hxy ↦ ?_⟩
  rcases le_or_gt (massRadius μ x) (2 * massRadius μ y) with h2 | h2
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _))
  have hρx : 0 < massRadius μ x :=
    (mul_nonneg zero_le_two (massRadius_nonneg _ _)).trans_lt h2
  have hR : 0 < R := hρx.trans_le hxR
  have : R ≤ (K' + 1) * R := le_mul_of_one_le_left hR.le (by linarith)
  have hD : ∀ x : X, ∀ r ≤ 2 * ((K' + 1) * R), μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
    fun x r hr ↦ (hC x r (by rw [mul_assoc]; exact hr)).trans (by gcongr; exact le_max_left _ _)
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_measure_ball_two_mul_le
    (by positivity : 0 < 2 * ((K' + 1) * R)) hD
  refine (massRadius_le_of_two_mul_lt (R := R) hD1 hD hK' hy hxR h2
    (hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_max_of_le_left hρx.le)))).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (massRadius_nonneg _ _)

/-- The real-variable step of the decay of `ρ`: an inequality between powers of the ratios of the
radii gives the decay. -/
private theorem div_le_mul_rpow_of_mul_rpow_le {a b d c U δ s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (had : a ≤ d) (hc : 0 < c) (hU : 0 < U) (hδ : 0 < δ) (hs : 0 < s)
    (h : c * (3 * d / (2 * a)) ^ δ ≤ U * (3 * d / b) ^ s) :
    b / d ≤ 3 * (U / c) ^ s⁻¹ * (a / d) ^ min 1 (δ / s) := by
  set P := 3 * d / b with hPdef
  set Q := 3 * d / (2 * a) with hQdef
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hPQ : (c / U) ^ s⁻¹ * Q ^ (δ / s) ≤ P := by
    have h3 : c / U * Q ^ δ ≤ P ^ s := by
      rwa [div_mul_eq_mul_div, div_le_iff₀' hU]
    have h4 := Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.2 hs.le)
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ.le,
      Real.rpow_rpow_inv hP.le hs.ne', ← div_eq_mul_inv] at h4
  have hQinv : Q⁻¹ ≤ a / d := by
    rw [hQdef, inv_div, div_le_div_iff₀ (by positivity) hd]
    nlinarith
  calc b / d = 3 / P := by rw [hPdef]; field_simp
    _ ≤ 3 / ((c / U) ^ s⁻¹ * Q ^ (δ / s)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hPQ
    _ = 3 * (U / c) ^ s⁻¹ * Q⁻¹ ^ (δ / s) := by
        rw [Real.inv_rpow hQ.le, ← inv_div c U, Real.inv_rpow (by positivity)]
        field_simp
    _ ≤ 3 * (U / c) ^ s⁻¹ * (a / d) ^ (δ / s) := by gcongr
    _ ≤ 3 * (U / c) ^ s⁻¹ * (a / d) ^ min 1 (δ / s) := by
        gcongr 3 * (U / c) ^ s⁻¹ * ?_
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).2 had)
          (min_le_right _ _)

/-- **Decay of `ρ`**: `ρ(y)/d ≤ A (ρ(x)/d)^α` where `d = dist x y ∈ [ρ(x), M]`. -/
theorem exists_massRadius_div_dist_le [BorelSpace X] (C : ℝ≥0) :
    ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ α ≤ 1 ∧ ∀ (μ : Measure X) [IsLocallyFiniteMeasure μ] (M : ℝ),
      (∀ x : X, ∀ r ≤ 6 * M, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      ∀ x y : X, (∃ s, 1 ≤ μ (ball x s)) → (∃ s, 1 ≤ μ (ball y s)) →
        massRadius μ x ≤ dist x y → dist x y ≤ M →
        massRadius μ y / dist x y ≤ A * (massRadius μ x / dist x y) ^ α := by
  set D : ℝ≥0 := max C 2
  have hD1 : 1 ≤ D := le_trans one_le_two (le_max_right _ _)
  have hD2 : (1 : ℝ) < D := by exact_mod_cast one_lt_two.trans_le (le_max_right C 2)
  set a : ℝ := 1 + ((D : ℝ) ^ 3)⁻¹
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  set δ := Real.logb 2 a
  have hδ : 0 < δ := Real.logb_pos one_lt_two ha
  set s := Real.logb 2 D
  have hs : 0 < s := Real.logb_pos one_lt_two hD2
  set c : ℝ := (D * a)⁻¹
  have hc : 0 < c := by positivity
  set U : ℝ := (D : ℝ) ^ 2
  have hU : 0 < U := by positivity
  set α := min 1 (δ / s)
  have hα : 0 < α := lt_min one_pos (by positivity)
  refine ⟨3 * (U / c) ^ s⁻¹, α, by positivity, hα, min_le_left _ _,
    fun μ _ M hC x y hx hy hxd hdM ↦ ?_⟩
  set d := dist x y
  rcases (dist_nonneg : 0 ≤ d).eq_or_lt with hd0 | hd
  · rw [show d = 0 from hd0.symm, div_zero, div_zero]
    exact mul_nonneg (mul_nonneg zero_le_three (Real.rpow_nonneg (div_nonneg hU.le hc.le) _))
      (Real.rpow_nonneg le_rfl _)
  have hD : ∀ x : X, ∀ r ≤ 2 * (3 * M), μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
    fun x r hr ↦ (hC x r (by linarith)).trans (by gcongr; exact le_max_left _ _)
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_measure_ball_two_mul_le
    (by linarith : 0 < 2 * (3 * M)) hD
  have hρx := massRadius_pos hx
  have hρy := massRadius_pos hy
  set ρx := massRadius μ x
  set ρy := massRadius μ y
  have hlip : ρy ≤ ρx + d := by
    have := massRadius_le_add_dist μ y x
    rwa [dist_comm] at this
  have hup := measure_ball_le_rpow (R := 3 * M) hD1 (fun x r hr ↦ hD x r (by linarith))
    (x := x) (y := y) (r := 3 * d) (r' := ρy) hρy (by linarith) (by linarith) (by linarith)
  have hL := rpow_le_measure_ball hD1 hD (x := x) (y := x) (r := 3 * d) (r' := 2 * ρx)
    (by positivity) (by linarith) (by linarith) (by rw [dist_self]; positivity)
  have h2 : 1 ≤ μ (ball x (2 * ρx)) := one_le_measure_ball_of_massRadius_lt hx (by linarith)
  set P := 3 * d / ρy
  set Q := 3 * d / (2 * ρx)
  have : 0 < P := by positivity
  have : 0 < Q := by positivity
  have hchain : ENNReal.ofReal (c * Q ^ δ) ≤ ENNReal.ofReal (U * P ^ s) :=
    calc ENNReal.ofReal (c * Q ^ δ) ≤ ENNReal.ofReal (c * Q ^ δ) * μ (ball x (2 * ρx)) :=
          le_mul_of_one_le_right' h2
      _ ≤ μ (ball x (3 * d)) := hL
      _ ≤ ENNReal.ofReal (U * P ^ s) * μ (ball y ρy) := hup
      _ ≤ ENNReal.ofReal (U * P ^ s) :=
          mul_le_of_le_one_right' (measure_ball_massRadius_le_one μ y)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  exact div_le_mul_rpow_of_mul_rpow_le hρx hρy hd hxd hc hU hδ hs hchain

/-- A finite multiple of a doubling measure is locally finite and doubling. -/
private theorem isLocallyFiniteMeasure_and_doubling_smul [BorelSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ] {D : ℝ≥0} {S : ℝ} (hS : 0 < S)
    (hD : ∀ x : X, ∀ r ≤ S, μ (ball x (2 * r)) ≤ D * μ (ball x r)) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsLocallyFiniteMeasure (c • μ) ∧ IsUnifLocDoublingMeasure (c • μ) := by
  refine ⟨⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, by
    simpa using ENNReal.mul_lt_top hc.lt_top
      (IsUnifLocDoublingMeasure.measure_ball_lt_top (μ := μ) z 1)⟩⟩,
    isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (C := D) hS fun y r hr ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right (hD y r hr) _

/-- Multiplying the measure by `c ∈ [1, N]` does not change the size of `ρ`: always
`ρ_{cμ} ≤ ρ_μ`, and `ρ_μ ≤ A ρ_{cμ}`. -/
theorem exists_massRadius_le_mul_massRadius_smul [BorelSpace X] (C N : ℝ≥0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (μ : Measure X) [IsLocallyFiniteMeasure μ] (R : ℝ),
      (∀ x : X, ∀ r ≤ A * R, μ (ball x (2 * r)) ≤ C * μ (ball x r)) →
      ∀ (c : ℝ≥0∞), 1 ≤ c → c ≤ N → ∀ x : X, (∃ s, 1 ≤ μ (ball x s)) → massRadius μ x ≤ R →
        massRadius (c • μ) x ≤ massRadius μ x ∧ massRadius μ x ≤ A * massRadius (c • μ) x := by
  set D : ℝ≥0 := max C 1
  set q : ℝ≥0∞ := 1 + ((D : ℝ≥0∞) ^ 3)⁻¹
  have hq : 1 < q := ENNReal.lt_add_right ENNReal.one_ne_top
    (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hq).eventually
    (lt_mem_nhds (ENNReal.coe_lt_top (r := N)))).exists
  have h2k : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  refine ⟨2 ^ (k + 1), h2k, fun μ _ R hC c hc1 hcN x hx hxR ↦ ?_⟩
  have hsmul : μ ≤ c • μ := Measure.le_iff'.2 fun s ↦ by
    simpa using mul_le_mul_left hc1 (μ s)
  have hle := massRadius_anti hsmul hx
  refine ⟨hle, ?_⟩
  rcases (massRadius_nonneg μ x).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (by positivity) (massRadius_nonneg _ _)
  have hR : 0 < R := h0.trans_le hxR
  have hD : ∀ x : X, ∀ r ≤ 2 ^ (k + 1) * R, μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
    fun x r hr ↦ (hC x r hr).trans (by gcongr; exact le_max_left _ _)
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_measure_ball_two_mul_le
    (by positivity : 0 < 2 ^ (k + 1) * R) hD
  have hc_top : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hcN
  obtain ⟨_, _⟩ := isLocallyFiniteMeasure_and_doubling_smul
    (by positivity : 0 < 2 ^ (k + 1) * R) hD hc_top
  have hx' : ∃ s, 1 ≤ (c • μ) (ball x s) := hx.imp fun s hs ↦ hs.trans (hsmul _)
  have hσ := massRadius_pos hx'
  set σ := massRadius (c • μ) x
  by_contra hcon
  rw [not_le] at hcon
  have hσR : σ ≤ R := hle.trans hxR
  have hiter := measure_ball_reverse_doubling_pow (R := 2 ^ k * R)
    (fun y r hr ↦ hD y r (by rw [pow_succ']; linarith)) x (t := 3 / 2 * σ) (by positivity) k
    (by
      have := mul_le_mul_of_nonneg_left (show 3 / 2 * σ ≤ 2 * R by linarith only [hσR, hσ, hR])
        (pow_nonneg zero_le_two k)
      linarith)
  have h1 : 1 ≤ c * μ (ball x (3 / 2 * σ)) := by
    simpa using one_le_measure_ball_of_massRadius_lt hx' (show σ < 3 / 2 * σ by linarith)
  have h2 : 1 < μ (ball x (2 ^ k * (3 / 2 * σ))) := by
    refine lt_of_not_ge fun h ↦ ?_
    have h3 : q ^ k * 1 ≤ c * (q ^ k * μ (ball x (3 / 2 * σ))) := by
      rw [mul_left_comm]; exact mul_le_mul_right h1 _
    rw [mul_one] at h3
    exact absurd (h3.trans (mul_le_mul_right (hiter.trans h) c))
      (not_le.2 (by rw [mul_one]; exact hcN.trans_lt hk))
  refine absurd (massRadius_le h2.le) (not_le.2 (lt_trans ?_ hcon))
  have h4 : (0 : ℝ) < 2 ^ k * σ := by positivity
  rw [pow_succ]
  linarith

end AnalysisToolkit
