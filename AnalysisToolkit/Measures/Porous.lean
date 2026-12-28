/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Porous sets are null for doubling measures

## Main definitions and results

* `IsPorous E`: at every small scale `s`, within distance `s` of every point of `E` there is a point
  at distance at least `κ s` from `E`, with `κ > 0` uniform.
* `IsPorous.closure`: the closure of a porous set is porous.
* `IsPorous.measure_eq_zero`: porous sets are null for every locally finite, uniformly locally
  doubling measure (`IsUnifLocDoublingMeasure`).

**Provenance.** `OrtegaCerdaMultipliers/Doubling/AbstractBase.lean` of MR1949832 (same author,
Apache-2.0). The source proves nullity with a Vitali covering argument in a space with
`BallGeometry`; here it follows from Mathlib's Lebesgue density theorem, and no geometric hypothesis
is needed.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisToolkit

variable {X : Type*} [PseudoMetricSpace X]

/-- `E` is *porous* (uniformly, at small scales): there are `κ, s₀ > 0` such that for every
`y ∈ E` and `0 < s ≤ s₀` some `y'` with `dist y y' ≤ s` is at distance at least `κ s` from `E`. -/
def IsPorous (E : Set X) : Prop :=
  ∃ κ s₀ : ℝ, 0 < κ ∧ 0 < s₀ ∧ ∀ y ∈ E, ∀ s : ℝ, 0 < s → s ≤ s₀ →
    ∃ y', dist y y' ≤ s ∧ ∀ e ∈ E, κ * s ≤ dist y' e

/-- Subsets of porous sets are porous. -/
theorem IsPorous.mono {E F : Set X} (hF : IsPorous F) (hEF : E ⊆ F) : IsPorous E := by
  obtain ⟨κ, s₀, hκ, hs₀, h⟩ := hF
  exact ⟨κ, s₀, hκ, hs₀, fun y hy s hs hss ↦ (h y (hEF hy) s hs hss).imp
    fun _ hy' ↦ ⟨hy'.1, fun e he ↦ hy'.2 e (hEF he)⟩⟩

/-- The closure of a porous set is porous. -/
theorem IsPorous.closure {E : Set X} (hE : IsPorous E) : IsPorous (closure E) := by
  obtain ⟨κ, s₀, hκ, hs₀, h⟩ := hE
  refine ⟨κ / 2, s₀, half_pos hκ, hs₀, fun y hy s hs hss ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (s / 2) (half_pos hs)
  obtain ⟨y', hzy', hy'⟩ := h z hz (s / 2) (half_pos hs) (by linarith)
  refine ⟨y', by linarith [dist_triangle y z y'], fun e he ↦ ?_⟩
  have : _root_.closure E ⊆ {e | κ * (s / 2) ≤ dist y' e} :=
    closure_minimal hy' (isClosed_le continuous_const (continuous_const.dist continuous_id))
  calc κ / 2 * s = κ * (s / 2) := by ring
    _ ≤ dist y' e := this he

/-- A porous set leaves a fixed proportion of each small ball centred on it uncovered. -/
private theorem one_add_inv_scalingConstant_mul_measure_le [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsUnifLocDoublingMeasure μ] {F : Set X} {κ s₀ δ : ℝ} {x : X} (hκ : 0 < κ)
    (hpor : ∀ y ∈ F, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ y', dist y y' ≤ s ∧ ∀ e ∈ F, κ * s ≤ dist y' e)
    (hxF : x ∈ F) (hδ : 0 < δ) (hδs₀ : δ ≤ s₀)
    (hδμ : δ ≤ IsUnifLocDoublingMeasure.scalingScaleOf μ (16 / min κ 1)) :
    (1 + (IsUnifLocDoublingMeasure.scalingConstantOf μ (16 / min κ 1) : ℝ≥0∞)⁻¹) *
      μ (F ∩ closedBall x δ) ≤ μ (closedBall x δ) := by
  set κ' := min κ 1
  have hκ' : 0 < κ' := lt_min hκ one_pos
  set K : ℝ := 16 / κ' with hKdef
  set S : ℝ≥0 := IsUnifLocDoublingMeasure.scalingConstantOf μ K
  have hS : S ≠ 0 :=
    (zero_lt_one.trans_le (IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ K)).ne'
  obtain ⟨y, hxy, hy⟩ := hpor x hxF (δ / 2) (by positivity) (by linarith)
  set r := κ' * δ / 8 with hrdef
  have hr : 0 < r := by positivity
  have hrδ : r ≤ δ / 8 := by
    have : κ' * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
    simp only [hrdef]; linarith
  have hsub : closedBall y r ⊆ closedBall x δ := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_comm]; linarith
  have hdisj : Disjoint (F ∩ closedBall x δ) (closedBall y r) := by
    refine disjoint_left.2 fun z hz hzy ↦ ?_
    have h1 := hy z hz.1
    have h2 : κ' * (δ / 2) ≤ κ * (δ / 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    rw [mem_closedBall, dist_comm] at hzy
    have : 0 < κ' * δ := by positivity
    simp only [hrdef] at hzy
    linarith
  have hD : μ (closedBall x δ) ≤ S * μ (closedBall y r) := by
    have hKr : K * r = 2 * δ := by simp only [hKdef, hrdef]; field_simp; ring
    have hK : 0 < K := by positivity
    have hrs : r ≤ IsUnifLocDoublingMeasure.scalingScaleOf μ K := by linarith
    have := IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ (x := y)
      ⟨hK, le_rfl⟩ hrs
    rw [hKr] at this
    refine (measure_mono (closedBall_subset_closedBall' ?_)).trans this
    linarith
  have h1 : (S : ℝ≥0∞)⁻¹ * μ (F ∩ closedBall x δ) ≤ μ (closedBall y r) := by
    rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hS) ENNReal.coe_ne_top]
    exact (measure_mono inter_subset_right).trans hD
  calc (1 + (S : ℝ≥0∞)⁻¹) * μ (F ∩ closedBall x δ)
      = μ (F ∩ closedBall x δ) + (S : ℝ≥0∞)⁻¹ * μ (F ∩ closedBall x δ) := by
        rw [add_mul, one_mul]
    _ ≤ μ (F ∩ closedBall x δ) + μ (closedBall y r) := by gcongr
    _ = μ (F ∩ closedBall x δ ∪ closedBall y r) :=
        (measure_union hdisj measurableSet_closedBall).symm
    _ ≤ μ (closedBall x δ) := measure_mono (union_subset inter_subset_right hsub)

/-- **Porous sets are null** for a locally finite, uniformly locally doubling measure. -/
theorem IsPorous.measure_eq_zero [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] {E : Set X}
    (hE : IsPorous E) : μ E = 0 := by
  refine measure_mono_null subset_closure ?_
  have hclosed : MeasurableSet (_root_.closure E) := isClosed_closure.measurableSet
  have hE' := hE.closure
  generalize _root_.closure E = F at hclosed hE' ⊢
  obtain ⟨κ, s₀, hκ, hs₀, hpor⟩ := hE'
  set κ' := min κ 1
  have : 0 < κ' := lt_min hκ one_pos
  set K : ℝ := 16 / κ'
  set S : ℝ≥0 := IsUnifLocDoublingMeasure.scalingConstantOf μ K
  have hS : S ≠ 0 :=
    (zero_lt_one.trans_le (IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ K)).ne'
  set q : ℝ≥0∞ := 1 + (S : ℝ≥0∞)⁻¹
  have hq : q⁻¹ < 1 := ENNReal.inv_lt_one.2
    (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top))
  rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ F 1,
    ae_restrict_mem hclosed] with x hx hxE
  have htend := hx (l := 𝓝[>] (0 : ℝ)) (fun _ ↦ x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun δ hδ ↦ mem_closedBall_self (by simpa using le_of_lt hδ))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ min s₀ (IsUnifLocDoublingMeasure.scalingScaleOf μ K) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hs₀
      (IsUnifLocDoublingMeasure.scalingScaleOf_pos μ K)))
  obtain ⟨δ, hbig, hδs, hδ : 0 < δ⟩ :=
    ((htend.eventually (lt_mem_nhds hq)).and (hsmall.and self_mem_nhdsWithin)).exists
  simp only [id] at hbig
  refine absurd hbig (not_lt.2 (ENNReal.div_le_of_le_mul ?_))
  have hsum : q * μ (F ∩ closedBall x δ) ≤ μ (closedBall x δ) :=
    one_add_inv_scalingConstant_mul_measure_le hκ hpor hxE hδ
      (hδs.trans (min_le_left _ _)) (hδs.trans (min_le_right _ _))
  rw [mul_comm q⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (lt_of_lt_of_le one_pos le_self_add)))
    (Or.inl (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hS)⟩)), mul_comm]
  exact hsum

end AnalysisToolkit
