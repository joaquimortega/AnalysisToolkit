/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Weight
public import AnalysisToolkit.Disc.Hardy.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The Bergman norms and the Hardy norm of the disc

## Main results

With `hardyNorm` of the Hardy spaces, for every `p`, and `f` holomorphic in the disc (for the
first statement, continuous):

* `‖f‖_{p,α} ≤ ‖f‖_{H^p}`;
* `‖f‖_{p,α} → ‖f‖_{H^p}` as `α ↓ -1`;
* `H^p ⊆ A^p_α`;
* for `p = ∞` and `α > -1` the two norms agree.

**Provenance.** `ContractiveHardy/Bergman/Basic.lean` of MR3858278 (same author, Apache-2.0),
with shorter proofs from the radius of `Disc/Bergman/Weight`.
-/

public section

open MeasureTheory Metric Set Filter AddCircle
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {α r : ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ}

private theorem radius_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    √(1 - x ^ (α + 1)⁻¹) ∈ Ico (0 : ℝ) 1 := by
  have := Real.rpow_pos_of_pos hx.1 (α + 1)⁻¹
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 (by linarith)⟩

/-- For `p = ∞` and `α > -1` the Bergman norm and the Hardy norm of a function continuous in the
disc agree: both are the supremum in the disc. -/
theorem bergmanNorm_top_eq_hardyNorm (hα : -1 < α) (hf : ContinuousOn f (ball 0 1)) :
    bergmanNorm ∞ α f = hardyNorm ∞ f := by
  rw [bergmanNorm_top hα hf, hardyNorm_top hf]

private theorem bergmanNorm_le_hardyNorm_of_lt_top (hα : -1 < α) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : ContinuousOn f (ball 0 1)) : bergmanNorm p α f ≤ hardyNorm p f := by
  have hq := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.rpow_le_rpow_iff hq, bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_bergmanMeasure α hf),
    lintegral_eNorm_rpow_bergmanMeasure_eq_lintegral_radius hα _ hf]
  have hle : ∀ x ∈ Ioo (0 : ℝ) 1, ∫⁻ t : UnitAddCircle,
      ‖f (√(1 - x ^ (α + 1)⁻¹) * toCircle t)‖ₑ ^ p.toReal ∂haarAddCircle ≤
        hardyNorm p f ^ p.toReal := fun x hx ↦ by
    rw [lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
      (continuous_comp_mul_toCircle hf (radius_mem hx α)).aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ hq.le
    have h1 : x ^ (α + 1)⁻¹ < 1 :=
      Real.rpow_lt_one hx.1.le hx.2 (inv_pos.2 (by linarith))
    exact eLpNorm_circle_le_hardyNorm p f ⟨Real.sqrt_pos.2 (by linarith), (radius_mem hx α).2⟩
  refine (setLIntegral_mono' measurableSet_Ioo hle).trans_eq ?_
  simp

/-- **The Bergman norms are at most the Hardy norm** with the same exponent:
`‖f‖_{p,α} ≤ ‖f‖_{H^p}` for every `p`, every `α` and `f` continuous in the disc. -/
theorem bergmanNorm_le_hardyNorm (hf : ContinuousOn f (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α f ≤ hardyNorm p f := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [bergmanNorm_exponent_zero hf]
  rcases eq_or_ne p ∞ with rfl | hp
  · exact (bergmanNorm_top_eq_hardyNorm hα hf).le
  exact bergmanNorm_le_hardyNorm_of_lt_top hα hp0 hp hf

/-- A bound for a function continuous in the disc is a bound for all its Bergman norms. -/
theorem bergmanNorm_le_of_norm_le (hf : ContinuousOn f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α f ≤ ENNReal.ofReal M :=
  (bergmanNorm_le_hardyNorm hf p α).trans (hardyNorm_le_of_norm_le hf hM p)

/-- The circle of radius `r` gives a lower bound of the Bergman norm which tends to the norm on
that circle as `α ↓ -1`. -/
private theorem mul_circle_le (hα : -1 < α) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1)) *
        eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle ^ p.toReal ≤
      bergmanNorm p α f ^ p.toReal := by
  have hq := ENNReal.toReal_pos hp0 hp
  have ha : 0 < α + 1 := by linarith
  have hb : 0 < 1 - r ^ 2 := sub_pos.2 (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
  have hb1 : (1 - r ^ 2) ^ (α + 1) ≤ 1 :=
    Real.rpow_le_one hb.le (by nlinarith [hr.1]) ha.le
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  rw [bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_bergmanMeasure α hf.continuousOn),
    lintegral_eNorm_rpow_bergmanMeasure_eq_lintegral_radius hα _ hf.continuousOn,
    ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
      (continuous_comp_mul_toCircle hf.continuousOn hr').aestronglyMeasurable]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo (le_refl (0 : ℝ)) hb1))
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioo fun x hx ↦
    monotoneOn_lintegral_eNorm_rpow_circle hq hf hr'
      (radius_mem ⟨hx.1, hx.2.trans_le hb1⟩ α) ?_)
  · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
  · have h := Real.rpow_le_rpow hx.1.le hx.2.le (inv_nonneg.2 ha.le)
    rw [Real.rpow_rpow_inv hb.le ha.ne'] at h
    exact Real.le_sqrt_of_sq_le (by linarith)

private theorem tendsto_bergmanNorm_of_lt_top (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Tendsto (fun α ↦ bergmanNorm p α f) (𝓝[>] (-1)) (𝓝 (hardyNorm p f)) := by
  have hq := ENNReal.toReal_pos hp0 hp
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦
    .of_forall fun α ↦ (bergmanNorm_le_hardyNorm hf.continuousOn p α).trans_lt ha⟩
  obtain ⟨r, hr, hM⟩ : ∃ r ∈ Ioo (0 : ℝ) 1,
      a < eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle := by
    simpa only [hardyNorm, lt_iSup_iff, exists_prop] using ha
  set M := eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle
  have hb : 0 < 1 - r ^ 2 := sub_pos.2 (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
  have hlim : Tendsto (fun α : ℝ ↦ ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1)) * M ^ p.toReal)
      (𝓝[>] (-1)) (𝓝 (M ^ p.toReal)) := by
    have h1 : Tendsto (fun α : ℝ ↦ (1 - r ^ 2) ^ (α + 1)) (𝓝 (-1)) (𝓝 1) := by
      have h : Continuous fun α : ℝ ↦ (1 - r ^ 2) ^ (α + 1) :=
        (Real.continuous_const_rpow hb.ne').comp (by fun_prop)
      simpa using h.tendsto (-1)
    have h2 := (ENNReal.tendsto_ofReal h1).mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
    rw [ENNReal.ofReal_one] at h2
    simpa using ENNReal.Tendsto.mul_const (b := M ^ p.toReal) h2 (Or.inl one_ne_zero)
  filter_upwards [hlim.eventually_const_lt (ENNReal.rpow_lt_rpow hM hq),
    self_mem_nhdsWithin] with α hα (h1 : -1 < α)
  exact (ENNReal.rpow_lt_rpow_iff hq).1 (hα.trans_le (mul_circle_le h1 hp0 hp hf hr))

/-- **`H^p` is the limit of `A^p_α` as `α ↓ -1`**: `‖f‖_{p,α} → ‖f‖_{H^p}` for every `p` and `f`
holomorphic in the disc. -/
theorem tendsto_bergmanNorm_nhdsGT_neg_one (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    Tendsto (fun α ↦ bergmanNorm p α f) (𝓝[>] (-1)) (𝓝 (hardyNorm p f)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [bergmanNorm_exponent_zero hf.continuousOn,
      hardyNorm_exponent_zero hf.continuousOn, tendsto_const_nhds]
  rcases eq_or_ne p ∞ with rfl | hp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact (bergmanNorm_top_eq_hardyNorm hα hf.continuousOn).symm
  exact tendsto_bergmanNorm_of_lt_top hp0 hp hf

/-- `H^p ⊆ A^p_α` for every `p` and `α`. -/
theorem MemHardy.memBergman (hf : MemHardy p f) (α : ℝ) : MemBergman p α f :=
  ⟨hf.differentiableOn,
    (bergmanNorm_le_hardyNorm hf.differentiableOn.continuousOn p α).trans_lt hf.hardyNorm_lt_top⟩

/-- A function holomorphic in the disc and continuous on the closed disc belongs to all Bergman
spaces. -/
theorem memBergman_of_diffContOnCl (hf : DiffContOnCl ℂ f (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) :
    MemBergman p α f :=
  (memHardy_of_diffContOnCl hf p).memBergman α

end AnalysisToolkit
