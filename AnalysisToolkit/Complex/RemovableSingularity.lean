/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.LocalEstimates

/-!
# A removable singularity theorem under an `L²` condition

## Main results

* `AnalysisToolkit.tendsto_zero_of_setLIntegral_norm_sq_div_lt_top`,
  `AnalysisToolkit.differentiableOn_update_zero_of_setLIntegral_norm_sq_div_lt_top`: a function `u`
  holomorphic in a punctured neighbourhood of `a` with `∫ ‖u z‖² / ‖z - a‖² < ∞` tends to `0` at
  `a`, and extends holomorphically with the value `0` there.

**Provenance.** `Foundations/Weyl.lean` of MR1949832 (same author, Apache-2.0). Generalized from a
disc to any neighbourhood of `a` and to values in a normed space; the limit is now obtained from
the absolute continuity of the integral, without computing `∫ ‖z - a‖⁻²`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : ℂ → E} {a : ℂ} {Ω : Set ℂ}

/-- The pointwise bound `π ‖u z‖² ≤ 9 ∫_{ball a (2|z - a|)} ‖u‖² / |w - a|²`. -/
private theorem ofReal_pi_mul_norm_sq_le {R : ℝ} {z : ℂ}
    (hu : DifferentiableOn ℂ u (ball a R \ {a})) (hz : 2 * ‖z - a‖ ≤ R) (hza : z ≠ a) :
    ENNReal.ofReal (π * ‖u z‖ ^ 2) ≤
      9 * ∫⁻ w in ball a (2 * ‖z - a‖), ENNReal.ofReal (‖u w‖ ^ 2 / ‖w - a‖ ^ 2) := by
  set d := ‖z - a‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hfar : ∀ w ∈ ball z (d / 2), d / 2 < ‖w - a‖ ∧ ‖w - a‖ < 3 * d / 2 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have t1 := norm_sub_le_norm_sub_add_norm_sub z w a
    have t2 := norm_sub_le_norm_sub_add_norm_sub w z a
    rw [norm_sub_rev z w] at t1
    constructor <;> linarith
  have hsub : ball z (d / 2) ⊆ ball a (2 * d) \ {a} := by
    intro w hw
    obtain ⟨h1, h2⟩ := hfar w hw
    refine ⟨by rw [mem_ball, dist_eq_norm]; linarith, fun hwa ↦ ?_⟩
    rw [mem_singleton_iff.1 hwa, sub_self, norm_zero] at h1
    linarith
  have h1 := ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball (half_pos hd)
    (hu.mono (hsub.trans (sdiff_subset_sdiff_left (ball_subset_ball hz))))
  have h2 : ∫⁻ w in ball z (d / 2), ENNReal.ofReal (‖u w‖ ^ 2) ≤
      ENNReal.ofReal (d ^ 2 / 4) *
        (9 * ∫⁻ w in ball a (2 * d), ENNReal.ofReal (‖u w‖ ^ 2 / ‖w - a‖ ^ 2)) := by
    rw [← mul_assoc, show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ w in ball z (d / 2), ENNReal.ofReal (‖u w‖ ^ 2)
        ≤ ∫⁻ w in ball z (d / 2),
            ENNReal.ofReal (d ^ 2 / 4 * 9) * ENNReal.ofReal (‖u w‖ ^ 2 / ‖w - a‖ ^ 2) := by
          refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
          obtain ⟨hw1, hw2⟩ := hfar w hw
          have hpos : 0 < ‖w - a‖ := by linarith
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : ‖w - a‖ ^ 2 ≤ d ^ 2 / 4 * 9 := by nlinarith
          calc ‖u w‖ ^ 2 = ‖u w‖ ^ 2 / ‖w - a‖ ^ 2 * ‖w - a‖ ^ 2 := by field_simp
            _ ≤ ‖u w‖ ^ 2 / ‖w - a‖ ^ 2 * (d ^ 2 / 4 * 9) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hsub.trans sdiff_subset
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (d ^ 2 / 4))
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (d ^ 2 / 4 * (π * ‖u z‖ ^ 2))
      = ENNReal.ofReal (π * (d / 2) ^ 2 * ‖u z‖ ^ 2) := by congr 1; ring
    _ ≤ _ := h1.trans h2

/-- A function holomorphic in a punctured neighbourhood of `a` with `∫ ‖u z‖² / ‖z - a‖² < ∞` tends
to `0` at `a`. -/
theorem tendsto_zero_of_setLIntegral_norm_sq_div_lt_top (hΩ : Ω ∈ 𝓝 a)
    (hu : DifferentiableOn ℂ u (Ω \ {a}))
    (hL2 : ∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    Tendsto u (𝓝[≠] a) (𝓝 0) := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖u w‖ ^ 2 / ‖w - a‖ ^ 2)
  have hd : Tendsto (fun z ↦ ‖z - a‖) (𝓝[≠] a) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id).mono_left nhdsWithin_le_nhds
  have hvol : Tendsto (fun z ↦ volume.restrict Ω (ball a (2 * ‖z - a‖))) (𝓝[≠] a) (𝓝 0) := by
    have h : Tendsto (fun z ↦ ENNReal.ofReal (2 * ‖z - a‖) ^ 2 * NNReal.pi) (𝓝[≠] a)
        (𝓝 (ENNReal.ofReal (2 * 0) ^ 2 * NNReal.pi)) :=
      ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_pow 2).tendsto _ |>.comp
          (ENNReal.tendsto_ofReal (hd.const_mul 2))) (Or.inr ENNReal.coe_ne_top)
    rw [show ENNReal.ofReal (2 * 0) ^ 2 * NNReal.pi = 0 by simp] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun z ↦ (Measure.restrict_apply_le _ _).trans_eq ?_
    rw [Complex.volume_ball]
  have hI := tendsto_setLIntegral_zero (f := f) hL2.ne hvol
  have hsmall : ∀ᶠ z in 𝓝[≠] a, 2 * ‖z - a‖ < R :=
    (hd.const_mul 2).eventually_lt_const (by simpa using hR)
  have hsq : Tendsto (fun z ↦ ENNReal.ofReal (π * ‖u z‖ ^ 2)) (𝓝[≠] a) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := 9) hI (Or.inr ENNReal.ofNat_ne_top))
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hza
    refine (ofReal_pi_mul_norm_sq_le (R := R) (hu.mono (sdiff_subset_sdiff_left hRΩ))
      hz.le hza).trans_eq ?_
    rw [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 ((ball_subset_ball hz.le).trans hRΩ)]
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsq
  have h2 := (hreal.div_const π).sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h3 := h2.congr (f₂ := fun z ↦ ‖u z‖) fun z ↦ by
    rw [Function.comp_apply, ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.sqrt_sq (norm_nonneg _)]
  simpa using h3

/-- **Removable singularity theorem under an `L²` condition.** If `u` is holomorphic on `Ω \ {a}`,
where `Ω` is a neighbourhood of `a`, and `∫_Ω ‖u z‖² / ‖z - a‖² < ∞`, then `u`, redefined to be `0`
at `a`, is holomorphic on `Ω`. -/
theorem differentiableOn_update_zero_of_setLIntegral_norm_sq_div_lt_top [CompleteSpace E]
    (hΩ : Ω ∈ 𝓝 a)
    (hu : DifferentiableOn ℂ u (Ω \ {a}))
    (hL2 : ∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    DifferentiableOn ℂ (Function.update u a 0) Ω := by
  have hoff : DifferentiableOn ℂ (Function.update u a 0) (Ω \ {a}) :=
    hu.congr fun z hz ↦ Function.update_of_ne hz.2 _ _
  have hat : DifferentiableAt ℂ (Function.update u a 0) a := by
    obtain ⟨R, hR, hRΩ⟩ := Metric.mem_nhds_iff.1 hΩ
    refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds a hR)).1 ⟨hoff.mono (sdiff_subset_sdiff_left hRΩ), ?_⟩).differentiableAt
      (ball_mem_nhds a hR)
    exact continuousAt_update_same.2 (tendsto_zero_of_setLIntegral_norm_sq_div_lt_top hΩ hu hL2)
  intro z hz
  rcases eq_or_ne z a with rfl | hza
  · exact hat.differentiableWithinAt
  · exact (hoff z ⟨hz, hza⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin Ω (isOpen_compl_singleton.mem_nhds hza))

end AnalysisToolkit
