/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Weights.AveragingKernel

/-!
# The one-parameter family of averaging kernels and smoothed point masses

`mollifierKernel s = averagingKernel (s²/4) s²` is a smooth radial probability density supported in
the disc of radius `s`, and `mollifierPotential s` is the potential of
`mollifierKernel s - δ₀`, supported in the same disc. For `s > 0`:

* `AnalysisToolkit.mollifierKernel_le_indicator`, `AnalysisToolkit.indicator_le_mollifierKernel`:
  `(π s²)⁻¹ 1_{|z| < s/2} ≤ mollifierKernel s z ≤ 4 (π s²)⁻¹ 1_{|z| < s}`;
* `AnalysisToolkit.mollifierKernel_scale`, `AnalysisToolkit.mollifierPotential_eq_inv_smul`:
  behaviour under dilations;
* `AnalysisToolkit.tendsto_integral_mollifierKernel_mul`: the averages converge to the value at a
  point of continuity;
* `AnalysisToolkit.integral_mollifierPotential_mul_laplacian`:
  `Δ (mollifierPotential s (· - ζ)) = mollifierKernel s (· - ζ) - δ_ζ`;
* `AnalysisToolkit.exists_mollifierPotential_le_log`,
  `AnalysisToolkit.exists_integral_abs_mollifierPotential_le`: its size,
  `≤ (4π)⁻¹ (log (s²/|z|²) + C)` and of integral `≤ C s²`.

**Provenance.** `OrtegaCerdaMultipliers/Potential/{Weyl, Fundamental, Local}.lean` of MR1949832
(same author, Apache-2.0), where `bumpKernel` and `bumpPot` are `mollifierKernel` and
`mollifierPotential`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Laplacian Real Topology

namespace AnalysisToolkit

@[expose] public section Definitions

/-- The smooth radial probability density `averagingKernel (s²/4) s²`, supported in the disc of
radius `s`. -/
noncomputable def mollifierKernel (s : ℝ) : ℂ → ℝ := averagingKernel (s ^ 2 / 4) (s ^ 2)

/-- The smoothed point mass at scale `s`: the potential `radialPotential` of
`mollifierKernel s`. For `s > 0` it vanishes for `|z| ≥ s`,
`Δ (mollifierPotential s) = mollifierKernel s - δ₀`, and it is `≥ 0` off the pole `z = 0`; at the
pole its value is junk (`Real.log 0 = 0`), not `+∞`. -/
noncomputable def mollifierPotential (s : ℝ) : ℂ → ℝ :=
  radialPotential (averagingProfile (s ^ 2 / 4) (s ^ 2)) (s ^ 2)

end Definitions

variable {s : ℝ}

/-- The profile of `mollifierKernel s` is a radial profile with support bound `s²`. -/
theorem isRadialProfile_mollifier (hs : 0 < s) :
    IsRadialProfile (averagingProfile (s ^ 2 / 4) (s ^ 2)) (s ^ 2) :=
  isRadialProfile_averagingProfile (by positivity) (by nlinarith [pow_pos hs 2])

/-! ### The kernel -/

/-- The kernel is smooth (for every `s`). -/
theorem contDiff_mollifierKernel (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel s) :=
  contDiff_averagingKernel _ _

/-- The kernel is nonnegative. -/
theorem mollifierKernel_nonneg (hs : 0 < s) (z : ℂ) : 0 ≤ mollifierKernel s z :=
  (isRadialProfile_mollifier hs).radialKernel_nonneg z

/-- The kernel vanishes for `|z| ≥ s`. -/
theorem mollifierKernel_eq_zero (hs : 0 < s) {z : ℂ} (hz : s ≤ ‖z‖) : mollifierKernel s z = 0 :=
  (isRadialProfile_mollifier hs).radialKernel_eq_zero (pow_le_pow_left₀ hs.le hz 2)

/-- The kernel has compact support. -/
theorem hasCompactSupport_mollifierKernel (hs : 0 < s) : HasCompactSupport (mollifierKernel s) :=
  (isRadialProfile_mollifier hs).hasCompactSupport_radialKernel

/-- The kernel has total mass `1`. -/
theorem integral_mollifierKernel_sub (hs : 0 < s) (ζ : ℂ) :
    ∫ z, mollifierKernel s (z - ζ) = 1 :=
  (isRadialProfile_mollifier hs).integral_radialKernel_sub ζ

/-- `mollifierKernel s ≤ 4 (π s²)⁻¹ 1_{|z| < s}`. -/
theorem mollifierKernel_le_indicator (hs : 0 < s) (z : ℂ) :
    mollifierKernel s z ≤ 4 / (π * s ^ 2) * (ball (0 : ℂ) s).indicator 1 z := by
  have h := averagingKernel_le_indicator (a := s ^ 2 / 4) (b := s ^ 2) (by positivity)
    (by nlinarith [pow_pos hs 2]) z
  rwa [Real.sqrt_sq hs.le, show (π * (s ^ 2 / 4))⁻¹ = 4 / (π * s ^ 2) by field_simp] at h

/-- `(π s²)⁻¹ 1_{|z| < s/2} ≤ mollifierKernel s`. -/
theorem indicator_le_mollifierKernel (hs : 0 < s) (z : ℂ) :
    (π * s ^ 2)⁻¹ * (ball (0 : ℂ) (s / 2)).indicator 1 z ≤ mollifierKernel s z := by
  have h := indicator_le_averagingKernel (a := s ^ 2 / 4) (b := s ^ 2) (by positivity)
    (by nlinarith [pow_pos hs 2]) z
  rwa [show √(s ^ 2 / 4) = s / 2 by
    rw [show s ^ 2 / 4 = (s / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]] at h

/-- Joint measurability of the kernel in the scale and the point. -/
theorem measurable_mollifierKernel : Measurable (Function.uncurry mollifierKernel) := by
  have hσ : ∀ s : ℝ, ∫ τ in (0 : ℝ)..s ^ 2, smoothCutoff (s ^ 2 / 4) (s ^ 2) τ =
      s ^ 2 * ∫ τ in (0 : ℝ)..1, smoothCutoff (1 / 4) 1 τ := fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    rw [show s ^ 2 / 4 = s ^ 2 * (1 / 4) by ring]
    conv_lhs => enter [1, τ]; rw [show s ^ 2 = s ^ 2 * 1 by ring, mul_assoc (s ^ 2) 1 (1 / 4),
      one_mul, smoothCutoff_scale _ _ hs]
    rw [intervalIntegral.integral_comp_div (smoothCutoff (1 / 4) 1) hs2, zero_div, div_self hs2,
      smul_eq_mul]
  have h : Function.uncurry mollifierKernel = fun p : ℝ × ℂ ↦
      (1 - Real.smoothTransition ((‖p.2‖ ^ 2 - p.1 ^ 2 / 4) / (p.1 ^ 2 - p.1 ^ 2 / 4))) /
        (p.1 ^ 2 * ∫ τ in (0 : ℝ)..1, smoothCutoff (1 / 4) 1 τ) / π := by
    funext p
    rw [← hσ]
    rfl
  rw [h]
  have hst : Measurable Real.smoothTransition :=
    Real.smoothTransition.continuous.measurable
  fun_prop

/-- Dilation of the kernel: `mollifierKernel (ε * s)` is the `L¹` dilate by `ε` of
`mollifierKernel s`. -/
theorem mollifierKernel_scale (s : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    mollifierKernel (ε * s) z = mollifierKernel s (z / ε) / ε ^ 2 := by
  rw [mollifierKernel, mollifierKernel, ← averagingKernel_scale _ _ hε,
    show (ε * s) ^ 2 / 4 = ε ^ 2 * (s ^ 2 / 4) by ring, mul_pow]

/-! ### The approximate identity -/

/-- `mollifierKernel s (· - ζ) f` is integrable if `f` is integrable on a disc of radius `≥ s`. -/
theorem integrable_mollifierKernel_mul {f : ℂ → ℝ} {ζ : ℂ} {r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hf : IntegrableOn f (closedBall ζ r)) :
    Integrable fun z ↦ mollifierKernel s (z - ζ) * f z := by
  have heq : (fun z ↦ mollifierKernel s (z - ζ) * f z) =
      fun z ↦ mollifierKernel s (z - ζ) * (closedBall ζ r).indicator f z := by
    funext z
    by_cases hz : z ∈ closedBall ζ r
    · rw [indicator_of_mem hz]
    · rw [mem_closedBall, dist_eq_norm, not_le] at hz
      rw [mollifierKernel_eq_zero hs (hsr.trans hz.le), zero_mul, zero_mul]
  rw [heq]
  refine Integrable.bdd_mul (c := 4 / (π * s ^ 2))
    ((integrable_indicator_iff measurableSet_closedBall).2 hf)
    ((contDiff_mollifierKernel s).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mollifierKernel_nonneg hs _)]
  refine (mollifierKernel_le_indicator hs _).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) _

/-- **Approximate identity**: `∫ mollifierKernel s (z - ζ) f z → f ζ` as `s → 0⁺`, at a point of
continuity `ζ` of a function integrable near `ζ`. -/
theorem tendsto_integral_mollifierKernel_mul {f : ℂ → ℝ} {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (closedBall ζ r)) (hfc : ContinuousAt f ζ) :
    Tendsto (fun s ↦ ∫ z, mollifierKernel s (z - ζ) * f z) (𝓝[>] 0) (𝓝 (f ζ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hfc (ε / 2) (half_pos hε)
  refine ⟨min δ r, lt_min hδ hr, fun s (hs : 0 < s) hsd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
  have hsr : s ≤ r := (hsd.trans_le (min_le_right _ _)).le
  have hsδ : s < δ := hsd.trans_le (min_le_left _ _)
  have hkint : Integrable fun z ↦ mollifierKernel s (z - ζ) :=
    ((contDiff_mollifierKernel s).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hs)).comp_sub_right ζ
  have key : (∫ z, mollifierKernel s (z - ζ) * f z) - f ζ =
      ∫ z, mollifierKernel s (z - ζ) * (f z - f ζ) := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_mollifierKernel_mul hs hsr hf) (hkint.mul_const _),
      integral_mul_const, integral_mollifierKernel_sub hs, one_mul]
  rw [dist_eq_norm, key]
  calc ‖∫ z, mollifierKernel s (z - ζ) * (f z - f ζ)‖
      ≤ ∫ z, mollifierKernel s (z - ζ) * (ε / 2) := by
        refine norm_integral_le_of_norm_le (hkint.mul_const _) (.of_forall fun z ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (mollifierKernel_nonneg hs _)]
        by_cases hz : ‖z - ζ‖ < s
        · exact mul_le_mul_of_nonneg_left (hδf (by rw [dist_eq_norm]; linarith)).le
            (mollifierKernel_nonneg hs _)
        · rw [mollifierKernel_eq_zero hs (not_lt.1 hz), zero_mul, zero_mul]
    _ = ε / 2 := by rw [integral_mul_const, integral_mollifierKernel_sub hs, one_mul]
    _ < ε := half_lt_self hε

/-! ### The smoothed point mass -/

/-- The smoothed point mass is nonnegative (off the pole). -/
theorem mollifierPotential_nonneg (hs : 0 < s) {z : ℂ} (hz : z ≠ 0) :
    0 ≤ mollifierPotential s z :=
  (isRadialProfile_mollifier hs).radialPotential_nonneg hz

/-- The smoothed point mass vanishes for `|z| ≥ s`. -/
theorem mollifierPotential_eq_zero (hs : 0 < s) {z : ℂ} (hz : s ≤ ‖z‖) :
    mollifierPotential s z = 0 :=
  (isRadialProfile_mollifier hs).radialPotential_eq_zero (pow_le_pow_left₀ hs.le hz 2)

/-- `Δ (mollifierPotential s (· - ζ)) = mollifierKernel s (· - ζ) - δ_ζ` weakly. -/
theorem integral_mollifierPotential_mul_laplacian (hs : 0 < s) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, mollifierPotential s (z - ζ) * Δ χ z = (∫ z, mollifierKernel s (z - ζ) * χ z) - χ ζ :=
  (isRadialProfile_mollifier hs).integral_radialPotential_mul_laplacian hχ hc ζ

private theorem mollifierPotential_eq (hs : 0 < s) {x : ℂ} (hx : x ≠ 0) :
    mollifierPotential s x = (4 * π)⁻¹ * (Real.log (s ^ 2 / ‖x‖ ^ 2) -
      regularizedNegLog (averagingProfile (1 / 4) 1) 1 (‖x‖ ^ 2 / s ^ 2)) := by
  have h := regularizedNegLog_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) hs.ne'
    (‖x‖ ^ 2)
  rw [show s ^ 2 * (1 / 4) = s ^ 2 / 4 by ring, mul_one] at h
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [mollifierPotential, radialPotential, h, Real.log_div (pow_ne_zero 2 hs.ne') hx2]
  ring

/-- Scaling: `mollifierPotential s x = mollifierPotential 1 (s⁻¹ • x)` for `x ≠ 0`. -/
theorem mollifierPotential_eq_inv_smul (hs : 0 < s) {x : ℂ} (hx : x ≠ 0) :
    mollifierPotential s x = mollifierPotential 1 (s⁻¹ • x) := by
  have hx' : s⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hs.ne') hx
  have hn : ‖s⁻¹ • x‖ = ‖x‖ / s := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div]
  have h1 : (1 : ℝ) ^ 2 / (‖x‖ / s) ^ 2 = s ^ 2 / ‖x‖ ^ 2 := by field_simp
  have h2 : (‖x‖ / s) ^ 2 / (1 : ℝ) ^ 2 = ‖x‖ ^ 2 / s ^ 2 := by field_simp
  rw [mollifierPotential_eq hs hx, mollifierPotential_eq one_pos hx', hn, h1, h2]

/-- Logarithmic bound: `mollifierPotential s x ≤ (4π)⁻¹ (log (s² / |x|²) + C)` for `0 < |x| < s`,
with a universal `C`. -/
theorem exists_mollifierPotential_le_log : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ x : ℂ, x ≠ 0 →
    ‖x‖ < s → mollifierPotential s x ≤ (4 * π)⁻¹ * (Real.log (s ^ 2 / ‖x‖ ^ 2) + C) := by
  have hp := isRadialProfile_averagingProfile (a := 1 / 4) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.contDiff_regularizedNegLog.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs x hx hxs ↦ ?_⟩
  rw [mollifierPotential_eq hs hx]
  have hle : ‖x‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxs.le 2
  have ht : ‖x‖ ^ 2 / s ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rwa [div_le_one (by positivity)]⟩
  have h1 := (abs_le.1 (hC _ ht)).1
  have h2 := le_max_left C 0
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Joint continuity of the smoothed point mass off the pole. -/
theorem continuousOn_mollifierPotential :
    ContinuousOn (Function.uncurry mollifierPotential) {p : ℝ × ℂ | 0 < p.1 ∧ p.2 ≠ 0} := by
  have hS := (isRadialProfile_averagingProfile (a := 1 / 4) (b := 1) (by norm_num)
    (by norm_num)).contDiff_regularizedNegLog.continuous
  have hn : Continuous fun p : ℝ × ℂ ↦ p.1 ^ 2 := by fun_prop
  have hd : Continuous fun p : ℝ × ℂ ↦ ‖p.2‖ ^ 2 := by fun_prop
  have hq : ContinuousOn (fun p : ℝ × ℂ ↦ p.1 ^ 2 / ‖p.2‖ ^ 2)
      {p : ℝ × ℂ | 0 < p.1 ∧ p.2 ≠ 0} :=
    hn.continuousOn.div hd.continuousOn fun p hp ↦ by
      have := hp.2
      positivity
  have hq' : ContinuousOn (fun p : ℝ × ℂ ↦ ‖p.2‖ ^ 2 / p.1 ^ 2)
      {p : ℝ × ℂ | 0 < p.1 ∧ p.2 ≠ 0} :=
    hd.continuousOn.div hn.continuousOn fun p hp ↦ by
      have := hp.1
      positivity
  have hlog : ContinuousOn (fun p : ℝ × ℂ ↦ Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2))
      {p : ℝ × ℂ | 0 < p.1 ∧ p.2 ≠ 0} :=
    hq.log fun p hp ↦ by
      have := hp.1
      have := hp.2
      positivity
  refine (continuousOn_const.mul (hlog.sub (hS.comp_continuousOn hq')) :
    ContinuousOn (fun p : ℝ × ℂ ↦ (4 * π)⁻¹ * (Real.log (p.1 ^ 2 / ‖p.2‖ ^ 2) -
      regularizedNegLog (averagingProfile (1 / 4) 1) 1 (‖p.2‖ ^ 2 / p.1 ^ 2))) _).congr
    fun p hp ↦ mollifierPotential_eq hp.1 hp.2

/-- Joint measurability of the smoothed point mass in the scale and the point. -/
theorem measurable_mollifierPotential : Measurable (Function.uncurry mollifierPotential) := by
  have hS := (isRadialProfile_averagingProfile (a := 1 / 4) (b := 1) (by norm_num)
    (by norm_num)).contDiff_regularizedNegLog.continuous.measurable
  have h0 : ∀ t, regularizedNegLog (averagingProfile (0 ^ 2 / 4) (0 ^ 2)) (0 ^ 2) t = 0 :=
    fun t ↦ by simp [regularizedNegLog, profileMean, averagingProfile]
  have e : Function.uncurry mollifierPotential = fun p : ℝ × ℂ ↦ -(4 * π)⁻¹ *
      (Real.log (‖p.2‖ ^ 2) + if p.1 = 0 then 0 else
        regularizedNegLog (averagingProfile (1 / 4) 1) 1 (‖p.2‖ ^ 2 / p.1 ^ 2) -
          Real.log (p.1 ^ 2)) := by
    funext ⟨s, x⟩
    simp only [Function.uncurry, mollifierPotential, radialPotential]
    split_ifs with hs
    · rw [hs, h0]
    · have h := regularizedNegLog_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) hs
        (‖x‖ ^ 2)
      rw [show s ^ 2 * (1 / 4) = s ^ 2 / 4 by ring, mul_one] at h
      rw [h]
  rw [e]
  refine measurable_const.mul ((Real.measurable_log.comp (by fun_prop)).add ?_)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    ((hS.comp (by fun_prop)).sub (Real.measurable_log.comp (by fun_prop)))

/-- `∫ |mollifierPotential s| ≤ C s²` with a universal `C ≥ 0`; in particular it is integrable. -/
theorem exists_integral_abs_mollifierPotential_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    Integrable (mollifierPotential s) ∧ ∫ x, |mollifierPotential s x| ≤ C * s ^ 2 := by
  refine ⟨∫ x, |mollifierPotential 1 x|, integral_nonneg fun _ ↦ abs_nonneg _, fun s hs ↦ ?_⟩
  have hae : (fun x ↦ mollifierPotential 1 (s⁻¹ • x)) =ᵐ[volume] mollifierPotential s := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with x hx
    exact (mollifierPotential_eq_inv_smul hs hx).symm
  have h1 : Integrable (mollifierPotential 1) :=
    (isRadialProfile_mollifier one_pos).integrable_radialPotential
  refine ⟨(h1.comp_smul (inv_ne_zero hs.ne')).congr hae, le_of_eq ?_⟩
  have e : ∫ x, |mollifierPotential 1 (s⁻¹ • x)| = ∫ x, |mollifierPotential s x| :=
    integral_congr_ae (hae.fun_comp abs)
  rw [← e, Measure.integral_comp_smul volume (fun x ↦ |mollifierPotential 1 x|),
    Complex.finrank_real_complex, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (by positivity),
    mul_comm]

end AnalysisToolkit
