/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Weights.RadialKernel

/-!
# The averaging kernel of two radii

For `0 < a < b` let `σ = smoothCutoff a b` be the smooth nonincreasing cut-off which is `1` on
`(-∞, a]` and `0` on `[b, ∞)`, and `p = averagingProfile a b = σ / ∫₀ᵇ σ`. Then `p` is a radial
profile with support bound `b`, so that the results of `AnalysisToolkit.Weights.RadialKernel` apply.
The kernel `averagingKernel a b z = σ(|z|²) / (π ∫₀ᵇ σ)` is smooth, of mass `1`, supported in the
disc of radius `√b`, and comparable to the normalized indicator of a disc:

* `AnalysisToolkit.averagingKernel_le_indicator`: `≤ (π a)⁻¹` on the disc of radius `√b`;
* `AnalysisToolkit.indicator_le_averagingKernel`: `≥ (π b)⁻¹` on the disc of radius `√a`;
* `AnalysisToolkit.averagingKernel_scale`, `AnalysisToolkit.regularizedNegLog_scale`: behaviour
  under dilations.

**Provenance.** `OrtegaCerdaMultipliers/Potential/Radial.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0), where `cutProfile`, `planeProfile`, `kernel`, `sFun` and
`scale` lemmas are `smoothCutoff`, `averagingProfile`, `averagingKernel`,
`regularizedNegLog (averagingProfile a b) b` and the lemmas below.
-/

public section

open MeasureTheory Metric Set
open scoped Real

namespace AnalysisToolkit

@[expose] public section Definitions

/-- The smooth cut-off in the variable `t = |z|²`: `1` on `(-∞, a]`, `0` on `[b, ∞)`,
nonincreasing (for `a < b`). It is a function on `ℝ`, to be composed with `|z|²`. -/
noncomputable def smoothCutoff (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))

/-- The normalized cut-off `smoothCutoff a b / ∫₀ᵇ smoothCutoff a b`, a radial profile with support
bound `b` when `0 < a < b`. -/
noncomputable def averagingProfile (a b t : ℝ) : ℝ :=
  smoothCutoff a b t / ∫ τ in (0 : ℝ)..b, smoothCutoff a b τ

/-- The smooth radial averaging kernel of the radii `√a < √b`:
`z ↦ σ(|z|²) / (π ∫₀ᵇ σ)`, with `σ = smoothCutoff a b`. Its total mass is `1`. -/
noncomputable def averagingKernel (a b : ℝ) : ℂ → ℝ := radialKernel (averagingProfile a b)

end Definitions

variable {a b : ℝ}

/-! ### The cut-off -/

/-- The cut-off is smooth. -/
theorem contDiff_smoothCutoff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoff a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- The cut-off is `1` on `(-∞, a]`. -/
theorem smoothCutoff_of_le (hab : a < b) {t : ℝ} (ht : t ≤ a) : smoothCutoff a b t = 1 := by
  rw [smoothCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith)), sub_zero]

/-- The cut-off is `0` on `[b, ∞)`. -/
theorem smoothCutoff_of_ge (hab : a < b) {t : ℝ} (ht : b ≤ t) : smoothCutoff a b t = 0 := by
  rw [smoothCutoff, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The cut-off takes values in `[0, 1]`. -/
theorem smoothCutoff_mem_Icc (a b t : ℝ) : smoothCutoff a b t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg ((t - a) / (b - a))
  have h2 := Real.smoothTransition.le_one ((t - a) / (b - a))
  exact ⟨by rw [smoothCutoff]; linarith, by rw [smoothCutoff]; linarith⟩

/-- The cut-off is antitone. -/
private theorem antitone_smoothCutoff (hab : a < b) : Antitone (smoothCutoff a b) :=
    fun s t hst ↦ by
  have : (s - a) / (b - a) ≤ (t - a) / (b - a) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact sub_le_sub_left (Real.smoothTransition.monotone this) 1

private theorem le_integral_smoothCutoff (ha : 0 < a) (hab : a < b) :
    a ≤ ∫ t in (0 : ℝ)..b, smoothCutoff a b t := by
  have hc := (contDiff_smoothCutoff a b).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..a, smoothCutoff a b t = a := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le ha.le] at ht
      exact smoothCutoff_of_le hab ht.2
  have h2 : 0 ≤ ∫ t in a..b, smoothCutoff a b t :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ (smoothCutoff_mem_Icc a b t).1
  linarith

private theorem integral_smoothCutoff_le (ha : 0 < a) (hab : a < b) :
    ∫ t in (0 : ℝ)..b, smoothCutoff a b t ≤ b := by
  calc ∫ t in (0 : ℝ)..b, smoothCutoff a b t ≤ ∫ _ in (0 : ℝ)..b, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((contDiff_smoothCutoff a b).continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun t _ ↦ (smoothCutoff_mem_Icc a b t).2
    _ = b := by simp

/-! ### The profile -/

/-- `averagingProfile a b` is a radial profile with support bound `b`. -/
theorem isRadialProfile_averagingProfile (ha : 0 < a) (hab : a < b) :
    IsRadialProfile (averagingProfile a b) b := by
  have hM := ha.trans_le (le_integral_smoothCutoff ha hab)
  refine ⟨ha.trans hab, (contDiff_smoothCutoff a b).div_const _,
    fun t ↦ div_nonneg (smoothCutoff_mem_Icc a b t).1 hM.le,
    fun t ht ↦ by simp [averagingProfile, smoothCutoff_of_ge hab ht],
    ⟨a, ha, fun t ht ↦ ?_⟩, ?_⟩
  · simp only [averagingProfile]
    rw [smoothCutoff_of_le hab ht.le, smoothCutoff_of_le hab ha.le]
  · simp only [averagingProfile]
    rw [intervalIntegral.integral_div, div_self hM.ne']

/-- The averaging profile is antitone. -/
theorem antitone_averagingProfile (ha : 0 < a) (hab : a < b) : Antitone (averagingProfile a b) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (antitone_smoothCutoff hab h)
    (ha.trans_le (le_integral_smoothCutoff ha hab)).le

/-- The averaging profile at `0` lies in `[b⁻¹, a⁻¹]`. -/
private theorem averagingProfile_zero_mem_Icc (ha : 0 < a) (hab : a < b) :
    averagingProfile a b 0 ∈ Icc b⁻¹ a⁻¹ := by
  have h := le_integral_smoothCutoff ha hab
  rw [averagingProfile, smoothCutoff_of_le hab ha.le, one_div]
  exact ⟨inv_anti₀ (ha.trans_le h) (integral_smoothCutoff_le ha hab), inv_anti₀ ha h⟩

/-- The mean of the averaging profile is constant on `(-∞, a)`. -/
private theorem profileMean_averagingProfile_of_lt (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : t < a) :
    profileMean (averagingProfile a b) t = averagingProfile a b 0 :=
  profileMean_eq_of_lt ha (fun s hs ↦ by
    simp only [averagingProfile]
    rw [smoothCutoff_of_le hab hs.le, smoothCutoff_of_le hab ha.le]) ht

/-- For separated radii the regularized logarithms are ordered: a wider kernel gives a smaller
function. -/
theorem regularizedNegLog_averagingProfile_anti {a₁ b₁ a₂ b₂ : ℝ} (h₁ : 0 < a₁) (h₁' : a₁ < b₁)
    (h₂' : a₂ < b₂) (hb : b₁ ≤ a₂) (t : ℝ) :
    regularizedNegLog (averagingProfile a₂ b₂) b₂ t ≤
      regularizedNegLog (averagingProfile a₁ b₁) b₁ t := by
  have h₂ : 0 < a₂ := by linarith
  have hp₁ := isRadialProfile_averagingProfile h₁ h₁'
  have hp₂ := isRadialProfile_averagingProfile h₂ h₂'
  refine hp₁.regularizedNegLog_le_of_profileMean_le hp₂ fun τ _ ↦ ?_
  rcases le_or_gt b₁ τ with hτ | hτ
  · rw [hp₁.profileMean_of_ge hτ]
    exact hp₂.profileMean_le_inv (by linarith)
  · rw [profileMean_averagingProfile_of_lt h₂ h₂' (by linarith)]
    calc averagingProfile a₂ b₂ 0 ≤ a₂⁻¹ := (averagingProfile_zero_mem_Icc h₂ h₂').2
      _ ≤ b₁⁻¹ := inv_anti₀ (by linarith) hb
      _ = profileMean (averagingProfile a₁ b₁) b₁ := (hp₁.profileMean_of_ge le_rfl).symm
      _ ≤ profileMean (averagingProfile a₁ b₁) τ :=
        antitone_profileMean (antitone_averagingProfile h₁ h₁') hp₁.continuous hτ.le

/-! ### The kernel -/

/-- The averaging kernel is smooth, for all `a`, `b`. -/
theorem contDiff_averagingKernel (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (averagingKernel a b) :=
  (((contDiff_smoothCutoff a b).div_const _).comp (contDiff_norm_sq ℝ)).div_const _

/-- `averagingKernel a b ≤ (π a)⁻¹`. -/
theorem averagingKernel_le (ha : 0 < a) (hab : a < b) (z : ℂ) :
    averagingKernel a b z ≤ (π * a)⁻¹ := by
  rw [averagingKernel, radialKernel, mul_inv_rev, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  exact (antitone_averagingProfile ha hab (sq_nonneg ‖z‖)).trans
    (averagingProfile_zero_mem_Icc ha hab).2

/-- The averaging kernel is at most `(π a)⁻¹` times the indicator of the disc of radius `√b`. -/
theorem averagingKernel_le_indicator (ha : 0 < a) (hab : a < b) (z : ℂ) :
    averagingKernel a b z ≤ (π * a)⁻¹ * (ball (0 : ℂ) √b).indicator 1 z := by
  by_cases hz : z ∈ ball (0 : ℂ) √b
  · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    exact averagingKernel_le ha hab z
  · rw [indicator_of_notMem hz, mul_zero]
    rw [mem_ball_zero_iff, not_lt] at hz
    exact ((isRadialProfile_averagingProfile ha hab).radialKernel_eq_zero_of_sqrt_le hz).le

/-- The averaging kernel is at least `(π b)⁻¹` times the indicator of the disc of radius `√a`. -/
theorem indicator_le_averagingKernel (ha : 0 < a) (hab : a < b) (z : ℂ) :
    (π * b)⁻¹ * (ball (0 : ℂ) √a).indicator 1 z ≤ averagingKernel a b z := by
  by_cases hz : z ∈ ball (0 : ℂ) √a
  · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    have hz2 : ‖z‖ ^ 2 ≤ a :=
      ((Real.lt_sqrt (norm_nonneg z)).1 (mem_ball_zero_iff.1 hz)).le
    have h0 : averagingProfile a b (‖z‖ ^ 2) = averagingProfile a b 0 := by
      simp only [averagingProfile]
      rw [smoothCutoff_of_le hab hz2, smoothCutoff_of_le hab ha.le]
    rw [averagingKernel, radialKernel, h0, mul_inv_rev, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (averagingProfile_zero_mem_Icc ha hab).1 Real.pi_pos.le
  · rw [indicator_of_notMem hz, mul_zero]
    exact (isRadialProfile_averagingProfile ha hab).radialKernel_nonneg z

/-! ### Dilations -/

/-- Dilation of the cut-off: the squared radii `a`, `b` are multiplied by `ε ^ 2`. -/
theorem smoothCutoff_scale (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    smoothCutoff (ε ^ 2 * a) (ε ^ 2 * b) t = smoothCutoff a b (t / ε ^ 2) := by
  rw [smoothCutoff, smoothCutoff, ← mul_sub]
  congr 2
  field_simp

private theorem averagingProfile_scale (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    averagingProfile (ε ^ 2 * a) (ε ^ 2 * b) t = averagingProfile a b (t / ε ^ 2) / ε ^ 2 := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hM : ∫ τ in (0 : ℝ)..ε ^ 2 * b, smoothCutoff (ε ^ 2 * a) (ε ^ 2 * b) τ =
      ε ^ 2 * ∫ τ in (0 : ℝ)..b, smoothCutoff a b τ := by
    simp_rw [smoothCutoff_scale a b hε]
    rw [intervalIntegral.integral_comp_div (smoothCutoff a b) hε2, zero_div,
      mul_div_cancel_left₀ b hε2, smul_eq_mul]
  rw [averagingProfile, averagingProfile, smoothCutoff_scale a b hε, hM, div_div, mul_comm]

/-- Dilation of the averaging kernel: the kernel of the squared radii `ε ^ 2 * a`, `ε ^ 2 * b`,
that is of the radii `ε √a < ε √b`, is the `L¹` dilate of the one of the radii `√a < √b`. -/
theorem averagingKernel_scale (a b : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    averagingKernel (ε ^ 2 * a) (ε ^ 2 * b) z = averagingKernel a b (z / ε) / ε ^ 2 := by
  have : ‖z / (ε : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / ε ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_pow]
  rw [averagingKernel, averagingKernel, radialKernel, radialKernel,
    averagingProfile_scale a b hε.ne', this, div_right_comm]

/-- Dilation of the regularized logarithm: the squared radii `a`, `b` are multiplied by
`ε ^ 2`. -/
theorem regularizedNegLog_scale (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    regularizedNegLog (averagingProfile (ε ^ 2 * a) (ε ^ 2 * b)) (ε ^ 2 * b) t =
      regularizedNegLog (averagingProfile a b) b (t / ε ^ 2) - Real.log (ε ^ 2) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hg : ∀ τ, profileMean (averagingProfile (ε ^ 2 * a) (ε ^ 2 * b)) τ =
      profileMean (averagingProfile a b) (τ / ε ^ 2) / ε ^ 2 := fun τ ↦ by
    rw [profileMean, profileMean, ← intervalIntegral.integral_div]
    congr 1
    funext u
    rw [averagingProfile_scale a b hε, mul_div_right_comm]
  have : ∫ τ in t..ε ^ 2 * b, profileMean (averagingProfile (ε ^ 2 * a) (ε ^ 2 * b)) τ =
      ∫ τ in t / ε ^ 2..b, profileMean (averagingProfile a b) τ := by
    simp_rw [hg]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_div (profileMean (averagingProfile a b)) hε2,
      mul_div_cancel_left₀ _ hε2, smul_eq_mul, mul_div_cancel_left₀ _ hε2]
  rw [regularizedNegLog, regularizedNegLog, this, Real.log_mul hε2 (ha.trans hab).ne']
  ring

end AnalysisToolkit
