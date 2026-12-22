/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.Polar
public import AnalysisToolkit.Complex.WeakLaplacian
public import AnalysisToolkit.Complex.LogPotential
import AnalysisToolkit.Complex.Wirtinger.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Smooth radial kernels on the plane and their potentials

A *radial profile* `p : ℝ → ℝ` (variable `t = |z|²`) with support bound `b` is smooth, nonnegative,
constant near `0`, vanishes on `[b, ∞)` and has `∫₀ᵇ p = 1`. It gives

* the kernel `radialKernel p z = p(|z|²) / π`: smooth, nonnegative, of total mass `1`, supported in
  the disc of radius `√b`;
* the function `regularizedNegLog p b (|z|²)`, a smooth function on the plane equal to
  `-log |z|²` for `|z|² ≥ b`, with Laplacian `-4π radialKernel p`;
* the potential `radialPotential p b = -(4π)⁻¹ (log |z|² + regularizedNegLog p b (|z|²))`: it is
  nonnegative, vanishes for `|z|² ≥ b` and `Δ (radialPotential p b) = radialKernel p - δ₀`.

`Δ` is the standard Laplacian.

**Provenance.** `OrtegaCerdaMultipliers/Potential/Radial.lean` of MR1949832 (first written as
`BerndtssonOrtegaCerda/Potential/Radial.lean` of MR1340337; same author, Apache-2.0), where
`sFn p b` is `regularizedNegLog p b`, `gFn p` is `profileMean p` and `wFn p b` is
`-4π radialPotential p b`. The mass of the kernel is now computed with
`AnalysisToolkit.integral_comp_norm_sub_sq`; the distributional identity for the potential is
that of `Potential/Local.lean`.
-/

public section

open MeasureTheory Metric Set InnerProductSpace
open scoped Laplacian Real Topology

namespace AnalysisToolkit

@[expose] public section Definitions

/-- The standing hypotheses on a radial profile `p` (a function of `t = |z|²`) with support bound
`b`: smooth, nonnegative, zero on `[b, ∞)`, constant near and below `0` (so that `z ↦ p(|z|²)` and
the mean of `p` are smooth) and of mass `∫₀ᵇ p = 1`. -/
structure IsRadialProfile (p : ℝ → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  contDiff : ContDiff ℝ (⊤ : ℕ∞) p
  nonneg : ∀ t, 0 ≤ p t
  eq_zero_of_le : ∀ t, b ≤ t → p t = 0
  const_near_zero : ∃ c > 0, ∀ t < c, p t = p 0
  integral_eq_one : ∫ t in (0 : ℝ)..b, p t = 1

/-- The mean `∫₀¹ p(tu) du` of the profile `p` on `[0, t]`; for `t ≠ 0` it is `t⁻¹ ∫₀ᵗ p`.
Auxiliary: it is used to define `regularizedNegLog`. -/
noncomputable def profileMean (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, p (t * u)

/-- The smooth function `-log b + ∫ₜᵇ profileMean p`, which equals `-log t` for `t ≥ b`. As a
function of `z` through `t = |z|²` its Laplacian is `-4π radialKernel p`. Auxiliary: it is used to
define `radialPotential`. -/
noncomputable def regularizedNegLog (p : ℝ → ℝ) (b t : ℝ) : ℝ :=
  -Real.log b + ∫ τ in t..b, profileMean p τ

/-- The radial kernel `z ↦ p(|z|²) / π`, of total mass `1` when `p` is a radial profile. -/
noncomputable def radialKernel (p : ℝ → ℝ) (z : ℂ) : ℝ := p (‖z‖ ^ 2) / π

/-- The potential of `radialKernel p - δ₀`: the function
`-(4π)⁻¹ (log |z|² + regularizedNegLog p b (|z|²))`. It vanishes for `|z|² ≥ b` and
`Δ (radialPotential p b) = radialKernel p - δ₀` for the standard Laplacian. It is `≥ 0` off the
pole `z = 0`; at the pole its value is junk (`Real.log 0 = 0`), not `+∞`. -/
noncomputable def radialPotential (p : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℝ :=
  -(4 * π)⁻¹ * (Real.log (‖z‖ ^ 2) + regularizedNegLog p b (‖z‖ ^ 2))

end Definitions

/-! ### The mean of a profile -/

/-- `t * profileMean p t = ∫₀ᵗ p`, for every `t`. -/
private theorem mul_profileMean (p : ℝ → ℝ) (t : ℝ) :
    t * profileMean p t = ∫ τ in (0 : ℝ)..t, p τ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [profileMean, intervalIntegral.integral_comp_mul_left p ht, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ ht, one_mul, mul_zero, mul_one]

/-- `profileMean p t = t⁻¹ ∫₀ᵗ p` for `t ≠ 0`. -/
private theorem profileMean_eq_inv_mul (p : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    profileMean p t = t⁻¹ * ∫ τ in (0 : ℝ)..t, p τ := by
  rw [← mul_profileMean, inv_mul_cancel_left₀ ht]

/-- If `p = p 0` on `(-∞, c)`, then `profileMean p = p 0` on `(-∞, c)`. -/
theorem profileMean_eq_of_lt {p : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hpc : ∀ s < c, p s = p 0) {t : ℝ}
    (ht : t < c) : profileMean p t = p 0 := by
  rw [profileMean, intervalIntegral.integral_congr (g := fun _ ↦ p 0)]
  · simp
  · intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    apply hpc
    rcases le_or_gt t 0 with h | h
    · nlinarith [hu.1]
    · nlinarith [hu.2]

/-- The mean of a continuous antitone profile is antitone. -/
theorem antitone_profileMean {p : ℝ → ℝ} (hpa : Antitone p) (hpc : Continuous p) :
    Antitone (profileMean p) := fun _ _ hst ↦
  intervalIntegral.integral_mono_on zero_le_one
    ((hpc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((hpc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    fun _ hu ↦ hpa (mul_le_mul_of_nonneg_right hst hu.1)

private theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun t ↦ ∫ x in a..t, f x := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt, ?_⟩
  rwa [show deriv (fun t ↦ ∫ x in a..t, f x) = f from
    funext fun t ↦ hf.continuous.deriv_integral f a t]

namespace IsRadialProfile

variable {p : ℝ → ℝ} {b : ℝ}

/-- A radial profile is continuous. -/
theorem continuous (hp : IsRadialProfile p b) : Continuous p := hp.contDiff.continuous

/-- A support bound may be enlarged. -/
theorem mono (hp : IsRadialProfile p b) {B : ℝ} (hbB : b ≤ B) : IsRadialProfile p B := by
  refine ⟨hp.pos.trans_le hbB, hp.contDiff, hp.nonneg, fun t ht ↦ hp.eq_zero_of_le t (hbB.trans ht),
    hp.const_near_zero, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
    (hp.continuous.intervalIntegrable _ _) (hp.continuous.intervalIntegrable _ _),
    hp.integral_eq_one, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro t ht
    rw [uIcc_of_le hbB] at ht
    exact hp.eq_zero_of_le t ht.1

/-- The mass of the profile on `[0, t]` is `1` once `t ≥ b`. -/
private theorem integral_eq_one_of_le (hp : IsRadialProfile p b) {t : ℝ} (ht : b ≤ t) :
    ∫ τ in (0 : ℝ)..t, p τ = 1 := (hp.mono ht).integral_eq_one

/-- The mass of the profile on `[0, t]` is at most `1`. -/
private theorem integral_le_one (hp : IsRadialProfile p b) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, p τ ≤ 1 := by
  rw [← hp.integral_eq_one_of_le (le_max_left b t)]
  exact intervalIntegral.integral_mono_interval le_rfl ht (le_max_right b t)
    (ae_of_all _ hp.nonneg) (hp.continuous.intervalIntegrable _ _)

/-- The mean of a radial profile is smooth. -/
private theorem contDiff_profileMean (hp : IsRadialProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (profileMean p) := by
  obtain ⟨c, hc, hpc⟩ := hp.const_near_zero
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t c with htc | htc
  · apply (contDiffAt_const (c := p 0)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds htc] with s hs
    exact profileMean_eq_of_lt hc hpc hs
  · have ht : 0 < t := hc.trans_le htc
    have : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ s⁻¹ * ∫ τ in (0 : ℝ)..s, p τ) t :=
      (contDiffAt_inv ℝ ht.ne').mul (contDiff_primitive hp.contDiff 0).contDiffAt
    apply this.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact profileMean_eq_inv_mul p hs.ne'

/-- The mean of a radial profile is `t⁻¹` for `t ≥ b`. -/
theorem profileMean_of_ge (hp : IsRadialProfile p b) {t : ℝ} (ht : b ≤ t) :
    profileMean p t = t⁻¹ := by
  rw [profileMean_eq_inv_mul p (hp.pos.trans_le ht).ne', hp.integral_eq_one_of_le ht, mul_one]

/-- `profileMean p t ≤ t⁻¹` for `t > 0`. -/
theorem profileMean_le_inv (hp : IsRadialProfile p b) {t : ℝ} (ht : 0 < t) :
    profileMean p t ≤ t⁻¹ := by
  rw [profileMean_eq_inv_mul p ht.ne']
  exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) (hp.integral_le_one ht.le)

/-! ### The regularized logarithm -/

/-- The derivative of `regularizedNegLog p b` is `-profileMean p`. -/
private theorem hasDerivAt_regularizedNegLog (hp : IsRadialProfile p b) (t : ℝ) :
    HasDerivAt (regularizedNegLog p b) (-profileMean p t) t := by
  have h : regularizedNegLog p b = fun s ↦ -Real.log b - ∫ τ in b..s, profileMean p τ := by
    funext s
    rw [regularizedNegLog, intervalIntegral.integral_symm, sub_eq_add_neg]
  rw [h]
  exact (hp.contDiff_profileMean.continuous.integral_hasStrictDerivAt b t).hasDerivAt.const_sub _

private theorem deriv_regularizedNegLog (hp : IsRadialProfile p b) :
    deriv (regularizedNegLog p b) = fun t ↦ -profileMean p t :=
  funext fun t ↦ (hp.hasDerivAt_regularizedNegLog t).deriv

/-- `regularizedNegLog p b` is smooth. -/
theorem contDiff_regularizedNegLog (hp : IsRadialProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedNegLog p b) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hp.hasDerivAt_regularizedNegLog t).differentiableAt, ?_⟩
  rw [hp.deriv_regularizedNegLog]
  exact hp.contDiff_profileMean.neg

/-- For any `T ≥ b`, `regularizedNegLog p b t = -log T + ∫ₜᵀ profileMean p`. -/
private theorem regularizedNegLog_eq_of_le (hp : IsRadialProfile p b) {T : ℝ} (hT : b ≤ T) (t : ℝ) :
    regularizedNegLog p b t = -Real.log T + ∫ τ in t..T, profileMean p τ := by
  have hb := hp.pos
  have hg := hp.contDiff_profileMean.continuous
  rw [regularizedNegLog, ← intervalIntegral.integral_add_adjacent_intervals (a := t) (b := T)
    (c := b) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have : ∫ τ in T..b, profileMean p τ = Real.log (b / T) := by
    rw [intervalIntegral.integral_congr (g := fun τ ↦ τ⁻¹)]
    · exact integral_inv_of_pos (hb.trans_le hT) hb
    · intro τ hτ
      rw [uIcc_of_ge hT] at hτ
      exact hp.profileMean_of_ge hτ.1
  rw [this, Real.log_div hb.ne' (hb.trans_le hT).ne']
  ring

/-- `regularizedNegLog p b t = -log t` for `t ≥ b`. -/
theorem regularizedNegLog_of_ge (hp : IsRadialProfile p b) {t : ℝ} (ht : b ≤ t) :
    regularizedNegLog p b t = -Real.log t := by
  rw [hp.regularizedNegLog_eq_of_le ht t, intervalIntegral.integral_same, add_zero]

/-- `regularizedNegLog p b t ≤ -log t` for `t > 0`. -/
private theorem regularizedNegLog_le_neg_log (hp : IsRadialProfile p b) {t : ℝ} (ht : 0 < t) :
    regularizedNegLog p b t ≤ -Real.log t := by
  have htT : t ≤ max b t := le_max_right b t
  have hT : 0 < max b t := ht.trans_le htT
  rw [hp.regularizedNegLog_eq_of_le (le_max_left b t) t]
  have : ∫ τ in t..max b t, profileMean p τ ≤ ∫ τ in t..max b t, τ⁻¹ :=
    intervalIntegral.integral_mono_on htT
      (hp.contDiff_profileMean.continuous.intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_inv
        (fun x hx ↦ by rw [uIcc_of_le htT] at hx; exact (ht.trans_le hx.1).ne') continuousOn_id)
      (fun τ hτ ↦ hp.profileMean_le_inv (ht.trans_le hτ.1))
  rw [integral_inv_of_pos ht hT, Real.log_div hT.ne' ht.ne'] at this
  linarith

/-- Comparison of potentials: if the mean of `p₂` is at most that of `p₁` on `[t, ∞)`, then the same
holds for the regularized logarithms at `t`. -/
theorem regularizedNegLog_le_of_profileMean_le {p₁ p₂ : ℝ → ℝ} {b₁ b₂ : ℝ}
    (h₁ : IsRadialProfile p₁ b₁) (h₂ : IsRadialProfile p₂ b₂) {t : ℝ}
    (hg : ∀ τ, t ≤ τ → profileMean p₂ τ ≤ profileMean p₁ τ) :
    regularizedNegLog p₂ b₂ t ≤ regularizedNegLog p₁ b₁ t := by
  have hT : t ≤ max (max b₁ b₂) t := le_max_right _ _
  rw [h₁.regularizedNegLog_eq_of_le (le_max_of_le_left (le_max_left b₁ b₂)) t,
    h₂.regularizedNegLog_eq_of_le (le_max_of_le_left (le_max_right b₁ b₂)) t]
  exact add_le_add_right (intervalIntegral.integral_mono_on hT
    (h₂.contDiff_profileMean.continuous.intervalIntegrable _ _)
    (h₁.contDiff_profileMean.continuous.intervalIntegrable _ _) fun τ hτ ↦ hg τ hτ.1) _

/-! ### The kernel -/

/-- The radial kernel is smooth. -/
theorem contDiff_radialKernel (hp : IsRadialProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (radialKernel p) :=
  (hp.contDiff.comp (contDiff_norm_sq ℝ)).div_const π

/-- The radial kernel is nonnegative. -/
theorem radialKernel_nonneg (hp : IsRadialProfile p b) (z : ℂ) : 0 ≤ radialKernel p z :=
  div_nonneg (hp.nonneg _) Real.pi_pos.le

/-- The radial kernel vanishes for `|z|² ≥ b`. -/
theorem radialKernel_eq_zero (hp : IsRadialProfile p b) {z : ℂ} (hz : b ≤ ‖z‖ ^ 2) :
    radialKernel p z = 0 := by
  rw [radialKernel, hp.eq_zero_of_le _ hz, zero_div]

/-- The radial kernel vanishes for `|z| ≥ √b`. -/
theorem radialKernel_eq_zero_of_sqrt_le (hp : IsRadialProfile p b) {z : ℂ} (hz : √b ≤ ‖z‖) :
    radialKernel p z = 0 :=
  hp.radialKernel_eq_zero ((Real.sqrt_le_left (norm_nonneg z)).1 hz)

/-- The radial kernel has compact support. -/
theorem hasCompactSupport_radialKernel (hp : IsRadialProfile p b) :
    HasCompactSupport (radialKernel p) :=
  .intro (isCompact_closedBall (0 : ℂ) √b) fun z hz ↦
    hp.radialKernel_eq_zero_of_sqrt_le (le_of_lt (by simpa using hz))

/-- The radial kernel is integrable. -/
theorem integrable_radialKernel (hp : IsRadialProfile p b) : Integrable (radialKernel p) :=
  hp.contDiff_radialKernel.continuous.integrable_of_hasCompactSupport
    hp.hasCompactSupport_radialKernel

/-- The radial kernel has total mass `1`. -/
theorem integral_radialKernel (hp : IsRadialProfile p b) : ∫ z, radialKernel p z = 1 := by
  have h := integral_comp_norm_sub_sq 0 p
  simp only [sub_zero, smul_eq_mul] at h
  have h' : ∫ t in Ioi (0 : ℝ), p t = 1 := by
    rw [← hp.integral_eq_one, intervalIntegral.integral_of_le hp.pos.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht ↦ hp.eq_zero_of_le t ?_
    exact le_of_lt (not_le.1 fun hle ↦ ht.2 ⟨ht.1, hle⟩)
  simp only [radialKernel]
  rw [integral_div, h, h', mul_one, div_self Real.pi_ne_zero]

/-- The translates of the radial kernel have total mass `1`. -/
theorem integral_radialKernel_sub (hp : IsRadialProfile p b) (ζ : ℂ) :
    ∫ z, radialKernel p (z - ζ) = 1 := by
  rw [integral_sub_right_eq_self (radialKernel p) ζ, hp.integral_radialKernel]

/-! ### The Laplacian of the potential -/

/-- `Δ (regularizedNegLog p b (|z - ζ|²)) = -4π radialKernel p (z - ζ)`. -/
theorem laplacian_regularizedNegLog_norm_sub_sq (hp : IsRadialProfile p b) (ζ z : ℂ) :
    Δ (fun w : ℂ ↦ regularizedNegLog p b (‖w - ζ‖ ^ 2)) z = -(4 * π) * radialKernel p (z - ζ) := by
  have h4 : ∀ (f : ℂ → ℝ) (w : ℂ), Δ f w = 4 * ddbar f w := fun f w ↦ by rw [ddbar]; ring
  rw [h4, ddbar_comp_sub (fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) ζ z,
    ddbar_comp_norm_sq
      (hp.contDiff_regularizedNegLog.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    hp.deriv_regularizedNegLog, radialKernel]
  set t := ‖z - ζ‖ ^ 2
  have h1 : HasDerivAt (fun s ↦ s * profileMean p s)
      (1 * profileMean p t + t * deriv (profileMean p) t) t :=
    (hasDerivAt_id' t).mul
      (hp.contDiff_profileMean.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ s * profileMean p s) (p t) t := by
    rw [funext (mul_profileMean p)]
    exact (hp.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h3 := h1.unique h2
  rw [deriv.fun_neg, ← h3]
  field_simp
  ring

private theorem contDiff_regularizedNegLog_norm_sub_sq (hp : IsRadialProfile p b) (ζ : ℂ) :
    ContDiff ℝ 2 fun w : ℂ ↦ regularizedNegLog p b (‖w - ζ‖ ^ 2) :=
  (hp.contDiff_regularizedNegLog.of_le (WithTop.coe_le_coe.2 le_top)).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

/-- `∫ regularizedNegLog p b (|z - ζ|²) Δχ(z) = -4π ∫ radialKernel p (z - ζ) χ(z)`. -/
private theorem integral_regularizedNegLog_mul_laplacian (hp : IsRadialProfile p b) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, regularizedNegLog p b (‖z - ζ‖ ^ 2) * Δ χ z =
      -(4 * π) * ∫ z, radialKernel p (z - ζ) * χ z := by
  rw [integral_mul_laplacian_eq_integral_laplacian_mul isOpen_univ
    (hp.contDiff_regularizedNegLog_norm_sub_sq ζ).contDiffOn hχ hc (subset_univ _),
    ← integral_const_mul]
  congr 1
  funext z
  rw [hp.laplacian_regularizedNegLog_norm_sub_sq, mul_assoc]

/-! ### The potential -/

/-- The potential is nonnegative (off the pole). -/
theorem radialPotential_nonneg (hp : IsRadialProfile p b) {z : ℂ} (hz : z ≠ 0) :
    0 ≤ radialPotential p b z := by
  have : 0 < ‖z‖ ^ 2 := by positivity
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) ?_
  linarith [hp.regularizedNegLog_le_neg_log this]

/-- The potential vanishes for `|z|² ≥ b`. -/
theorem radialPotential_eq_zero (hp : IsRadialProfile p b) {z : ℂ} (hz : b ≤ ‖z‖ ^ 2) :
    radialPotential p b z = 0 := by
  rw [radialPotential, hp.regularizedNegLog_of_ge hz, add_neg_cancel, mul_zero]

/-- The potential vanishes for `|z| ≥ √b`. -/
theorem radialPotential_eq_zero_of_sqrt_le (hp : IsRadialProfile p b) {z : ℂ} (hz : √b ≤ ‖z‖) :
    radialPotential p b z = 0 :=
  hp.radialPotential_eq_zero ((Real.sqrt_le_left (norm_nonneg z)).1 hz)

/-- The potential is smooth off the pole. -/
theorem contDiffOn_radialPotential (hp : IsRadialProfile p b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialPotential p b) {0}ᶜ := by
  intro z (hz : z ≠ 0)
  apply ContDiffAt.contDiffWithinAt
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  exact contDiffAt_const.mul (((Real.contDiffAt_log.2 (by positivity)).comp z hn).add
    (hp.contDiff_regularizedNegLog.contDiffAt.comp z hn))

/-- `Δ (radialPotential p b) = radialKernel p` off the pole. -/
theorem laplacian_radialPotential (hp : IsRadialProfile p b) {z : ℂ} (hz : z ≠ 0) :
    Δ (radialPotential p b) z = radialKernel p z := by
  have hn : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) z :=
    (Real.contDiffAt_log.2 (by positivity)).comp z hn
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) z :=
    (hp.contDiff_regularizedNegLog.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).comp z hn
  have h3 : Δ (fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) z = -(4 * π) * radialKernel p z := by
    simpa using hp.laplacian_regularizedNegLog_norm_sub_sq 0 z
  have h0 : Δ (fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) z = 0 := by
    have := ddbar_log_norm_sq hz
    rw [ddbar] at this
    linarith
  have h12 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) +
      fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) z := h1.add h2
  rw [show radialPotential p b = (-(4 * π)⁻¹) • ((fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) +
      fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) from rfl,
    laplacian_smul _ h12, h1.laplacian_add h2, h0, h3, smul_eq_mul]
  field_simp
  ring

/-- Away from a disc around the pole the potential is bounded. -/
theorem exists_radialPotential_le (hp : IsRadialProfile p b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z : ℂ, η ≤ ‖z‖ → radialPotential p b z ≤ C := by
  have hcont : ContinuousOn (radialPotential p b) (closedBall 0 √b \ ball 0 η) :=
    hp.contDiffOn_radialPotential.continuousOn.mono fun z hz (h0 : z = 0) ↦
      hz.2 (by simpa [h0] using hη)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ _).diff isOpen_ball).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, fun z hz ↦ ?_⟩
  rcases le_or_gt √b ‖z‖ with h | h
  · rw [hp.radialPotential_eq_zero_of_sqrt_le h]
    exact le_max_right _ _
  · have := hC z ⟨by simpa using h.le, by simpa using hz⟩
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- The potential is integrable. -/
theorem integrable_radialPotential (hp : IsRadialProfile p b) :
    Integrable (radialPotential p b) := by
  have hlog : LocallyIntegrable fun z : ℂ ↦ Real.log (‖z‖ ^ 2) := by
    have h := (TauCeti.locallyIntegrable_log_norm_sub (μ := volume) (0 : ℂ)).smul (2 : ℝ)
    convert h using 1
    funext z
    simp [Real.log_pow]
  have hreg : Continuous fun z : ℂ ↦ regularizedNegLog p b (‖z‖ ^ 2) :=
    hp.contDiff_regularizedNegLog.continuous.comp (continuous_norm.pow 2)
  have h : LocallyIntegrable (radialPotential p b) :=
    (hlog.add hreg.locallyIntegrable).smul (-(4 * π)⁻¹)
  refine (h.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) √b))
    |>.integrable_of_forall_notMem_eq_zero fun z hz ↦ ?_
  exact hp.radialPotential_eq_zero_of_sqrt_le (le_of_lt (by simpa using hz))

/-- **`Δ G(· - ζ) = k(· - ζ) - δ_ζ`** in the sense of distributions, for the potential `G` and the
kernel `k` of a radial profile. -/
theorem integral_radialPotential_mul_laplacian (hp : IsRadialProfile p b) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, radialPotential p b (z - ζ) * Δ χ z = (∫ z, radialKernel p (z - ζ) * χ z) - χ ζ := by
  have hΔc := hχ.continuous_laplacian
  have hΔs := hc.laplacian
  have hlogint : Integrable fun z ↦ Real.log (‖z - ζ‖ ^ 2) * Δ χ z := by
    have h : LocallyIntegrable fun z : ℂ ↦ Real.log (‖z - ζ‖ ^ 2) := by
      have h := (TauCeti.locallyIntegrable_log_norm_sub (μ := volume) ζ).smul (2 : ℝ)
      convert h using 1
      funext z
      simp [Real.log_pow, norm_sub_rev]
    simpa only [smul_eq_mul] using h.integrable_smul_right_of_hasCompactSupport hΔc hΔs
  have hSint : Integrable fun z ↦ regularizedNegLog p b (‖z - ζ‖ ^ 2) * Δ χ z :=
    ((hp.contDiff_regularizedNegLog_norm_sub_sq ζ).continuous.mul
      hΔc).integrable_of_hasCompactSupport hΔs.mul_left
  have e : (fun z ↦ radialPotential p b (z - ζ) * Δ χ z) = fun z ↦
      -(4 * π)⁻¹ * (Real.log (‖z - ζ‖ ^ 2) * Δ χ z +
        regularizedNegLog p b (‖z - ζ‖ ^ 2) * Δ χ z) := by
    funext z
    rw [radialPotential]
    ring
  rw [e, integral_const_mul, integral_add hlogint hSint,
    integral_log_norm_sub_sq_mul_laplacian hχ hc ζ,
    hp.integral_regularizedNegLog_mul_laplacian hχ hc ζ]
  field_simp
  ring

end IsRadialProfile

end AnalysisToolkit
