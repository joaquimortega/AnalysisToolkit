/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.LogPotential
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The global potential kernel on the plane

A kernel `K(z, ζ)` with `Δ_z K(·, ζ) = δ_ζ` (standard Laplacian) which decays fast in `ζ`, so that
`∫ K(z, ζ) dμ(ζ)` converges for measures `μ` of infinite mass. The kernel of the unit disc is in
`AnalysisToolkit.Weights.GlobalPotentialDisc`.

* `AnalysisToolkit.planarPotentialKernel`: `(2π)⁻¹ log |z - ζ|` minus, for `|ζ| ≥ 1`, its harmonic
  Taylor polynomial of degree `2` at `z = 0`; it is `O(|z/ζ|³)`
  (`AnalysisToolkit.abs_planarPotentialKernel_le`).
* `AnalysisToolkit.locallyIntegrable_planarPotential`,
  `AnalysisToolkit.integral_planarPotential_mul_laplacian`: **potentials on the plane**: if
  `∫ (1 + |ζ|)⁻³ dμ < ∞`, then `z ↦ ∫ K(z, ζ) dμ(ζ)` is locally integrable and its Laplacian is
  `μ`.

A measure which is only locally finite need not satisfy this growth condition; no potential is
constructed here for such measures.

**Provenance.** The kernel and its estimate are those of
`OrtegaCerdaMultipliers/Potential/GlobalKernels.lean` of MR1949832 (`kPlane`; same author,
Apache-2.0). The potential on the plane is new.
-/

public section

open MeasureTheory Metric Set InnerProductSpace
open scoped ENNReal Laplacian Real

namespace AnalysisToolkit

@[expose] public section Definitions

/-- The potential kernel of the plane: `(4π)⁻¹ log |z - ζ|²`, corrected for `|ζ| ≥ 1` by
`-(2π)⁻¹ (log |ζ| - Re (z/ζ) - Re (z²/2ζ²))`. It satisfies `Δ_z K(·, ζ) = δ_ζ` for the standard
Laplacian. At `z = ζ` the value is junk (`Real.log 0 = 0`), not `-∞`. -/
noncomputable def planarPotentialKernel (z ζ : ℂ) : ℝ :=
  (4 * π)⁻¹ * Real.log (‖z - ζ‖ ^ 2) -
    (2 * π)⁻¹ * (if 1 ≤ ‖ζ‖ then Real.log ‖ζ‖ - (z / ζ).re - (z ^ 2 / (2 * ζ ^ 2)).re else 0)

/-- The potential `∫ K(z, ζ) dμ(ζ)` of a measure on the plane, `K = planarPotentialKernel`. It is
`0` by convention at the points `z` where the integral does not converge. -/
noncomputable def planarPotential (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ ζ, planarPotentialKernel z ζ ∂μ

end Definitions

variable {χ : ℂ → ℝ}

/-! ### The plane -/

/-- `Δ_z K(·, ζ) = δ_ζ` for the potential kernel of the plane. -/
theorem integral_planarPotentialKernel_mul_laplacian (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, planarPotentialKernel z ζ * Δ χ z = χ ζ := by
  set H : ℂ → ℝ := fun z ↦
    if 1 ≤ ‖ζ‖ then Real.log ‖ζ‖ - (z / ζ).re - (z ^ 2 / (2 * ζ ^ 2)).re else 0 with hH
  have hharm : HarmonicOnNhd H univ := by
    intro z _
    by_cases h : 1 ≤ ‖ζ‖
    · have h1 : AnalyticAt ℂ (fun z : ℂ ↦ z / ζ + z ^ 2 / (2 * ζ ^ 2)) z :=
        (analyticAt_id.div_const).add ((analyticAt_id.pow 2).div_const)
      have h2 : H = (fun _ ↦ Real.log ‖ζ‖) - fun z ↦ (z / ζ + z ^ 2 / (2 * ζ ^ 2)).re := by
        funext w
        simp only [hH, ite_eq_left h, Pi.sub_apply, Complex.add_re, sub_sub]
      rw [h2]
      exact (harmonicAt_const _).sub h1.harmonicAt_re
    · have h2 : H = fun _ ↦ 0 := funext fun w ↦ ite_eq_right h
      rw [h2]
      exact harmonicAt_const _
  have hlog : Integrable fun z ↦ Real.log (‖z - ζ‖ ^ 2) * Δ χ z := by
    have h : LocallyIntegrable fun z : ℂ ↦ Real.log (‖z - ζ‖ ^ 2) := by
      have h := (TauCeti.locallyIntegrable_log_norm_sub (μ := volume) ζ).smul (2 : ℝ)
      convert h using 1
      funext z
      simp [Real.log_pow, norm_sub_rev]
    simpa only [smul_eq_mul] using
      h.integrable_smul_right_of_hasCompactSupport hχ.continuous_laplacian hc.laplacian
  have hHc : Continuous H := continuousOn_univ.1 hharm.contDiffOn.continuousOn
  have hHi : Integrable fun z ↦ H z * Δ χ z :=
    (hHc.mul hχ.continuous_laplacian).integrable_of_hasCompactSupport hc.laplacian.mul_left
  have h0 : ∫ z, H z * Δ χ z = 0 := by
    simpa only [smul_eq_mul, mul_comm (Δ χ _)] using
      integral_laplacian_smul_eq_zero_of_harmonicOnNhd (μ := volume) isOpen_univ hharm hχ hc
        (subset_univ _)
  have e : (fun z ↦ planarPotentialKernel z ζ * Δ χ z) = fun z ↦
      (4 * π)⁻¹ * (Real.log (‖z - ζ‖ ^ 2) * Δ χ z) - (2 * π)⁻¹ * (H z * Δ χ z) := by
    funext z
    simp only [planarPotentialKernel, hH]
    ring
  rw [e, integral_sub (hlog.const_mul _) (hHi.const_mul _), integral_const_mul,
    integral_const_mul, h0, integral_log_norm_sub_sq_mul_laplacian hχ hc, mul_zero, sub_zero]
  field_simp

/-- Decay of the potential kernel of the plane: `|K(z, ζ)| ≤ (3π)⁻¹ |z/ζ|³` for `|ζ| ≥ 1` and
`|z| ≤ |ζ|/2`. -/
theorem abs_planarPotentialKernel_le {z ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (hzζ : 2 * ‖z‖ ≤ ‖ζ‖) :
    |planarPotentialKernel z ζ| ≤ (3 * π)⁻¹ * (‖z‖ / ‖ζ‖) ^ 3 := by
  have hζn : 0 < ‖ζ‖ := one_pos.trans_le hζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hζn
  set w := z / ζ with hw
  have hwn : ‖w‖ = ‖z‖ / ‖ζ‖ := norm_div z ζ
  have hw2 : ‖w‖ ≤ 1 / 2 := by
    rw [hwn, div_le_iff₀ hζn]
    linarith
  have hw1 : ‖w‖ < 1 := by linarith
  have h1w : 1 - w ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.1 h, norm_one] at hw1
    exact lt_irrefl _ hw1
  have hnorm : ‖z - ζ‖ = ‖ζ‖ * ‖1 - w‖ := by
    rw [show z - ζ = -ζ * (1 - w) by rw [hw]; field_simp; ring, norm_mul, norm_neg]
  have hk : planarPotentialKernel z ζ =
      (2 * π)⁻¹ * (Complex.log (1 - w) + w + w ^ 2 / 2).re := by
    rw [planarPotentialKernel, ite_eq_left hζ, hnorm, mul_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      show z ^ 2 / (2 * ζ ^ 2) = w ^ 2 / 2 by rw [hw]; field_simp, ← hw]
    simp only [Complex.add_re, Complex.log_re, show (w ^ 2 / 2).re = (w ^ 2).re / 2 from
      Complex.div_ofNat_re _ 2]
    push_cast
    field_simp
    ring
  have htail : ‖Complex.log (1 - w) + w + w ^ 2 / 2‖ ≤ 2 / 3 * ‖w‖ ^ 3 := by
    have h := Complex.norm_log_sub_logTaylor_le 2 (z := -w) (by rwa [norm_neg])
    have e : Complex.logTaylor 3 (-w) = -w - w ^ 2 / 2 := by
      simp [Complex.logTaylor, Finset.sum_range_succ]
      ring
    rw [e, norm_neg, ← sub_eq_add_neg] at h
    rw [show Complex.log (1 - w) + w + w ^ 2 / 2 =
      Complex.log (1 - w) - (-w - w ^ 2 / 2) by ring]
    refine h.trans ?_
    have h2 : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc ‖w‖ ^ (2 + 1) * (1 - ‖w‖)⁻¹ / ((2 : ℕ) + 1) ≤ ‖w‖ ^ 3 * 2 / 3 := by
          norm_num only
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
            (by norm_num)
      _ = 2 / 3 * ‖w‖ ^ 3 := by ring
  rw [hk, abs_mul, abs_of_pos (by positivity), ← hwn]
  calc (2 * π)⁻¹ * |(Complex.log (1 - w) + w + w ^ 2 / 2).re|
      ≤ (2 * π)⁻¹ * (2 / 3 * ‖w‖ ^ 3) := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans htail
    _ = (3 * π)⁻¹ * ‖w‖ ^ 3 := by
        field_simp

/-! ### Potentials on the plane -/

/-- The potential kernel of the plane is measurable. -/
theorem measurable_planarPotentialKernel :
    Measurable (Function.uncurry planarPotentialKernel) := by
  unfold Function.uncurry planarPotentialKernel
  refine (by fun_prop : Measurable fun p : ℂ × ℂ ↦
    (4 * π)⁻¹ * Real.log (‖p.1 - p.2‖ ^ 2)).sub (measurable_const.mul ?_)
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

/-- Bound of the potential kernel by its logarithmic singularity, for `z` and `ζ` bounded. -/
private theorem abs_planarPotentialKernel_le_add_log {z ζ : ℂ} {r R : ℝ} (hR1 : 1 ≤ R)
    (hz : ‖z‖ ≤ r) (hζ : ‖ζ‖ ≤ R) :
    |planarPotentialKernel z ζ| ≤
      (2 * π)⁻¹ * (Real.log R + r + r ^ 2 / 2 + |Real.log ‖z - ζ‖|) := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  set H : ℝ := if 1 ≤ ‖ζ‖ then Real.log ‖ζ‖ - (z / ζ).re - (z ^ 2 / (2 * ζ ^ 2)).re else 0
    with hH
  have hHB : |H| ≤ Real.log R + r + r ^ 2 / 2 := by
    by_cases h : 1 ≤ ‖ζ‖
    · rw [hH, ite_eq_left h]
      have h1 : |Real.log ‖ζ‖| ≤ Real.log R := by
        rw [abs_of_nonneg (Real.log_nonneg h)]
        exact Real.log_le_log (one_pos.trans_le h) hζ
      have h2 : |(z / ζ).re| ≤ r := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div]
        exact (div_le_self (norm_nonneg _) h).trans hz
      have h3 : |(z ^ 2 / (2 * ζ ^ 2)).re| ≤ r ^ 2 / 2 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_two]
        refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz 2) two_pos ?_
        exact le_mul_of_one_le_right zero_le_two (one_le_pow₀ h)
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    · rw [hH, ite_eq_right h, abs_zero]
      have := Real.log_nonneg hR1
      positivity
  have e : planarPotentialKernel z ζ = (2 * π)⁻¹ * (Real.log ‖z - ζ‖ - H) := by
    rw [planarPotentialKernel, Real.log_pow, ← hH]
    push_cast
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
  rw [add_comm _ |Real.log ‖z - ζ‖|]
  exact add_le_add le_rfl hHB

/-- Decay in `ζ` of the potential kernel, uniformly for `|z| ≤ r`. -/
private theorem abs_planarPotentialKernel_le_decay {z ζ : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r)
    (hζ1 : 1 ≤ ‖ζ‖) (hζ : 2 * r ≤ ‖ζ‖) :
    |planarPotentialKernel z ζ| ≤ (3 * π)⁻¹ * (2 * r) ^ 3 * (1 + ‖ζ‖)⁻¹ ^ 3 := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have h2 : 2 * ‖z‖ ≤ ‖ζ‖ := (mul_le_mul_of_nonneg_left hz zero_le_two).trans hζ
  refine (abs_planarPotentialKernel_le hζ1 h2).trans ?_
  rw [mul_assoc, ← mul_pow (2 * r)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (one_pos.trans_le hζ1) (by positivity)]
  calc ‖z‖ * (1 + ‖ζ‖) ≤ r * (2 * ‖ζ‖) := mul_le_mul hz (by linarith) (by positivity) hr
    _ = 2 * r * ‖ζ‖ := by ring

/-- Integrability and bound of the integral from a pointwise integrable majorant. -/
private theorem integrableOn_and_setIntegral_abs_le {f g : ℂ → ℝ} {s : Set ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict s)) (hg : IntegrableOn g s)
    (h : ∀ᵐ z ∂(volume.restrict s), |f z| ≤ g z) :
    IntegrableOn f s ∧ ∫ z in s, |f z| ≤ ∫ z in s, g z := by
  have hint : IntegrableOn f s := hg.mono' hm h
  exact ⟨hint, integral_mono_ae hint.abs hg h⟩

/-- The `L¹` bound on a disc when `ζ` stays in a bounded set, from the logarithmic
singularity. -/
private theorem integrableOn_and_setIntegral_abs_planarPotentialKernel_le_of_le {ζ : ℂ}
    {r r' R M : ℝ} (hR1 : 1 ≤ R) (hr' : 0 ≤ r') (hnorm : ∀ z ∈ closedBall (0 : ℂ) r, ‖z‖ ≤ r')
    (hζ : ‖ζ‖ ≤ R) (hlog : IntegrableOn (fun z : ℂ ↦ |Real.log ‖z - ζ‖|) (closedBall 0 r))
    (hM : ∫ z in closedBall (0 : ℂ) r, |Real.log ‖z - ζ‖| ≤ M) :
    IntegrableOn (fun z ↦ planarPotentialKernel z ζ) (closedBall 0 r) ∧
      ∫ z in closedBall (0 : ℂ) r, |planarPotentialKernel z ζ| ≤ (2 * π)⁻¹ *
        ((Real.log R + r' + r' ^ 2 / 2) * volume.real (closedBall (0 : ℂ) r) + M) := by
  set B := Real.log R + r' + r' ^ 2 / 2
  have : 0 ≤ B := by
    have := Real.log_nonneg hR1
    positivity
  have hconst : IntegrableOn (fun _ : ℂ ↦ B) (closedBall (0 : ℂ) r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hm : AEStronglyMeasurable (fun z ↦ planarPotentialKernel z ζ)
      (volume.restrict (closedBall (0 : ℂ) r)) :=
    measurable_planarPotentialKernel.of_uncurry_right.aestronglyMeasurable
  have hmaj : IntegrableOn (fun z : ℂ ↦ (2 * π)⁻¹ * (B + |Real.log ‖z - ζ‖|))
      (closedBall 0 r) := (hconst.add hlog).const_mul _
  obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_abs_le hm hmaj
    ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦
      abs_planarPotentialKernel_le_add_log hR1 (hnorm z hz) hζ)
  refine ⟨hint, hle.trans ?_⟩
  rw [integral_const_mul, integral_add hconst hlog, setIntegral_const, smul_eq_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) (by positivity)

/-- **Local `L¹` bound**: for every `r` there is `C` with
`∫_{|z| ≤ r} |K(z, ζ)| dz ≤ C (1 + |ζ|)⁻³` for every `ζ`. -/
theorem exists_setIntegral_abs_planarPotentialKernel_le (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ,
      IntegrableOn (fun z ↦ planarPotentialKernel z ζ) (closedBall 0 r) ∧
        ∫ z in closedBall (0 : ℂ) r, |planarPotentialKernel z ζ| ≤ C * (1 + ‖ζ‖)⁻¹ ^ 3 := by
  set r' := max r 0
  have : 0 ≤ r' := le_max_right _ _
  set R := max 1 (2 * r')
  have hR1 : 1 ≤ R := le_max_left _ _
  obtain ⟨M, hM⟩ := exists_setIntegral_abs_log_norm_sub_le (μ := volume)
    (isCompact_closedBall (0 : ℂ) r) (isCompact_closedBall (0 : ℂ) R)
  set V := volume.real (closedBall (0 : ℂ) r)
  have : 0 ≤ V := measureReal_nonneg
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (hM 0 (mem_closedBall_self (zero_le_one.trans hR1))).2
  set B := Real.log R + r' + r' ^ 2 / 2
  have : 0 ≤ B := by
    have := Real.log_nonneg hR1
    positivity
  refine ⟨(2 * π)⁻¹ * (B * V + M) * (1 + R) ^ 3 + (3 * π)⁻¹ * (2 * r') ^ 3 * V,
    by positivity, fun ζ ↦ ?_⟩
  have : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hm : AEStronglyMeasurable (fun z ↦ planarPotentialKernel z ζ)
      (volume.restrict (closedBall (0 : ℂ) r)) :=
    measurable_planarPotentialKernel.of_uncurry_right.aestronglyMeasurable
  have hnorm : ∀ z ∈ closedBall (0 : ℂ) r, ‖z‖ ≤ r' := fun z hz ↦
    (mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _)
  have hconst : ∀ c : ℝ, IntegrableOn (fun _ : ℂ ↦ c) (closedBall (0 : ℂ) r) := fun c ↦
    integrableOn_const measure_closedBall_lt_top.ne
  rcases le_or_gt ‖ζ‖ R with hζ | hζ
  · obtain ⟨hζi, hζM⟩ := hM ζ (mem_closedBall_zero_iff.2 hζ)
    obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_abs_planarPotentialKernel_le_of_le
      hR1 (le_max_right _ _) hnorm hζ hζi.abs hζM
    refine ⟨hint, hle.trans ?_⟩
    have h1 : 1 ≤ (1 + R) ^ 3 * (1 + ‖ζ‖)⁻¹ ^ 3 := by
      rw [← mul_pow, ← div_eq_mul_inv]
      exact one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith))
    calc (2 * π)⁻¹ * (B * V + M)
        ≤ (2 * π)⁻¹ * (B * V + M) * ((1 + R) ^ 3 * (1 + ‖ζ‖)⁻¹ ^ 3) :=
          le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (by positivity)
  · obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_abs_le hm
      (hconst ((3 * π)⁻¹ * (2 * r') ^ 3 * (1 + ‖ζ‖)⁻¹ ^ 3))
      ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦
        abs_planarPotentialKernel_le_decay (hnorm z hz) (hR1.trans hζ.le)
          ((le_max_right _ _).trans hζ.le))
    refine ⟨hint, hle.trans ?_⟩
    rw [setIntegral_const, smul_eq_mul]
    calc V * ((3 * π)⁻¹ * (2 * r') ^ 3 * (1 + ‖ζ‖)⁻¹ ^ 3)
        = (3 * π)⁻¹ * (2 * r') ^ 3 * V * (1 + ‖ζ‖)⁻¹ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Under the condition `∫ (1 + |ζ|)⁻³ dμ < ∞` the measure `μ` is finite on compact sets. -/
private theorem isFiniteMeasureOnCompacts_of_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖)⁻¹ ^ 3) ∂μ < ∞) : IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  set c : ℝ := (1 + max C 0)⁻¹ ^ 3
  have hc : 0 < c := by positivity
  have hle : ∀ ζ ∈ K, ENNReal.ofReal c ≤ ENNReal.ofReal ((1 + ‖ζ‖)⁻¹ ^ 3) := fun ζ hζ ↦ by
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 3)
    exact inv_anti₀ (by positivity) (add_le_add le_rfl ((hC ζ hζ).trans (le_max_left _ _)))
  have h : ENNReal.ofReal c * μ K < ∞ := by
    rw [← setLIntegral_const]
    exact ((setLIntegral_mono' hK.measurableSet hle).trans (setLIntegral_le_lintegral _ _)).trans_lt
      hfin
  exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.2 hc).ne'

/-- If `∫ (1 + |ζ|)⁻³ dμ < ∞`, the potential kernel of the plane is integrable on
`{|z| ≤ r} × ℂ` for `dz dμ(ζ)`. -/
theorem integrable_uncurry_planarPotentialKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖)⁻¹ ^ 3) ∂μ < ∞) (r : ℝ) :
    Integrable (Function.uncurry planarPotentialKernel)
      ((volume.restrict (closedBall (0 : ℂ) r)).prod μ) := by
  have := isFiniteMeasureOnCompacts_of_lintegral hfin
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_abs_planarPotentialKernel_le r
  refine ⟨measurable_planarPotentialKernel.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_prod_symm _ measurable_planarPotentialKernel.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono (g := fun ζ ↦
    ENNReal.ofReal C * ENNReal.ofReal ((1 + ‖ζ‖)⁻¹ ^ 3)) fun ζ ↦ ?_) ?_
  · obtain ⟨hi, hb⟩ := hC ζ
    simp only [Function.uncurry_apply_pair]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hb)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- **Potentials on the plane.** If `∫ (1 + |ζ|)⁻³ dμ < ∞`, then `planarPotential μ` is locally
integrable. -/
theorem locallyIntegrable_planarPotential {μ : Measure ℂ}
    (hfin : ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖)⁻¹ ^ 3) ∂μ < ∞) :
    LocallyIntegrable (planarPotential μ) := by
  have := isFiniteMeasureOnCompacts_of_lintegral hfin
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have h : IntegrableOn (planarPotential μ) (closedBall 0 r) :=
    (integrable_uncurry_planarPotentialKernel hfin r).integral_prod_left
  exact h.mono_set hr

/-- **`Δ (planarPotential μ) = μ`** on the plane, in the sense of distributions, whenever
`∫ (1 + |ζ|)⁻³ dμ < ∞`. -/
theorem integral_planarPotential_mul_laplacian {μ : Measure ℂ}
    (hfin : ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖)⁻¹ ^ 3) ∂μ < ∞)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, planarPotential μ z * Δ χ z = ∫ ζ, χ ζ ∂μ := by
  have := isFiniteMeasureOnCompacts_of_lintegral hfin
  obtain ⟨r, hsub⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hzero : ∀ z, z ∉ closedBall (0 : ℂ) r → Δ χ z = 0 := fun z hz ↦
    TauCeti.laplacian_of_notMem_tsupport fun h ↦ hz (hsub h)
  obtain ⟨B, hB⟩ := hχ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  have hint : Integrable (Function.uncurry fun z ζ ↦ planarPotentialKernel z ζ * Δ χ z)
      ((volume.restrict (closedBall (0 : ℂ) r)).prod μ) :=
    (integrable_uncurry_planarPotentialKernel hfin r).mul_bdd (c := B)
      (hχ.continuous_laplacian.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p ↦ hB p.1)
  have h1 : ∫ z, planarPotential μ z * Δ χ z =
      ∫ z in closedBall (0 : ℂ) r, ∫ ζ, planarPotentialKernel z ζ * Δ χ z ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) r)
      fun z hz ↦ by rw [hzero z hz, mul_zero]]
    simp only [planarPotential, integral_mul_const]
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hzero z hz, mul_zero],
    integral_planarPotentialKernel_mul_laplacian hχ hc ζ]

end AnalysisToolkit
