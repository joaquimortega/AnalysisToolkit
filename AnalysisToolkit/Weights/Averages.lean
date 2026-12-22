/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Weights.Mollifier
public import AnalysisToolkit.Weights.Subharmonic

/-!
# Averages of a subharmonic weight against radial kernels

Let `(φ, μ)` be a continuous subharmonic weight on the open set `Ω ⊆ ℂ`
(`IsSubharmonicWeight`, `Δφ = μ`), let `k = radialKernel p` with potential
`G = radialPotential p b`, and suppose that the closed disc of radius `√b` around `z` lies in `Ω`.

* `AnalysisToolkit.IsSubharmonicWeight.measure_singleton`: `μ {z} = 0`.
* `AnalysisToolkit.IsSubharmonicWeight.integrable_radialPotential_sub`: `G (· - z)` is
  `μ`-integrable.
* `AnalysisToolkit.IsSubharmonicWeight.integral_radialKernel_mul_sub`:
  `∫ k (w - z) φ w dw - φ z = ∫ G (ζ - z) dμ ζ`.
* `AnalysisToolkit.IsSubharmonicWeight.le_integral_radialKernel_mul`: `φ z` is at most its average.

**Provenance.** The argument (difference of two potentials, then shrinking the inner radius) is that
of `conv_planeProfile_bounds` in `BeurlingDensity/Regularization/RadialAux.lean` of MR1655834 (same
author, Apache-2.0), which states two-sided bounds for entire weights; here the limit is identified
by monotone convergence, on an arbitrary open set.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Laplacian Real Topology

namespace AnalysisToolkit

/-- A continuous function on a compact disc, zero outside it, is integrable for a measure which is
finite on the disc. -/
private theorem integrable_of_eq_zero_off_closedBall {μ : Measure ℂ} {f : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hf : Continuous f) (h0 : ∀ ζ, ζ ∉ closedBall z r → f ζ = 0) (hμ : μ (closedBall z r) < ∞) :
    Integrable f μ := by
  have : IsFiniteMeasure (μ.restrict (closedBall z r)) := isFiniteMeasure_restrict.2 hμ.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hf.continuousOn
  have h : IntegrableOn f (closedBall z r) μ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_closedBall).mono fun ζ hζ ↦ hC ζ hζ)
  exact h.integrable_of_forall_notMem_eq_zero h0

namespace IsRadialProfile

variable {p q : ℝ → ℝ} {b c : ℝ}

/-- The difference of the potentials of two radial kernels, `regularized` at the pole. -/
private theorem difference (hp : IsRadialProfile p b) (hq : IsRadialProfile q c) (hcb : c ≤ b) :
    ∃ H : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ (∀ x, √b < ‖x‖ → H x = 0) ∧
      (∀ x, x ≠ 0 → H x = radialPotential p b x - radialPotential q c x) ∧
      (∀ x, Δ H x = radialKernel p x - radialKernel q x) ∧
      (∀ x, H x = -(4 * π)⁻¹ *
        (regularizedNegLog p b (‖x‖ ^ 2) - regularizedNegLog q c (‖x‖ ^ 2))) := by
  refine ⟨fun x ↦ -(4 * π)⁻¹ *
    (regularizedNegLog p b (‖x‖ ^ 2) - regularizedNegLog q c (‖x‖ ^ 2)), ?_, fun x hx ↦ ?_,
    fun x _ ↦ by rw [radialPotential, radialPotential]; ring, fun x ↦ ?_, fun x ↦ rfl⟩
  · exact contDiff_const.mul ((hp.contDiff_regularizedNegLog.comp (contDiff_norm_sq ℝ)).sub
      (hq.contDiff_regularizedNegLog.comp (contDiff_norm_sq ℝ)))
  · dsimp only
    have h : b ≤ ‖x‖ ^ 2 := (Real.sqrt_le_left (norm_nonneg x)).1 hx.le
    rw [hp.regularizedNegLog_of_ge h, hq.regularizedNegLog_of_ge (hcb.trans h), sub_self, mul_zero]
  · have h2 : ∀ {r : ℝ → ℝ} {d : ℝ}, IsRadialProfile r d →
        ContDiffAt ℝ 2 (fun w : ℂ ↦ regularizedNegLog r d (‖w‖ ^ 2)) x := fun hr ↦
      ((hr.contDiff_regularizedNegLog.of_le (WithTop.coe_le_coe.2 le_top)).comp
        (contDiff_norm_sq ℝ)).contDiffAt
    have h3 : ∀ {r : ℝ → ℝ} {d : ℝ}, IsRadialProfile r d →
        Δ (fun w : ℂ ↦ regularizedNegLog r d (‖w‖ ^ 2)) x = -(4 * π) * radialKernel r x :=
      fun hr ↦ by simpa using hr.laplacian_regularizedNegLog_norm_sub_sq 0 x
    have h4 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) -
        fun w : ℂ ↦ regularizedNegLog q c (‖w‖ ^ 2)) x := (h2 hp).sub (h2 hq)
    rw [show (fun w : ℂ ↦ -(4 * π)⁻¹ *
        (regularizedNegLog p b (‖w‖ ^ 2) - regularizedNegLog q c (‖w‖ ^ 2))) =
          (-(4 * π)⁻¹) • ((fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) -
            fun w : ℂ ↦ regularizedNegLog q c (‖w‖ ^ 2)) from rfl,
      InnerProductSpace.laplacian_smul _ h4, (h2 hp).laplacian_sub (h2 hq), h3 hp, h3 hq,
      smul_eq_mul]
    field_simp
    ring

/-- The statement on averages, with the fields of `IsSubharmonicWeight` as hypotheses. -/
private theorem averages (hp : IsRadialProfile p b) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : ContinuousOn φ Ω)
    (hμ : ∀ K ⊆ Ω, IsCompact K → μ K < ∞)
    (hlap : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ w, φ w * Δ χ w = ∫ w, χ w ∂μ)
    {z : ℂ} (hz : closedBall z √b ⊆ Ω) :
    μ {z} = 0 ∧ Integrable (fun ζ ↦ radialPotential p b (ζ - z)) μ ∧
      (∫ w, radialKernel p (w - z) * φ w) - φ z = ∫ ζ, radialPotential p b (ζ - z) ∂μ := by
  have hb := hp.pos
  have hsqb : 0 < √b := Real.sqrt_pos.2 hb
  have hzΩ : z ∈ Ω := hz (mem_closedBall_self hsqb.le)
  obtain ⟨c, hc, hpc⟩ := hp.const_near_zero
  -- an initial radius for the inner kernel
  obtain ⟨s₀, hs₀, hs₀b, hs₀c, hs₀p⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ √b ∧ s₀ ^ 2 < c ∧
      p 0 * s₀ ^ 2 ≤ 1 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ^ 2 < c ∧ p 0 * s ^ 2 < 1 := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
      · exact ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const hc
      · exact ((continuous_const.mul (continuous_pow 2)).tendsto' (0 : ℝ) 0
          (by simp)).eventually_lt_const one_pos
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 √b := Ioo_mem_nhdsGT hsqb
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (h1.and h2).exists
    exact ⟨s, hs3.1, hs3.2.le, hs1, hs2.le⟩
  set s : ℕ → ℝ := fun n ↦ s₀ / 2 ^ n with hsdef
  have hs : ∀ n, 0 < s n := fun n ↦ by positivity
  have hsle : ∀ n, s n ≤ s₀ := fun n ↦ div_le_self hs₀.le (one_le_pow₀ one_le_two)
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hs⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hm := fun n ↦ isRadialProfile_mollifier (hs n)
  have hsb : ∀ n, s n ^ 2 ≤ b := fun n ↦ by
    calc s n ^ 2 ≤ √b ^ 2 := pow_le_pow_left₀ (hs n).le ((hsle n).trans hs₀b) 2
      _ = b := Real.sq_sqrt hb.le
  choose H hHsm hH0 hHeq hHlap hHform using fun n ↦ hp.difference (hm n) (hsb n)
  -- the potentials increase with `n`
  have hmean : ∀ n t, profileMean p t ≤
      profileMean (averagingProfile (s n ^ 2 / 4) (s n ^ 2)) t := by
    intro n t
    have hsn2 : s n ^ 2 ≤ s₀ ^ 2 := pow_le_pow_left₀ (hs n).le (hsle n) 2
    have hsn : 0 < s n ^ 2 := pow_pos (hs n) 2
    rcases le_or_gt (s n ^ 2) t with ht | ht
    · rw [(hm n).profileMean_of_ge ht]
      exact hp.profileMean_le_inv (hsn.trans_le ht)
    · rw [profileMean_eq_of_lt hc hpc (ht.trans (hsn2.trans_lt hs₀c))]
      calc p 0 ≤ (s n ^ 2)⁻¹ := by
            rw [← one_div, le_div_iff₀ hsn]
            exact (mul_le_mul_of_nonneg_left hsn2 (hp.nonneg 0)).trans hs₀p
        _ = profileMean (averagingProfile (s n ^ 2 / 4) (s n ^ 2)) (s n ^ 2) :=
          ((hm n).profileMean_of_ge le_rfl).symm
        _ ≤ _ := antitone_profileMean (antitone_averagingProfile (by positivity) (by linarith))
          (hm n).continuous ht.le
  have hH_nonneg : ∀ n x, 0 ≤ H n x := fun n x ↦ by
    rw [hHform]
    refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (sub_nonpos.2 ?_)
    exact (hm n).regularizedNegLog_le_of_profileMean_le hp fun τ _ ↦ hmean n τ
  have hH_mono : ∀ x, Monotone fun n ↦ H n x := fun x ↦ monotone_nat_of_le_succ fun n ↦ by
    rw [hHform, hHform]
    refine mul_le_mul_of_nonpos_left (sub_le_sub_left ?_ _) (neg_nonpos.2 (by positivity))
    have h1 : s (n + 1) = s n / 2 := by simp only [hsdef, pow_succ, div_div]
    have hsn : 0 < s n ^ 2 := pow_pos (hs n) 2
    have h2 : s (n + 1) ^ 2 = s n ^ 2 / 4 := by rw [h1]; ring
    exact regularizedNegLog_averagingProfile_anti (by have := hs (n + 1); positivity)
      (by nlinarith [pow_pos (hs (n + 1)) 2]) (by linarith) h2.le _
  -- the identity for the difference of the two kernels
  have hsupp : ∀ n ζ, ζ ∉ closedBall z √b → H n (ζ - z) = 0 := fun n ζ hζ ↦
    hH0 n _ (by simpa [dist_eq_norm] using hζ)
  have hHc : ∀ n, Continuous fun ζ ↦ H n (ζ - z) := fun n ↦
    (hHsm n).continuous.comp (continuous_id.sub continuous_const)
  have hHint : ∀ n, Integrable (fun ζ ↦ H n (ζ - z)) μ := fun n ↦
    integrable_of_eq_zero_off_closedBall (hHc n) (hsupp n) (hμ _ hz (isCompact_closedBall _ _))
  have hkφ : ∀ {r : ℝ → ℝ} {d : ℝ}, IsRadialProfile r d → d ≤ b →
      Integrable (fun w ↦ radialKernel r (w - z) * φ w) := by
    intro r d hr hdb
    have hsub : closedBall z √d ⊆ Ω :=
      (closedBall_subset_closedBall (Real.sqrt_le_sqrt hdb)).trans hz
    have h : IntegrableOn (fun w ↦ radialKernel r (w - z) * φ w) (closedBall z √d) :=
      ((hr.contDiff_radialKernel.continuous.comp
        (continuous_id.sub continuous_const)).continuousOn.mul
          (hφ.mono hsub)).integrableOn_compact (isCompact_closedBall _ _)
    refine h.integrable_of_forall_notMem_eq_zero fun w hw ↦ ?_
    rw [hr.radialKernel_eq_zero_of_sqrt_le, zero_mul]
    exact le_of_lt (by simpa [dist_eq_norm] using hw)
  have hid : ∀ n, ∫ ζ, H n (ζ - z) ∂μ = (∫ w, radialKernel p (w - z) * φ w) -
      ∫ w, mollifierKernel (s n) (w - z) * φ w := by
    intro n
    have hχ : ContDiff ℝ (⊤ : ℕ∞) fun w ↦ H n (w - z) :=
      (hHsm n).comp (contDiff_id.sub contDiff_const)
    have hts : tsupport (fun w ↦ H n (w - z)) ⊆ closedBall z √b :=
      closure_minimal (fun w hw ↦ by_contra fun h ↦ hw (hsupp n w h)) isClosed_closedBall
    have hΔ : ∀ w, Δ (fun w ↦ H n (w - z)) w =
        radialKernel p (w - z) - mollifierKernel (s n) (w - z) := fun w ↦ by
      have h : Δ (fun w ↦ H n (w - z)) w = Δ (H n) (w - z) := by
        simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
          iteratedFDeriv_comp_sub]
      rw [h, hHlap]
      rfl
    simp only [mollifierKernel, averagingKernel] at hΔ ⊢
    rw [← hlap _ hχ ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts)
        (hts.trans hz), ← integral_sub (hkφ hp le_rfl)
        (hkφ (hm n) (hsb n))]
    congr 1
    funext w
    rw [hΔ]
    ring
  have hlim : Tendsto (fun n ↦ ∫ ζ, H n (ζ - z) ∂μ) atTop
      (𝓝 ((∫ w, radialKernel p (w - z) * φ w) - φ z)) := by
    simp_rw [hid]
    refine tendsto_const_nhds.sub ?_
    have h := (tendsto_integral_mollifierKernel_mul (ζ := z) hsqb
      ((hφ.mono hz).integrableOn_compact (isCompact_closedBall _ _))
      (hφ.continuousAt (hΩ.mem_nhds hzΩ))).comp hs0
    exact h
  -- the limit of the potentials
  have hlim' : Tendsto (fun n ↦ ∫⁻ ζ, ENNReal.ofReal (H n (ζ - z)) ∂μ) atTop
      (𝓝 (∫⁻ ζ, ⨆ n, ENNReal.ofReal (H n (ζ - z)) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((hHc n).measurable.ennreal_ofReal).aemeasurable)
      (.of_forall fun ζ _ _ hnm ↦ ENNReal.ofReal_le_ofReal (hH_mono _ hnm))
      (.of_forall fun ζ ↦ tendsto_atTop_iSup fun _ _ hnm ↦
        ENNReal.ofReal_le_ofReal (hH_mono _ hnm))
  have hsup : ∫⁻ ζ, ⨆ n, ENNReal.ofReal (H n (ζ - z)) ∂μ =
      ENNReal.ofReal ((∫ w, radialKernel p (w - z) * φ w) - φ z) := by
    refine tendsto_nhds_unique hlim' ((ENNReal.tendsto_ofReal hlim).congr fun n ↦ ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hHint n) (.of_forall fun ζ ↦ hH_nonneg _ _)
  have hmeas : Measurable fun ζ ↦ ⨆ n, ENNReal.ofReal (H n (ζ - z)) :=
    .iSup fun n ↦ (hHc n).measurable.ennreal_ofReal
  have hfin : ∀ᵐ ζ ∂μ, (⨆ n, ENNReal.ofReal (H n (ζ - z))) < ∞ :=
    ae_lt_top hmeas (hsup ▸ ENNReal.ofReal_ne_top)
  -- the potentials blow up at the pole, so `μ` has no atom there
  have hpole : (⨆ n, ENNReal.ofReal (H n 0)) = ∞ := by
    have hH : Tendsto (fun n ↦ H n 0) atTop atTop := by
      have e : ∀ n, H n 0 = (4 * π)⁻¹ *
          (regularizedNegLog (averagingProfile (1 / 4) 1) 1 0 - regularizedNegLog p b 0 -
            Real.log (s n ^ 2)) := fun n ↦ by
        have h := regularizedNegLog_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num)
          (hs n).ne' 0
        rw [show s n ^ 2 * (1 / 4) = s n ^ 2 / 4 by ring, mul_one, zero_div] at h
        rw [hHform, norm_zero, zero_pow two_ne_zero, h]
        ring
      simp_rw [e]
      refine Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_left _ _ ?_)
      refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ pow_pos (hs n) 2⟩
      simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs0).pow 2
    exact iSup_eq_of_forall_le_of_tendsto (fun _ ↦ le_top)
      (ENNReal.tendsto_ofReal_atTop.comp hH)
  have hne : ∀ᵐ ζ ∂μ, ζ ≠ z := by
    filter_upwards [hfin] with ζ hζ h
    rw [h, sub_self, hpole] at hζ
    exact lt_irrefl _ hζ
  have hGsup : ∀ ζ, ζ ≠ z → (⨆ n, ENNReal.ofReal (H n (ζ - z))) =
      ENNReal.ofReal (radialPotential p b (ζ - z)) := by
    intro ζ hζ
    have hx : ζ - z ≠ 0 := sub_ne_zero.2 hζ
    refine iSup_eq_of_forall_le_of_tendsto (F := atTop) (fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [hHeq n _ hx]
      exact sub_le_self _ ((hm n).radialPotential_nonneg hx)
    · refine tendsto_const_nhds.congr' ?_
      have h := (tendsto_nhds_of_tendsto_nhdsWithin hs0).eventually_lt_const (norm_pos_iff.2 hx)
      filter_upwards [h] with n hn
      rw [hHeq n _ hx, show radialPotential (averagingProfile (s n ^ 2 / 4) (s n ^ 2)) (s n ^ 2)
        (ζ - z) = 0 from mollifierPotential_eq_zero (hs n) hn.le, sub_zero]
  have hG0 : 0 ≤ᵐ[μ] fun ζ ↦ radialPotential p b (ζ - z) := by
    filter_upwards [hne] with ζ hζ
    exact hp.radialPotential_nonneg (sub_ne_zero.2 hζ)
  have hGm : Measurable fun ζ ↦ radialPotential p b (ζ - z) := by
    have h : Measurable fun x : ℂ ↦ radialPotential p b x :=
      measurable_const.mul ((Real.measurable_log.comp (by fun_prop)).add
        (hp.contDiff_regularizedNegLog.continuous.measurable.comp (by fun_prop)))
    exact h.comp (measurable_id.sub_const z)
  have hGlint : ∫⁻ ζ, ENNReal.ofReal (radialPotential p b (ζ - z)) ∂μ =
      ENNReal.ofReal ((∫ w, radialKernel p (w - z) * φ w) - φ z) := by
    rw [← hsup]
    exact lintegral_congr_ae (hne.mono fun ζ hζ ↦ (hGsup ζ hζ).symm)
  have h0 : 0 ≤ (∫ w, radialKernel p (w - z) * φ w) - φ z :=
    ge_of_tendsto' hlim fun n ↦ integral_nonneg fun ζ ↦ hH_nonneg _ _
  refine ⟨by simpa [ae_iff] using hne, ⟨hGm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hG0).2 (hGlint ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG0 hGm.aestronglyMeasurable, hGlint,
    ENNReal.toReal_ofReal h0]

end IsRadialProfile

namespace IsSubharmonicWeight

variable {p : ℝ → ℝ} {b : ℝ} {Ω : Set ℂ} {φ : ℂ → ℝ} {μ : Measure ℂ}

/-- The Riesz measure of a continuous weight has no atoms. -/
theorem measure_singleton (h : IsSubharmonicWeight Ω φ μ) (hΩ : IsOpen Ω) (z : ℂ) : μ {z} = 0 := by
  by_cases hz : z ∈ Ω
  · obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz)
    refine ((isRadialProfile_mollifier hr).averages hΩ h.continuousOn h.measure_lt_top
      h.integral_mul_laplacian (z := z) ?_).1
    rwa [Real.sqrt_sq hr.le]
  · exact measure_mono_null (singleton_subset_iff.2 hz) h.measure_compl

/-- The potential of a radial kernel centred at `z` is integrable for the Riesz measure of a weight,
if the closed disc of radius `√b` around `z` lies in its domain. -/
theorem integrable_radialPotential_sub (h : IsSubharmonicWeight Ω φ μ) (hΩ : IsOpen Ω)
    (hp : IsRadialProfile p b) {z : ℂ} (hz : closedBall z √b ⊆ Ω) :
    Integrable (fun ζ ↦ radialPotential p b (ζ - z)) μ :=
  (hp.averages hΩ h.continuousOn h.measure_lt_top h.integral_mul_laplacian hz).2.1

/-- **Averages of a subharmonic weight.** If the closed disc of radius `√b` around `z` lies in the
domain of the weight, then `∫ k (w - z) φ w dw - φ z = ∫ G (ζ - z) dμ ζ`, with
`k = radialKernel p` and `G = radialPotential p b`. -/
theorem integral_radialKernel_mul_sub (h : IsSubharmonicWeight Ω φ μ) (hΩ : IsOpen Ω)
    (hp : IsRadialProfile p b) {z : ℂ} (hz : closedBall z √b ⊆ Ω) :
    (∫ w, radialKernel p (w - z) * φ w) - φ z = ∫ ζ, radialPotential p b (ζ - z) ∂μ :=
  (hp.averages hΩ h.continuousOn h.measure_lt_top h.integral_mul_laplacian hz).2.2

/-- **Sub-mean value inequality** for a subharmonic weight against a radial kernel. -/
theorem le_integral_radialKernel_mul (h : IsSubharmonicWeight Ω φ μ) (hΩ : IsOpen Ω)
    (hp : IsRadialProfile p b) {z : ℂ} (hz : closedBall z √b ⊆ Ω) :
    φ z ≤ ∫ w, radialKernel p (w - z) * φ w := by
  refine sub_nonneg.1 (h.integral_radialKernel_mul_sub hΩ hp hz ▸ integral_nonneg_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (h.measure_singleton hΩ z)] with ζ hζ
  exact hp.radialPotential_nonneg (sub_ne_zero.2 hζ)

end IsSubharmonicWeight

end AnalysisToolkit
