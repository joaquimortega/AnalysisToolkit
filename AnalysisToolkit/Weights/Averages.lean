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
private noncomputable def potentialGap (p : ℝ → ℝ) (b : ℝ) (q : ℝ → ℝ) (c : ℝ) (x : ℂ) : ℝ :=
  -(4 * π)⁻¹ * (regularizedNegLog p b (‖x‖ ^ 2) - regularizedNegLog q c (‖x‖ ^ 2))

/-- The gap is smooth: the logarithmic singularities cancel. -/
private theorem contDiff_potentialGap (hp : IsRadialProfile p b) (hq : IsRadialProfile q c) :
    ContDiff ℝ (⊤ : ℕ∞) (potentialGap p b q c) :=
  contDiff_const.mul ((hp.contDiff_regularizedNegLog.comp (contDiff_norm_sq ℝ)).sub
    (hq.contDiff_regularizedNegLog.comp (contDiff_norm_sq ℝ)))

/-- The gap vanishes outside the larger support. -/
private theorem potentialGap_eq_zero (hp : IsRadialProfile p b) (hq : IsRadialProfile q c)
    (hcb : c ≤ b) {x : ℂ} (hx : √b < ‖x‖) : potentialGap p b q c x = 0 := by
  have h : b ≤ ‖x‖ ^ 2 := (Real.sqrt_le_left (norm_nonneg x)).1 hx.le
  rw [potentialGap, hp.regularizedNegLog_of_ge h, hq.regularizedNegLog_of_ge (hcb.trans h),
    sub_self, mul_zero]

/-- The logarithms of the two potentials cancel. -/
private theorem potentialGap_eq_sub (x : ℂ) :
    potentialGap p b q c x = radialPotential p b x - radialPotential q c x := by
  rw [potentialGap, radialPotential, radialPotential]
  ring

/-- The Laplacian of the gap is the difference of the kernels. -/
private theorem laplacian_potentialGap (hp : IsRadialProfile p b) (hq : IsRadialProfile q c)
    (x : ℂ) : Δ (potentialGap p b q c) x = radialKernel p x - radialKernel q x := by
  have h2 : ∀ {r : ℝ → ℝ} {d : ℝ}, IsRadialProfile r d →
      ContDiffAt ℝ 2 (fun w : ℂ ↦ regularizedNegLog r d (‖w‖ ^ 2)) x := fun hr ↦
    ((hr.contDiff_regularizedNegLog.of_le (WithTop.coe_le_coe.2 le_top)).comp
      (contDiff_norm_sq ℝ)).contDiffAt
  have h3 : ∀ {r : ℝ → ℝ} {d : ℝ}, IsRadialProfile r d →
      Δ (fun w : ℂ ↦ regularizedNegLog r d (‖w‖ ^ 2)) x = -(4 * π) * radialKernel r x :=
    fun hr ↦ by simpa using hr.laplacian_regularizedNegLog_norm_sub_sq 0 x
  have h4 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) -
      fun w : ℂ ↦ regularizedNegLog q c (‖w‖ ^ 2)) x := (h2 hp).sub (h2 hq)
  rw [show potentialGap p b q c =
        (-(4 * π)⁻¹) • ((fun w : ℂ ↦ regularizedNegLog p b (‖w‖ ^ 2)) -
          fun w : ℂ ↦ regularizedNegLog q c (‖w‖ ^ 2)) from rfl,
    InnerProductSpace.laplacian_smul _ h4, (h2 hp).laplacian_sub (h2 hq), h3 hp, h3 hq,
    smul_eq_mul]
  field_simp
  ring

/-- The difference of the potentials of `radialKernel p` and of `mollifierKernel s`. -/
private noncomputable def mollifierGap (p : ℝ → ℝ) (b s : ℝ) : ℂ → ℝ :=
  potentialGap p b (averagingProfile (s ^ 2 / 4) (s ^ 2)) (s ^ 2)

/-- At small scales the profile of the mollifier has the larger means. -/
private theorem exists_scale_profileMean_le (hp : IsRadialProfile p b) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ^ 2 ≤ b ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ t,
      profileMean p t ≤ profileMean (averagingProfile (s ^ 2 / 4) (s ^ 2)) t := by
  have hsqb : 0 < √b := Real.sqrt_pos.2 hp.pos
  obtain ⟨c, hc, hpc⟩ := hp.const_near_zero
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
  refine ⟨s₀, hs₀, ?_, fun s hs hss t ↦ ?_⟩
  · calc s₀ ^ 2 ≤ √b ^ 2 := pow_le_pow_left₀ hs₀.le hs₀b 2
      _ = b := Real.sq_sqrt hp.pos.le
  have hm := isRadialProfile_mollifier hs
  have hsn2 : s ^ 2 ≤ s₀ ^ 2 := pow_le_pow_left₀ hs.le hss 2
  have hsn : 0 < s ^ 2 := pow_pos hs 2
  rcases le_or_gt (s ^ 2) t with ht | ht
  · rw [hm.profileMean_of_ge ht]
    exact hp.profileMean_le_inv (hsn.trans_le ht)
  · rw [profileMean_eq_of_lt hc hpc (ht.trans (hsn2.trans_lt hs₀c))]
    calc p 0 ≤ (s ^ 2)⁻¹ := by
          rw [← one_div, le_div_iff₀ hsn]
          exact (mul_le_mul_of_nonneg_left hsn2 (hp.nonneg 0)).trans hs₀p
      _ = profileMean (averagingProfile (s ^ 2 / 4) (s ^ 2)) (s ^ 2) :=
        (hm.profileMean_of_ge le_rfl).symm
      _ ≤ _ := antitone_profileMean (antitone_averagingProfile (by positivity) (by linarith))
        hm.continuous ht.le

/-- The gap is nonnegative if the mollifier has the larger means. -/
private theorem mollifierGap_nonneg (hp : IsRadialProfile p b) {s : ℝ} (hs : 0 < s)
    (hmean : ∀ t, profileMean p t ≤ profileMean (averagingProfile (s ^ 2 / 4) (s ^ 2)) t)
    (x : ℂ) : 0 ≤ mollifierGap p b s x := by
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (sub_nonpos.2 ?_)
  exact (isRadialProfile_mollifier hs).regularizedNegLog_le_of_profileMean_le hp
    fun τ _ ↦ hmean τ

/-- Halving the scale increases the gap. -/
private theorem mollifierGap_le_half {s : ℝ} (hs : 0 < s) (x : ℂ) :
    mollifierGap p b s x ≤ mollifierGap p b (s / 2) x := by
  refine mul_le_mul_of_nonpos_left (sub_le_sub_left ?_ _) (neg_nonpos.2 (by positivity))
  have h2 : (s / 2) ^ 2 = s ^ 2 / 4 := by ring
  have h3 : 0 < s / 2 := half_pos hs
  exact regularizedNegLog_averagingProfile_anti (by positivity)
    (by nlinarith [pow_pos h3 2]) (by nlinarith [pow_pos hs 2]) h2.le _

/-- The gap blows up at the pole as the scale tends to `0`. -/
private theorem tendsto_mollifierGap_zero :
    Tendsto (fun s ↦ mollifierGap p b s 0) (𝓝[>] 0) atTop := by
  have e : ∀ᶠ s in 𝓝[>] (0 : ℝ), (4 * π)⁻¹ *
      (regularizedNegLog (averagingProfile (1 / 4) 1) 1 0 - regularizedNegLog p b 0 -
        Real.log (s ^ 2)) = mollifierGap p b s 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h := regularizedNegLog_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num)
      hs.ne' 0
    rw [show s ^ 2 * (1 / 4) = s ^ 2 / 4 by ring, mul_one, zero_div] at h
    rw [mollifierGap, potentialGap, norm_zero, zero_pow two_ne_zero, h]
    ring
  refine Tendsto.congr' e (Tendsto.const_mul_atTop (by positivity)
    (tendsto_atTop_add_const_left _ _ ?_))
  refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using pow_pos hs 2

/-- The potentials of the radial kernel at `z` as a monotone limit of the gaps, off the pole. -/
private theorem iSup_ofReal_mollifierGap {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs0 : Tendsto s atTop (𝓝 0)) {x : ℂ} (hx : x ≠ 0) :
    (⨆ n, ENNReal.ofReal (mollifierGap p b (s n) x)) =
      ENNReal.ofReal (radialPotential p b x) := by
  refine iSup_eq_of_forall_le_of_tendsto (F := atTop) (fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [mollifierGap, potentialGap_eq_sub]
    exact sub_le_self _ ((isRadialProfile_mollifier (hs n)).radialPotential_nonneg hx)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs0.eventually_lt_const (norm_pos_iff.2 hx)] with n hn
    -- the second potential is `mollifierPotential`, which vanishes beyond its scale
    rw [mollifierGap, potentialGap_eq_sub,
      show radialPotential (averagingProfile (s n ^ 2 / 4) (s n ^ 2)) (s n ^ 2) x = 0 from
        mollifierPotential_eq_zero (hs n) hn.le, sub_zero]

/-- The integral of the gap against the Riesz measure of a continuous weight. -/
private theorem integral_mollifierGap (hp : IsRadialProfile p b) {Ω : Set ℂ} {φ : ℂ → ℝ}
    {μ : Measure ℂ} (hφ : ContinuousOn φ Ω) (hμ : ∀ K ⊆ Ω, IsCompact K → μ K < ∞)
    (hlap : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ w, φ w * Δ χ w = ∫ w, χ w ∂μ)
    {z : ℂ} (hz : closedBall z √b ⊆ Ω) {s : ℝ} (hs : 0 < s) (hsb : s ^ 2 ≤ b) :
    Integrable (fun ζ ↦ mollifierGap p b s (ζ - z)) μ ∧
      ∫ ζ, mollifierGap p b s (ζ - z) ∂μ = (∫ w, radialKernel p (w - z) * φ w) -
        ∫ w, mollifierKernel s (w - z) * φ w := by
  have hm := isRadialProfile_mollifier hs
  have hHsm : ContDiff ℝ (⊤ : ℕ∞) (mollifierGap p b s) := contDiff_potentialGap hp hm
  have hsupp : ∀ ζ, ζ ∉ closedBall z √b → mollifierGap p b s (ζ - z) = 0 := fun ζ hζ ↦
    potentialGap_eq_zero hp hm hsb (by simpa [dist_eq_norm] using hζ)
  have hHint : Integrable (fun ζ ↦ mollifierGap p b s (ζ - z)) μ :=
    integrable_of_eq_zero_off_closedBall
      (hHsm.continuous.comp (continuous_id.sub continuous_const)) hsupp
      (hμ _ hz (isCompact_closedBall _ _))
  refine ⟨hHint, ?_⟩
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
  have hχ : ContDiff ℝ (⊤ : ℕ∞) fun w ↦ mollifierGap p b s (w - z) :=
    hHsm.comp (contDiff_id.sub contDiff_const)
  have hts : tsupport (fun w ↦ mollifierGap p b s (w - z)) ⊆ closedBall z √b :=
    closure_minimal (fun w hw ↦ by_contra fun h ↦ hw (hsupp w h)) isClosed_closedBall
  have hΔ : ∀ w, Δ (fun w ↦ mollifierGap p b s (w - z)) w =
      radialKernel p (w - z) - mollifierKernel s (w - z) := fun w ↦ by
    have h : Δ (fun w ↦ mollifierGap p b s (w - z)) w = Δ (mollifierGap p b s) (w - z) := by
      simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDeriv_comp_sub]
    rw [h, mollifierGap, laplacian_potentialGap hp hm]
    rfl
  simp only [mollifierKernel, averagingKernel] at hΔ ⊢
  rw [← hlap _ hχ ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts)
      (hts.trans hz), ← integral_sub (hkφ hp le_rfl) (hkφ hm hsb)]
  congr 1
  funext w
  rw [hΔ]
  ring

/-- Monotone convergence for nonnegative functions whose integrals converge. -/
private theorem lintegral_iSup_ofReal {μ : Measure ℂ} {f : ℕ → ℂ → ℝ} {I : ℝ}
    (hf : ∀ n, Continuous (f n)) (hmono : ∀ x, Monotone fun n ↦ f n x) (h0 : ∀ n x, 0 ≤ f n x)
    (hint : ∀ n, Integrable (f n) μ) (hlim : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 I)) :
    ∫⁻ x, ⨆ n, ENNReal.ofReal (f n x) ∂μ = ENNReal.ofReal I := by
  have h : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ⨆ n, ENNReal.ofReal (f n x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((hf n).measurable.ennreal_ofReal).aemeasurable)
      (.of_forall fun x _ _ hnm ↦ ENNReal.ofReal_le_ofReal (hmono _ hnm))
      (.of_forall fun x ↦ tendsto_atTop_iSup fun _ _ hnm ↦
        ENNReal.ofReal_le_ofReal (hmono _ hnm))
  refine tendsto_nhds_unique h ((ENNReal.tendsto_ofReal hlim).congr fun n ↦ ?_)
  exact ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall (h0 n))

/-- The translated potential of a radial kernel is measurable. -/
private theorem measurable_radialPotential_sub (hp : IsRadialProfile p b) (z : ℂ) :
    Measurable fun ζ ↦ radialPotential p b (ζ - z) := by
  have h : Measurable fun x : ℂ ↦ radialPotential p b x :=
    measurable_const.mul ((Real.measurable_log.comp (by fun_prop)).add
      (hp.contDiff_regularizedNegLog.continuous.measurable.comp (by fun_prop)))
  exact h.comp (measurable_id.sub_const z)

/-- The conclusion of `averages`, from the monotone limit of the gaps: they blow up at the pole and
tend to the potential elsewhere. -/
private theorem averages_of_lintegral_iSup_gap (hp : IsRadialProfile p b) {μ : Measure ℂ} {z : ℂ}
    {s : ℕ → ℝ} {I : ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝[>] 0))
    (hH_nonneg : ∀ n x, 0 ≤ mollifierGap p b (s n) x)
    (hHc : ∀ n, Continuous fun ζ ↦ mollifierGap p b (s n) (ζ - z))
    (hlim : Tendsto (fun n ↦ ∫ ζ, mollifierGap p b (s n) (ζ - z) ∂μ) atTop (𝓝 I))
    (hsup : ∫⁻ ζ, ⨆ n, ENNReal.ofReal (mollifierGap p b (s n) (ζ - z)) ∂μ = ENNReal.ofReal I) :
    μ {z} = 0 ∧ Integrable (fun ζ ↦ radialPotential p b (ζ - z)) μ ∧
      I = ∫ ζ, radialPotential p b (ζ - z) ∂μ := by
  have hmeas : Measurable fun ζ ↦ ⨆ n, ENNReal.ofReal (mollifierGap p b (s n) (ζ - z)) :=
    .iSup fun n ↦ (hHc n).measurable.ennreal_ofReal
  have hfin : ∀ᵐ ζ ∂μ, (⨆ n, ENNReal.ofReal (mollifierGap p b (s n) (ζ - z))) < ∞ :=
    ae_lt_top hmeas (hsup ▸ ENNReal.ofReal_ne_top)
  -- the potentials blow up at the pole, so `μ` has no atom there
  have hpole : (⨆ n, ENNReal.ofReal (mollifierGap p b (s n) 0)) = ∞ :=
    iSup_eq_of_forall_le_of_tendsto (fun _ ↦ le_top)
      (ENNReal.tendsto_ofReal_atTop.comp (tendsto_mollifierGap_zero.comp hs0))
  have hne : ∀ᵐ ζ ∂μ, ζ ≠ z := by
    filter_upwards [hfin] with ζ hζ h
    rw [h, sub_self, hpole] at hζ
    exact lt_irrefl _ hζ
  have hG0 : 0 ≤ᵐ[μ] fun ζ ↦ radialPotential p b (ζ - z) := by
    filter_upwards [hne] with ζ hζ
    exact hp.radialPotential_nonneg (sub_ne_zero.2 hζ)
  have hGm := hp.measurable_radialPotential_sub z
  have hGlint : ∫⁻ ζ, ENNReal.ofReal (radialPotential p b (ζ - z)) ∂μ =
      ENNReal.ofReal I := by
    rw [← hsup]
    exact lintegral_congr_ae (hne.mono fun ζ hζ ↦ (iSup_ofReal_mollifierGap hs
      (tendsto_nhds_of_tendsto_nhdsWithin hs0) (sub_ne_zero.2 hζ)).symm)
  have h0 : 0 ≤ I := ge_of_tendsto' hlim fun n ↦ integral_nonneg fun ζ ↦ hH_nonneg _ _
  refine ⟨by simpa [ae_iff] using hne, ⟨hGm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hG0).2 (hGlint ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG0 hGm.aestronglyMeasurable, hGlint,
    ENNReal.toReal_ofReal h0]

/-- The statement on averages, with the fields of `IsSubharmonicWeight` as hypotheses. -/
private theorem averages (hp : IsRadialProfile p b) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : ContinuousOn φ Ω)
    (hμ : ∀ K ⊆ Ω, IsCompact K → μ K < ∞)
    (hlap : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ w, φ w * Δ χ w = ∫ w, χ w ∂μ)
    {z : ℂ} (hz : closedBall z √b ⊆ Ω) :
    μ {z} = 0 ∧ Integrable (fun ζ ↦ radialPotential p b (ζ - z)) μ ∧
      (∫ w, radialKernel p (w - z) * φ w) - φ z = ∫ ζ, radialPotential p b (ζ - z) ∂μ := by
  have hsqb : 0 < √b := Real.sqrt_pos.2 hp.pos
  have hzΩ : z ∈ Ω := hz (mem_closedBall_self hsqb.le)
  -- the scales of the inner kernel
  obtain ⟨s₀, hs₀, hs₀b, hmean⟩ := hp.exists_scale_profileMean_le
  set s : ℕ → ℝ := fun n ↦ s₀ / 2 ^ n with hsdef
  have hs : ∀ n, 0 < s n := fun n ↦ by positivity
  have hsle : ∀ n, s n ≤ s₀ := fun n ↦ div_le_self hs₀.le (one_le_pow₀ one_le_two)
  have hsb : ∀ n, s n ^ 2 ≤ b := fun n ↦
    (pow_le_pow_left₀ (hs n).le (hsle n) 2).trans hs₀b
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hs⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hH_nonneg : ∀ n x, 0 ≤ mollifierGap p b (s n) x := fun n x ↦
    hp.mollifierGap_nonneg (hs n) (hmean _ (hs n) (hsle n)) x
  have hH_mono : ∀ x, Monotone fun n ↦ mollifierGap p b (s n) x := fun x ↦
    monotone_nat_of_le_succ fun n ↦ by
      have h1 : s (n + 1) = s n / 2 := by simp only [hsdef, pow_succ, div_div]
      rw [h1]
      exact mollifierGap_le_half (hs n) x
  have hHc : ∀ n, Continuous fun ζ ↦ mollifierGap p b (s n) (ζ - z) := fun n ↦
    (contDiff_potentialGap hp (isRadialProfile_mollifier (hs n))).continuous.comp
      (continuous_id.sub continuous_const)
  have hid := fun n ↦ hp.integral_mollifierGap hφ hμ hlap hz (hs n) (hsb n)
  have hlim : Tendsto (fun n ↦ ∫ ζ, mollifierGap p b (s n) (ζ - z) ∂μ) atTop
      (𝓝 ((∫ w, radialKernel p (w - z) * φ w) - φ z)) := by
    simp_rw [fun n ↦ (hid n).2]
    refine tendsto_const_nhds.sub ?_
    exact (tendsto_integral_mollifierKernel_mul (ζ := z) hsqb
      ((hφ.mono hz).integrableOn_compact (isCompact_closedBall _ _))
      (hφ.continuousAt (hΩ.mem_nhds hzΩ))).comp hs0
  -- the limit of the potentials
  have hsup := lintegral_iSup_ofReal hHc (fun _ ↦ hH_mono _) (fun _ _ ↦ hH_nonneg _ _)
    (fun n ↦ (hid n).1) hlim
  exact hp.averages_of_lintegral_iSup_gap hs hs0 (fun n x ↦ hH_nonneg n x) hHc hlim hsup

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
