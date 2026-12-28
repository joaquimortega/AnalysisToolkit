/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.FinitePerimeter.Representation

/-!
# Radial mollifiers that are not integrable at infinity

The theorems of Bourgain–Brezis–Mironescu and of Dávila for `f ∈ L^p` and radial kernels that are
only weak radial mollifiers (`IsWeakRadialMollifier`): the part of the double integral far from the
diagonal is an error term.

## Main results

* `tendsto_lintegral_eNorm_sub_rpow_mul`: the double integrals of the increments against symmetric
  weights of vanishing mass tend to zero, for any s-finite measure.
* `tendsto_interaction_of_isWeakRadialMollifier`,
  `tendsto_interaction_one_of_isWeakRadialMollifier`.

**Provenance.** MR4805837, `LinearStatistics/NormRepresentation.lean` (same author, Apache-2.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

variable {ι : Type*} {l : Filter ι}

section ErrorTerms

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] [NormedAddCommGroup F]
  [MeasurableSpace F] [OpensMeasurableSpace F]

/-- The `p`-th power of the increments against a symmetric weight. The constant `C` is that of the
inequality `(a + b)^p ≤ C (a^p + b^p)`. -/
private lemma lintegral_eNorm_sub_rpow_mul_le {f : α → F} (hf : Measurable f) {p : ℝ}
    (hp : 0 < p) {C : ℝ≥0∞} (hC : ∀ a b : ℝ≥0∞, (a + b) ^ p ≤ C * (a ^ p + b ^ p))
    {w : α → α → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (hs : ∀ x y, w x y = w y x) :
    ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * w x y ∂μ ∂μ ≤
      C * 2 * ∫⁻ x, ‖f x‖ₑ ^ p * ∫⁻ y, w x y ∂μ ∂μ := by
  have hm1 : Measurable (Function.uncurry fun x y ↦ ‖f x‖ₑ ^ p * w x y) :=
    ((hf.comp measurable_fst).eNorm.pow_const p).mul hw
  have hm2 : Measurable (Function.uncurry fun x y ↦ ‖f y‖ₑ ^ p * w x y) :=
    ((hf.comp measurable_snd).eNorm.pow_const p).mul hw
  have h1 : ∫⁻ x, ∫⁻ y, ‖f x‖ₑ ^ p * w x y ∂μ ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p * ∫⁻ y, w x y ∂μ ∂μ :=
    lintegral_congr fun x ↦ lintegral_const_mul _ (hw.comp measurable_prodMk_left)
  have h2 : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ p * w x y ∂μ ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p * ∫⁻ y, w x y ∂μ ∂μ := by
    rw [lintegral_lintegral_swap hm2.aemeasurable, ← h1]
    simp only [hs]
  have hle (x y : α) : ‖f x - f y‖ₑ ^ p * w x y ≤
      C * (‖f x‖ₑ ^ p * w x y + ‖f y‖ₑ ^ p * w x y) := by
    rw [← add_mul, ← mul_assoc]
    gcongr
    exact (ENNReal.rpow_le_rpow eNorm_sub_le hp.le).trans (hC _ _)
  refine (lintegral_mono fun x ↦ lintegral_mono (hle x)).trans_eq ?_
  have h3 (x : α) : ∫⁻ y, C * (‖f x‖ₑ ^ p * w x y + ‖f y‖ₑ ^ p * w x y) ∂μ =
      C * ((∫⁻ y, ‖f x‖ₑ ^ p * w x y ∂μ) + ∫⁻ y, ‖f y‖ₑ ^ p * w x y ∂μ) := by
    rw [lintegral_const_mul, lintegral_add_left]
    · exact hm1.comp measurable_prodMk_left
    · exact (hm1.comp measurable_prodMk_left).add (hm2.comp measurable_prodMk_left)
  simp only [h3]
  rw [lintegral_const_mul, lintegral_add_left, h1, h2]
  · ring
  · exact hm1.lintegral_prod_right'
  · exact hm1.lintegral_prod_right'.add hm2.lintegral_prod_right'

/-- Error terms, `0 < p`: if the weights `w i` are measurable and symmetric with
`∫⁻ y, w i x y ≤ S i` at every point `x` where `f x ≠ 0`, and `S i → 0`, then
`∫∫ ‖f x - f y‖^p w i x y → 0` for measurable `f` with `∫ ‖f‖^p < ∞`. -/
theorem tendsto_lintegral_eNorm_sub_rpow_mul {f : α → F} (hf : Measurable f) {p : ℝ}
    (hp : 0 < p) (hN : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ⊤) {w : ι → α → α → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (hs : ∀ i x y, w i x y = w i y x)
    {S : ι → ℝ≥0∞} (hS : Tendsto S l (𝓝 0)) (hwS : ∀ i x, f x ≠ 0 → ∫⁻ y, w i x y ∂μ ≤ S i) :
    Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * w i x y ∂μ ∂μ) l (𝓝 0) := by
  obtain ⟨C, hC, hCle⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a b : ℝ≥0∞, (a + b) ^ p ≤ C * (a ^ p + b ^ p) := by
    rcases le_total 1 p with h | h
    · exact ⟨2 ^ (p - 1), ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top,
        fun a b ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow a b h⟩
    · exact ⟨1, ENNReal.one_ne_top, fun a b ↦ by
        simpa using ENNReal.rpow_add_le_add_rpow a b hp.le h⟩
  have h2 : C * 2 ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofNat_ne_top
  have hlim : Tendsto (fun i ↦ C * 2 * ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) * S i)) l
      (𝓝 (C * 2 * ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) * 0))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hS (Or.inr hN)) (Or.inr h2)
  rw [mul_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  refine (lintegral_eNorm_sub_rpow_mul_le hf hp hCle (hw i) (hs i)).trans ?_
  gcongr
  rw [← lintegral_mul_const _ (hf.eNorm.pow_const p)]
  refine lintegral_mono fun x ↦ ?_
  by_cases h : f x = 0
  · simp [h, ENNReal.zero_rpow_of_pos hp]
  · gcongr
    exact hwS i x h

end ErrorTerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The truncation at distance one of a weak radial mollifier is a radial mollifier. -/
private lemma IsWeakRadialMollifier.isRadialMollifier {p : ℝ} (hp : 0 ≤ p) {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsWeakRadialMollifier E l p ϱ) :
    IsRadialMollifier E l fun i ↦ (Iio 1).indicator (ϱ i) := by
  have hind (i : ι) (x : E) : (Iio (1 : ℝ)).indicator (ϱ i) ‖x‖ =
      (Metric.ball (0 : E) 1).indicator (fun x ↦ ϱ i ‖x‖) x := by
    by_cases h : ‖x‖ < 1 <;> simp [h]
  refine ⟨fun i ↦ (hϱ.measurable i).indicator measurableSet_Iio, ?_, fun δ hδ ↦ ?_⟩
  · simp only [hind, lintegral_indicator measurableSet_ball]
    exact hϱ.tendsto_ball
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hϱ.tendsto_compl_ball δ hδ) (fun _ ↦ zero_le) fun i ↦ lintegral_mono fun x ↦ ?_
    simp only [indicator_apply, mem_Iio]
    split_ifs with h
    · have h1 : ‖x‖ₑ ^ p ≤ 1 := by
        refine ENNReal.rpow_le_one ?_ hp
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 h.le
      simpa using ENNReal.div_le_div_left h1 (ϱ i ‖x‖)
    · exact zero_le

/-- A double integral with a radial weight is the one with the weight truncated at distance one,
plus the double integral with the rest of the weight. -/
private lemma interaction_eq_truncation_add (p : ℝ) {f : E → ℝ} (hf : Measurable f) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) :
    interaction p (fun x y ↦ ϱ (dist x y)) f =
      interaction p (fun x y ↦ (Iio 1).indicator ϱ (dist x y)) f +
        ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p *
          (Metric.ball (0 : E) 1)ᶜ.indicator (fun h ↦ ϱ ‖h‖ / ‖h‖ₑ ^ p) (x - y) := by
  have hm : Measurable (Function.uncurry fun x y : E ↦
      ‖f x - f y‖ₑ ^ p / edist x y ^ p * (Iio 1).indicator ϱ (dist x y)) :=
    ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const p).div
      ((measurable_fst.edist measurable_snd).pow_const p)).mul
      ((hϱ.indicator measurableSet_Iio).comp (measurable_fst.dist measurable_snd))
  have hmi : Measurable fun x : E ↦
      ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ p * (Iio 1).indicator ϱ (dist x y) :=
    hm.lintegral_prod_right'
  unfold interaction
  beta_reduce
  rw [← lintegral_add_left hmi]
  refine lintegral_congr fun x ↦ ?_
  have hmx : Measurable fun y : E ↦
      ‖f x - f y‖ₑ ^ p / edist x y ^ p * (Iio 1).indicator ϱ (dist x y) := hm.of_uncurry_left
  rw [← lintegral_add_left hmx]
  refine lintegral_congr fun y ↦ ?_
  have hd : ‖x - y‖ₑ = edist x y := by
    rw [edist_dist, dist_eq_norm, ofReal_norm]
  have hmem : x - y ∈ Metric.ball (0 : E) 1 ↔ dist x y < 1 := by
    rw [mem_ball_zero_iff, dist_eq_norm]
  by_cases h : dist x y < 1
  · have h' : x - y ∉ (Metric.ball (0 : E) 1)ᶜ := not_not_intro (hmem.2 h)
    simp only [indicator_of_notMem h', indicator_of_mem (show dist x y ∈ Iio 1 from h),
      mul_zero, add_zero]
  · have h' : x - y ∈ (Metric.ball (0 : E) 1)ᶜ := mt hmem.1 h
    simp only [indicator_of_mem h', indicator_of_notMem (show dist x y ∉ Iio 1 from h),
      mul_zero, zero_add, ← dist_eq_norm, hd, div_eq_mul_inv]
    ring

/-- The norm representation for weak radial mollifiers, from the one for radial mollifiers. -/
private lemma tendsto_interaction_of_weak_of_forall {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l p ϱ)
    {L : ℝ≥0∞} (hL : ∀ ψ : ι → ℝ → ℝ≥0∞, IsRadialMollifier E l ψ →
      Tendsto (fun i ↦ interaction p (fun x y ↦ ψ i (dist x y)) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l (𝓝 L) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f' := hf.aestronglyMeasurable.mk f
  have hae : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  simp only [interaction_congr_ae p _ hae] at hL ⊢
  have hNt : ∫⁻ x, ‖f' x‖ₑ ^ p ≠ ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal p)
      (by simpa using hp0) ENNReal.ofReal_ne_top (hf.ae_eq hae).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.ne
  set ψ : ι → ℝ → ℝ≥0∞ := fun i ↦ (Iio 1).indicator (ϱ i)
  have hψ : IsRadialMollifier E l ψ := hϱ.isRadialMollifier hp0.le
  set W : ι → E → ℝ≥0∞ := fun i ↦
    (Metric.ball (0 : E) 1)ᶜ.indicator fun h ↦ ϱ i ‖h‖ / ‖h‖ₑ ^ p with hW
  have hWm (i : ι) : Measurable (W i) :=
    (((hϱ.measurable i).comp measurable_norm).div
      (measurable_eNorm.pow_const p)).indicator measurableSet_ball.compl
  have hwm (i : ι) : Measurable (Function.uncurry fun x y : E ↦ W i (x - y)) :=
    (hWm i).comp measurable_sub
  have hWe (i : ι) (h : E) : W i (-h) = W i h := by
    simp only [hW, indicator, mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_neg,
      eNorm_neg]
  have hws (i : ι) (x y : E) : W i (x - y) = W i (y - x) := by
    rw [← neg_sub, hWe]
  set R : ι → ℝ≥0∞ := fun i ↦ ∫⁻ x, ∫⁻ y, ‖f' x - f' y‖ₑ ^ p * W i (x - y)
  have hR : Tendsto R l (𝓝 0) := by
    refine tendsto_lintegral_eNorm_sub_rpow_mul hfm hp0 hNt hwm hws
      (S := fun i ↦ ∫⁻ h, W i h) ?_ fun i x _ ↦ (lintegral_sub_left_eq_self (W i) x).le
    simp only [hW, lintegral_indicator measurableSet_ball.compl]
    exact hϱ.tendsto_compl_ball 1 one_pos
  have hsplit (i : ι) : interaction p (fun x y ↦ ϱ i (dist x y)) f' =
      interaction p (fun x y ↦ ψ i (dist x y)) f' + R i :=
    interaction_eq_truncation_add p hfm (hϱ.measurable i)
  have h := (hL ψ hψ).add hR
  rw [add_zero] at h
  exact h.congr fun i ↦ (hsplit i).symm

/-- The theorem of Bourgain, Brezis and Mironescu for `f ∈ L^p`, `1 < p < ∞`, and weak radial
mollifiers, which need not be integrable at infinity. -/
theorem tendsto_interaction_of_isWeakRadialMollifier {p : ℝ} (hp : 1 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l p ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) :=
  tendsto_interaction_of_weak_of_forall hp.le hf hϱ fun _ hψ ↦
    tendsto_interaction_of_isRadialMollifier (hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp.le))
      hp hψ

/-- The theorem of Dávila for `f ∈ L¹` and weak radial mollifiers, which need not be integrable at
infinity. -/
theorem tendsto_interaction_one_of_isWeakRadialMollifier {f : E → ℝ} (hf : Integrable f)
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l 1 ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVariationOn volume ⊤ f)) :=
  tendsto_interaction_of_weak_of_forall le_rfl
    (by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]) hϱ fun _ hψ ↦
    tendsto_interaction_one_of_isRadialMollifier hf.locallyIntegrable hψ

end AnalysisToolkit
