/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.FinitePerimeter.Weak

/-!
# Norm representations with asymptotically radial mollifiers

The theorems of Bourgain–Brezis–Mironescu and of Dávila for kernels `ϱ i x y` that are
asymptotically radial (`IsAsympRadialMollifier`) and compactly supported functions. Near the
diagonal the kernels are replaced by radial ones, and the differences are error terms.

## Main results

* `tendsto_interaction_of_isAsympRadialMollifier`,
  `tendsto_interaction_one_of_isAsympRadialMollifier`.
* `IsRadialMollifier.isWeakRadialMollifier`, `IsWeakRadialMollifier.isAsympRadialMollifier`: the
  relations between the three kinds of mollifiers.
* `isRadialMollifier_indicator_ball`: an example.

**Provenance.** MR4805837, `LinearStatistics/NormRepresentation.lean` (same author, Apache-2.0).
The radial profiles are no longer assumed to be nonnegative.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Inside the unit ball, dividing by the distance to the centre increases. -/
private lemma le_div_edist_rpow {p : ℝ} (hp : 0 ≤ p) {x y : E} (hy : y ∈ Metric.ball x 1)
    (a : ℝ≥0∞) : a ≤ a / edist x y ^ p := by
  have h1 : edist x y ^ p ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ hp
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_one.2 (Metric.mem_ball.1 hy).le
  simpa using ENNReal.div_le_div_left h1 a

/-- A finite number of `[0, ∞]` and a real number differ by at most the distance of their real
values. -/
private lemma ofReal_le_add_eNorm_sub {a : ℝ≥0∞} (ha : a ≠ ⊤) (b : ℝ) :
    ENNReal.ofReal b ≤ a + ‖a.toReal - b‖ₑ ∧ a ≤ ENNReal.ofReal b + ‖a.toReal - b‖ₑ := by
  have hr : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
  set c := a.toReal
  rw [hr, Real.eNorm_eq_ofReal_abs]
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [neg_abs_le (c - b)]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [le_abs_self (c - b)]

/-- If `∫ a_i → 1` and `∫ |a_i - b_i| → 0` with finite `a_i` and real `b_i`, then
`∫ b_i₊ → 1`. -/
private lemma tendsto_lintegral_ofReal_of_eNorm_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : ι → X → ℝ≥0∞} {b : ι → X → ℝ} (ha : ∀ i, Measurable (a i))
    (hb : ∀ i, Measurable (b i)) (hat : ∀ i x, a i x ≠ ⊤)
    (h1 : Tendsto (fun i ↦ ∫⁻ x, a i x ∂μ) l (𝓝 1))
    (h0 : Tendsto (fun i ↦ ∫⁻ x, ‖(a i x).toReal - b i x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (b i x) ∂μ) l (𝓝 1) := by
  have hm (i : ι) : Measurable fun x ↦ ‖(a i x).toReal - b i x‖ₑ :=
    ((ha i).ennreal_toReal.sub (hb i)).eNorm
  have hlow := ENNReal.Tendsto.sub h1 h0 (Or.inl ENNReal.one_ne_top)
  have hupp := h1.add h0
  rw [tsub_zero] at hlow
  rw [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun i ↦ ?_) fun i ↦ ?_
  · rw [tsub_le_iff_right]
    refine (lintegral_mono fun x ↦ (ofReal_le_add_eNorm_sub (hat i x) (b i x)).2).trans_eq ?_
    exact lintegral_add_right _ (hm i)
  · refine (lintegral_mono fun x ↦ (ofReal_le_add_eNorm_sub (hat i x) (b i x)).1).trans_eq ?_
    exact lintegral_add_left (ha i) _

/-- The translation `y = x₀ + v` for a radial function on a set of radii. -/
private lemma setLIntegral_preimage_norm_eq_dist (x₀ : E) (g : ℝ → ℝ≥0∞) (s : Set ℝ) :
    ∫⁻ v : E in (fun v ↦ ‖v‖) ⁻¹' s, g ‖v‖ = ∫⁻ y in (dist x₀) ⁻¹' s, g (dist x₀ y) := by
  have h := (measurePreserving_add_left volume x₀).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding (fun y ↦ g (dist x₀ y)) ((dist x₀) ⁻¹' s)
  simpa only [preimage, mem_ofPred_eq, dist_self_add_right] using h

/-- The radial profiles of the mollifiers carry asymptotically the whole mass in the unit ball
around a point of `K`, and none of it away from its centre. -/
private lemma tendsto_lintegral_ball_of_asymp {p : ℝ} (hp0 : 0 < p) {Ω : Set E}
    {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ) {K : Set E} (hK : IsCompact K)
    (hs : K ⊆ Ω) {x₀ : E} (hx₀ : x₀ ∈ K) {H : ι → ℝ → ℝ} (hHm : ∀ i, Measurable (H i))
    (hD : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1, ENNReal.ofReal (H i (dist x₀ y))) l (𝓝 1) ∧
      ∀ δ, 0 < δ → Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ,
        ENNReal.ofReal (H i (dist x₀ y))) l (𝓝 0) := by
  have hHd (i : ι) : Measurable fun y ↦ H i (dist x₀ y) :=
    (hHm i).comp (measurable_const.dist measurable_id)
  have hϱd (i : ι) : Measurable fun y ↦ ϱ i x₀ y :=
    (hϱ.measurable i).comp measurable_prodMk_left
  have hB : Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1, ϱ i x₀ y) l (𝓝 1) := by
    have h := (hϱ.tendsto_ball K hK hs).tendsto_at hx₀
    have h' := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_one] at h'
    refine h'.congr' ?_
    filter_upwards [h.eventually_const_lt zero_lt_one] with i hi
    exact ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 hi).2.ne
  have hD' : Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1,
      ‖(ϱ i x₀ y).toReal - H i (dist x₀ y)‖ₑ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ ↦ zero_le)
      fun i ↦ ?_
    refine le_trans ?_ (le_iSup₂ x₀ hx₀)
    exact setLIntegral_mono' measurableSet_ball fun y hy ↦ le_div_edist_rpow hp0.le hy _
  refine ⟨tendsto_lintegral_ofReal_of_eNorm_sub hϱd hHd (fun i ↦ hϱ.ne_top i x₀) hB hD',
    fun δ hδ ↦ ?_⟩
  have hlim := (hϱ.tendsto_compl_ball δ hδ K hK hs).add hD'
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  have h1 : ∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ, ENNReal.ofReal (H i (dist x₀ y)) ≤
      ∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ,
        (ϱ i x₀ y / edist x₀ y ^ p + ‖(ϱ i x₀ y).toReal - H i (dist x₀ y)‖ₑ) := by
    refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
    refine (ofReal_le_add_eNorm_sub (hϱ.ne_top i x₀ y) (H i (dist x₀ y))).1.trans ?_
    gcongr
    exact le_div_edist_rpow hp0.le hy.1 _
  have hm : Measurable fun y ↦ ‖(ϱ i x₀ y).toReal - H i (dist x₀ y)‖ₑ :=
    ((hϱd i).ennreal_toReal.sub (hHd i)).eNorm
  refine h1.trans ?_
  rw [lintegral_add_right _ hm]
  gcongr
  · refine le_trans (lintegral_mono_set fun y hy ↦ hy.2)
      (le_iSup₂ (f := fun x _ ↦ ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) x₀ hx₀)
  · exact sdiff_subset

/-- The radial profiles of the mollifiers, cut off at a radius `δ < 1`, are radial mollifiers. -/
private lemma isRadialMollifier_of_asymp {p : ℝ} (hp0 : 0 < p) {Ω : Set E}
    {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ) {K : Set E} (hK : IsCompact K)
    (hs : K ⊆ Ω) {x₀ : E} (hx₀ : x₀ ∈ K) {H : ι → ℝ → ℝ} (hHm : ∀ i, Measurable (H i))
    (hD : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsRadialMollifier E l fun i ↦ (Iio δ).indicator fun t ↦ ENNReal.ofReal (H i t) := by
  classical
  obtain ⟨hM, hT⟩ := tendsto_lintegral_ball_of_asymp hp0 hϱ hK hs hx₀ hHm hD
  have hball (δ' : ℝ) (h1 : δ' ≤ 1) (i : ι) :
      (∫⁻ y in Metric.ball x₀ δ', ENNReal.ofReal (H i (dist x₀ y))) +
        (∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ', ENNReal.ofReal (H i (dist x₀ y))) =
      ∫⁻ y in Metric.ball x₀ 1, ENNReal.ofReal (H i (dist x₀ y)) := by
    have h := lintegral_inter_add_sdiff (μ := volume)
      (fun y ↦ ENNReal.ofReal (H i (dist x₀ y))) (Metric.ball x₀ 1)
      (measurableSet_ball (x := x₀) (ε := δ'))
    rwa [inter_eq_self_of_subset_right (Metric.ball_subset_ball h1)] at h
  have hpre : (dist x₀) ⁻¹' Iio δ = Metric.ball x₀ δ := by
    ext y
    simp [dist_comm]
  have hpre0 : (fun v : E ↦ ‖v‖) ⁻¹' Iio δ = Metric.ball 0 δ := by
    ext y
    simp
  refine ⟨fun i ↦ (hHm i).ennreal_ofReal.indicator measurableSet_Iio, ?_, fun δ' hδ' ↦ ?_⟩
  · have hlim := ENNReal.Tendsto.sub hM (hT δ hδ) (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [(hT δ hδ).eventually_lt_const zero_lt_one] with i hi
    rw [← hball δ hδ1.le i, ENNReal.add_sub_cancel_right (hi.trans ENNReal.one_lt_top).ne,
      ← hpre, ← setLIntegral_preimage_norm_eq_dist x₀ (fun t ↦ ENNReal.ofReal (H i t)), hpre0,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun v ↦ ?_
    simp only [indicator_apply, mem_Iio, Metric.mem_ball, dist_zero_right]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hT δ' hδ')
      (fun _ ↦ zero_le) fun i ↦ ?_
    have hset : (dist x₀) ⁻¹' Ico δ' 1 = Metric.ball x₀ 1 \ Metric.ball x₀ δ' := by
      ext y
      simp [dist_comm, and_comm]
    rw [← hset, ← setLIntegral_preimage_norm_eq_dist x₀ (fun t ↦ ENNReal.ofReal (H i t)),
      ← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_indicator (measurable_norm measurableSet_Ico)]
    refine lintegral_mono fun v ↦ ?_
    simp only [indicator_apply, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt,
      mem_preimage, mem_Ico, mem_Iio]
    split_ifs with ha hb hc
    · exact le_rfl
    · exact absurd ⟨ha, hb.trans hδ1⟩ hc
    all_goals exact zero_le

/-- Comparison of two double integrals: a pointwise bound of the weights with an error `c` gives a
bound of the integrals with the error `∬ |f(x) - f(y)|^p c(x, y)`. -/
private lemma interaction_le_add {f : E → ℝ} (hf : Measurable f) {p : ℝ} {a b c : E → E → ℝ≥0∞}
    (hb : Measurable (Function.uncurry b))
    (h : ∀ x y, a x y / edist x y ^ p ≤ b x y / edist x y ^ p + c x y) :
    interaction p a f ≤ interaction p b f + ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * c x y := by
  have hd : Measurable (Function.uncurry fun x y : E ↦ ‖f x - f y‖ₑ ^ p) :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const p
  have hbm : Measurable (Function.uncurry fun x y : E ↦
      ‖f x - f y‖ₑ ^ p / edist x y ^ p * b x y) :=
    (hd.div ((measurable_fst.edist measurable_snd).pow_const p)).mul hb
  have hbi : Measurable fun x ↦ ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ p * b x y :=
    hbm.lintegral_prod_right'
  unfold interaction
  rw [← lintegral_add_left hbi]
  refine lintegral_mono fun x ↦ ?_
  have hbx : Measurable fun y ↦ ‖f x - f y‖ₑ ^ p / edist x y ^ p * b x y := hbm.of_uncurry_left
  rw [← lintegral_add_left hbx]
  refine lintegral_mono fun y ↦ ?_
  have hmul (d : ℝ≥0∞) : ‖f x - f y‖ₑ ^ p / edist x y ^ p * d =
      ‖f x - f y‖ₑ ^ p * (d / edist x y ^ p) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hmul, hmul, ← mul_add]
  gcongr
  exact h x y

/-- A symmetric weight, restricted to a symmetric region, whose integrals over the sections tend
to zero uniformly on a set containing the support of `f ∈ L^p` gives a double integral that tends
to zero. -/
private lemma tendsto_lintegral_eNorm_sub_rpow_mul_indicator {p : ℝ} (hp : 0 < p) {f : E → ℝ}
    (hf : Measurable f) (hN : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤) {K : Set E} (hfK : ∀ x, f x ≠ 0 → x ∈ K)
    {S : E → Set E} (hS : MeasurableSet {q : E × E | q.2 ∈ S q.1})
    (hSs : ∀ x y, y ∈ S x ↔ x ∈ S y) {w : ι → E → E → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (hws : ∀ i x y, w i x y = w i y x)
    (h0 : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in S x, w i x y) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * (S x).indicator (w i x) y) l (𝓝 0) := by
  classical
  refine tendsto_lintegral_eNorm_sub_rpow_mul hf hp hN
    (w := fun i x y ↦ (S x).indicator (w i x) y) (fun i ↦ (hw i).indicator hS)
    (fun i x y ↦ ?_) h0 fun i x hx ↦ ?_
  · simp only [indicator_apply, hSs x y, hws i x y]
  · have hSx : MeasurableSet (S x) := measurable_prodMk_left hS
    rw [lintegral_indicator hSx]
    exact le_iSup₂ (f := fun x _ ↦ ∫⁻ y in S x, w i x y) x (hfK x hx)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A finite weight and the radial weight `h 1_{r < δ}` differ, divided by `|x - y|^p`, by at most
the error near the diagonal and the weight away from it. -/
private lemma indicator_div_edist_rpow_le_add {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ℝ → ℝ) (δ p : ℝ)
    (x y : E) :
    (Iio δ).indicator (fun t ↦ ENNReal.ofReal (h t)) (dist x y) / edist x y ^ p ≤
        a / edist x y ^ p + (Metric.ball x δ).indicator
          (fun y ↦ ‖a.toReal - h (dist x y)‖ₑ / edist x y ^ p) y ∧
      a / edist x y ^ p ≤
        (Iio δ).indicator (fun t ↦ ENNReal.ofReal (h t)) (dist x y) / edist x y ^ p +
          ((Metric.ball x δ)ᶜ.indicator (fun y ↦ a / edist x y ^ p) y +
            (Metric.ball x δ).indicator
              (fun y ↦ ‖a.toReal - h (dist x y)‖ₑ / edist x y ^ p) y) := by
  classical
  have hab := ofReal_le_add_eNorm_sub ha (h (dist x y))
  by_cases hd : dist x y < δ
  · have h' : y ∈ Metric.ball x δ := by rwa [Metric.mem_ball, dist_comm]
    simp only [indicator_of_mem (show dist x y ∈ Iio δ from hd), indicator_of_mem h',
      indicator_of_notMem (show y ∉ (Metric.ball x δ)ᶜ from not_not_intro h'), zero_add,
      ← ENNReal.add_div]
    exact ⟨ENNReal.div_le_div_right hab.1 _, ENNReal.div_le_div_right hab.2 _⟩
  · have h' : y ∉ Metric.ball x δ := by rwa [Metric.mem_ball, dist_comm]
    simp only [indicator_of_notMem (show dist x y ∉ Iio δ from hd),
      indicator_of_notMem h', indicator_of_mem (show y ∈ (Metric.ball x δ)ᶜ from h'),
      add_zero, ENNReal.zero_div, zero_add]
    exact ⟨zero_le, le_rfl⟩

/-- If two families of weights differ, divided by `|x - y|^p`, by errors whose double integrals
tend to zero, then the double integrals with them have the same limit. -/
private lemma tendsto_interaction_of_le_add_error {f : E → ℝ} (hf : Measurable f) {p : ℝ}
    {a b F G : ι → E → E → ℝ≥0∞} (ha : ∀ i, Measurable (Function.uncurry (a i)))
    (hb : ∀ i, Measurable (Function.uncurry (b i)))
    (hF : ∀ i, Measurable (Function.uncurry (F i)))
    (hba : ∀ i x y, b i x y / edist x y ^ p ≤ a i x y / edist x y ^ p + G i x y)
    (hab : ∀ i x y, a i x y / edist x y ^ p ≤ b i x y / edist x y ^ p + (F i x y + G i x y))
    (hEF : Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) l (𝓝 0))
    (hEG : Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y) l (𝓝 0)) {L : ℝ≥0∞}
    (hL : Tendsto (fun i ↦ interaction p (b i) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (a i) f) l (𝓝 L) := by
  have hBA (i : ι) : interaction p (b i) f ≤
      interaction p (a i) f + ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y :=
    interaction_le_add hf (ha i) (hba i)
  have hAB (i : ι) : interaction p (a i) f ≤ interaction p (b i) f +
      ((∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) +
        ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y) := by
    refine (interaction_le_add hf (c := fun x y ↦ F i x y + G i x y) (hb i) (hab i)).trans_eq ?_
    have h3 : Measurable (Function.uncurry fun x y ↦ ‖f x - f y‖ₑ ^ p * F i x y) :=
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const p).mul (hF i)
    have h4 (x : E) : ∫⁻ y, ‖f x - f y‖ₑ ^ p * (F i x y + G i x y) =
        (∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) + ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y := by
      simp only [mul_add]
      exact lintegral_add_left (h3.comp measurable_prodMk_left) _
    have h5 : Measurable fun x ↦ ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y := h3.lintegral_prod_right'
    simp only [h4]
    rw [lintegral_add_left h5]
  have hlow := ENNReal.Tendsto.sub hL hEG (Or.inr ENNReal.zero_ne_top)
  have hupp := hL.add (hEF.add hEG)
  rw [tsub_zero] at hlow
  rw [add_zero, add_zero] at hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
    (fun i ↦ tsub_le_iff_right.2 (hBA i)) hAB

/-- Replacement of the mollifiers near the diagonal: if the weights `ϱ_i` are concentrated on the
diagonal and close to `h_i(|x - y|)` for `|x - y| < δ`, around the points of a set that contains
the support of `f ∈ L^p`, then the double integrals with `ϱ_i` and with `h_i 1_{r < δ}` have the
same limit. -/
private lemma tendsto_interaction_of_close_to_radial {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : Measurable f) (hN : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤) {K : Set E} (hfK : ∀ x, f x ≠ 0 → x ∈ K)
    {ϱ : ι → E → E → ℝ≥0∞} (hm : ∀ i, Measurable (Function.uncurry (ϱ i)))
    (hsym : ∀ i x y, ϱ i x y = ϱ i y x) (hne : ∀ i x y, ϱ i x y ≠ ⊤) {H : ι → ℝ → ℝ}
    (hHm : ∀ i, Measurable (H i)) {δ : ℝ}
    (hfar : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) l
      (𝓝 0))
    (hnear : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x δ,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0)) {L : ℝ≥0∞}
    (hL : Tendsto (fun i ↦ interaction p
      (fun x y ↦ (Iio δ).indicator (fun t ↦ ENNReal.ofReal (H i t)) (dist x y)) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l (𝓝 L) := by
  classical
  set ψ : ι → ℝ → ℝ≥0∞ := fun i ↦ (Iio δ).indicator fun t ↦ ENNReal.ofReal (H i t)
  -- the weights of the two error terms
  set F : ι → E → E → ℝ≥0∞ := fun i x y ↦
    (Metric.ball x δ)ᶜ.indicator (fun y ↦ ϱ i x y / edist x y ^ p) y
  set G : ι → E → E → ℝ≥0∞ := fun i x y ↦ (Metric.ball x δ).indicator
    (fun y ↦ ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) y
  have hball_set : MeasurableSet {q : E × E | q.2 ∈ Metric.ball q.1 δ} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have hed : Measurable fun q : E × E ↦ edist q.1 q.2 ^ p :=
    (measurable_fst.edist measurable_snd).pow_const p
  have hdm : Measurable fun q : E × E ↦ dist q.1 q.2 := measurable_fst.dist measurable_snd
  have hψm (i : ι) : Measurable (Function.uncurry fun x y : E ↦ ψ i (dist x y)) :=
    ((hHm i).ennreal_ofReal.indicator measurableSet_Iio).comp hdm
  have hFm (i : ι) : Measurable (Function.uncurry (F i)) :=
    ((hm i).div hed).indicator hball_set.compl
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hball_symm (x y : E) : y ∈ Metric.ball x δ ↔ x ∈ Metric.ball y δ := Metric.mem_ball_comm
  have hEF : Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) l (𝓝 0) :=
    tendsto_lintegral_eNorm_sub_rpow_mul_indicator hp0 hf hN hfK
      (S := fun x ↦ (Metric.ball x δ)ᶜ) hball_set.compl (fun x y ↦ not_congr (hball_symm x y))
      (w := fun i x y ↦ ϱ i x y / edist x y ^ p) (fun i ↦ (hm i).div hed)
      (fun i x y ↦ by rw [hsym i x y, edist_comm]) hfar
  have hEG : Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y) l (𝓝 0) :=
    tendsto_lintegral_eNorm_sub_rpow_mul_indicator hp0 hf hN hfK
      (S := fun x ↦ Metric.ball x δ) hball_set hball_symm
      (w := fun i x y ↦ ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p)
      (fun i ↦ (((hm i).ennreal_toReal.sub ((hHm i).comp hdm)).eNorm).div hed)
      (fun i x y ↦ by rw [hsym i x y, edist_comm, dist_comm]) hnear
  -- the pointwise comparison of the weights
  have hpt (i : ι) (x y : E) :
      ψ i (dist x y) / edist x y ^ p ≤ ϱ i x y / edist x y ^ p + G i x y ∧
      ϱ i x y / edist x y ^ p ≤ ψ i (dist x y) / edist x y ^ p + (F i x y + G i x y) :=
    indicator_div_edist_rpow_le_add (hne i x y) (H i) δ p x y
  exact tendsto_interaction_of_le_add_error hf hm hψm hFm (fun i x y ↦ (hpt i x y).1)
    (fun i x y ↦ (hpt i x y).2) hEF hEG hL

/-- The norm representation for asymptotically radial mollifiers from the one for radial
mollifiers: near the diagonal the kernels are replaced by radial ones. -/
private lemma tendsto_interaction_asympRadial_of_forall {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) (hc : HasCompactSupport f) {Ω : Set E}
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ)
    {x₀ : E} (hx₀ : x₀ ∈ tsupport f) {L : ℝ≥0∞}
    (hL : ∀ ψ : ι → ℝ → ℝ≥0∞, IsRadialMollifier E l ψ →
      Tendsto (fun i ↦ interaction p (fun x y ↦ ψ i (dist x y)) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l (𝓝 L) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set K := tsupport f
  have hK : IsCompact K := hc
  -- a measurable representative that vanishes outside the support
  set f' := K.indicator (hf.aestronglyMeasurable.mk f)
  have hae : f =ᵐ[volume] f' := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases h : x ∈ K
    · simp only [f', indicator_of_mem h, ← hx]
    · simp only [f', indicator_of_notMem h, image_eq_zero_of_notMem_tsupport h]
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
    (isClosed_tsupport f).measurableSet
  have hNt : ∫⁻ x, ‖f' x‖ₑ ^ p ≠ ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal p)
      (by simpa using hp0) ENNReal.ofReal_ne_top (hf.ae_eq hae).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.ne
  simp only [interaction_congr_ae p _ hae] at hL ⊢
  obtain ⟨H, hHm, hHc⟩ := hϱ.exists_radial
  -- the cut-off radius; any number in `(0, 1)` works
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine tendsto_interaction_of_close_to_radial hp hfm
    hNt (fun x hx ↦ mem_of_indicator_ne_zero hx)
    hϱ.measurable hϱ.symm hϱ.ne_top hHm (hϱ.tendsto_compl_ball _ hδ K hK hs) ?_
    (hL _ (isRadialMollifier_of_asymp hp0 hϱ hK hs hx₀ hHm (hHc K hK hs) hδ hδ1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hHc K hK hs)
    (fun _ ↦ zero_le) fun i ↦ iSup₂_mono fun x _ ↦ ?_
  exact lintegral_mono_set (Metric.ball_subset_ball hδ1.le)

/-- A function with empty support has no interaction and no energy. -/
private lemma eq_zero_of_tsupport_eq_empty {p : ℝ} (hp : 0 < p) {f : E → ℝ}
    (h : tsupport f = ∅) (ϱ : E → E → ℝ≥0∞) :
    interaction p ϱ f = 0 ∧ gradEnergy p f = 0 ∧ totalVariationOn volume ⊤ f = 0 := by
  obtain rfl : f = 0 := tsupport_eq_empty_iff.1 h
  have h0 : HasWeakFDerivOn (volume : Measure E) ⊤ (0 : E → ℝ) 0 := hasWeakFDerivOn_zero
  refine ⟨?_, ?_, totalVariationOn_zero⟩
  · simp [interaction, ENNReal.zero_rpow_of_pos hp]
  · simp [h0.gradEnergy_eq, hp, ← ofReal_norm]

/-- **Asymptotically radial mollifiers**, `1 < p < ∞`: if `f ∈ L^p` has compact support contained
in `Ω` and `ϱ i` are asymptotically radial `p`-mollifiers in `Ω`, the double integrals tend to
`K_{d,p} ∫ ‖Df‖^p`. -/
theorem tendsto_interaction_of_isAsympRadialMollifier {p : ℝ} (hp : 1 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) (hc : HasCompactSupport f)
    {Ω : Set E} (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞}
    (hϱ : IsAsympRadialMollifier l p Ω ϱ) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  rcases (tsupport f).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · have h0 := eq_zero_of_tsupport_eq_empty (zero_lt_one.trans hp) h
    simp only [(h0 _).1, (h0 (fun _ _ ↦ 0)).2.1, mul_zero]
    exact tendsto_const_nhds
  exact tendsto_interaction_asympRadial_of_forall hp.le hf hc hs hϱ hx₀ fun _ hψ ↦
    tendsto_interaction_of_isRadialMollifier (hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp.le))
      hp hψ

/-- **Asymptotically radial mollifiers**, `p = 1`: if `f` is integrable with compact support
contained in `Ω` and `ϱ i` are asymptotically radial `1`-mollifiers in `Ω`, the double integrals
tend to `K_{d,1}` times the total variation of `f`. -/
theorem tendsto_interaction_one_of_isAsympRadialMollifier {f : E → ℝ} (hf : Integrable f)
    (hc : HasCompactSupport f) {Ω : Set E}
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l 1 Ω ϱ) :
    Tendsto (fun i ↦ interaction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVariationOn volume ⊤ f)) := by
  rcases (tsupport f).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · have h0 := eq_zero_of_tsupport_eq_empty one_pos h
    simp only [(h0 _).1, (h0 (fun _ _ ↦ 0)).2.2, mul_zero]
    exact tendsto_const_nhds
  exact tendsto_interaction_asympRadial_of_forall le_rfl
    (by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]) hc hs hϱ hx₀ fun _ hψ ↦
    tendsto_interaction_one_of_isRadialMollifier hf.locallyIntegrable hψ

/-! ### Relations between the mollifiers, and an example -/

/-- A family of radial mollifiers is a family of weak radial `p`-mollifiers for every `p ≥ 0`. -/
theorem IsRadialMollifier.isWeakRadialMollifier {p : ℝ} (hp : 0 ≤ p) {ϱ : ι → ℝ → ℝ≥0∞}
    (h : IsRadialMollifier E l ϱ) : IsWeakRadialMollifier E l p ϱ := by
  refine ⟨h.measurable, fun δ hδ ↦ ?_, ?_⟩
  · have h1 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal δ ^ p)⁻¹)
      (h.tendsto_compl_ball δ hδ) (.inr (by simp [ENNReal.rpow_eq_zero_iff, hδ, hp.not_gt]))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun i ↦ ?_
    dsimp only
    rw [← lintegral_const_mul' _ _ (by simp [ENNReal.rpow_eq_zero_iff, hδ, hp.not_gt])]
    refine setLIntegral_mono' measurableSet_ball.compl fun x hx ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
    gcongr
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  · have h0 := h.tendsto_compl_ball 1 one_pos
    have h2 := ENNReal.Tendsto.sub h.tendsto_lintegral h0 (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h0.eventually_lt_const zero_lt_one] with i hi
    rw [← lintegral_add_compl (μ := volume) (fun x : E ↦ ϱ i ‖x‖)
      (measurableSet_ball (x := (0 : E)) (ε := 1)),
      ENNReal.add_sub_cancel_right (hi.trans ENNReal.one_lt_top).ne]

/-- Finite weak radial `p`-mollifiers `ϱ i` give the asymptotically radial `p`-mollifiers
`ϱ i (dist x y)`, in every set. -/
theorem IsWeakRadialMollifier.isAsympRadialMollifier {p : ℝ} {ϱ : ι → ℝ → ℝ≥0∞}
    (h : IsWeakRadialMollifier E l p ϱ) (hfin : ∀ i t, ϱ i t ≠ ⊤) (Ω : Set E) :
    IsAsympRadialMollifier l p Ω fun i (x y : E) ↦ ϱ i (dist x y) := by
  have hb (x : E) (δ : ℝ) : (dist x) ⁻¹' Iio δ = Metric.ball x δ := by ext y; simp [dist_comm]
  have hb0 (δ : ℝ) : (fun v : E ↦ ‖v‖) ⁻¹' Iio δ = Metric.ball 0 δ := by ext y; simp
  have hc (x : E) (δ : ℝ) : (dist x) ⁻¹' (Iio δ)ᶜ = (Metric.ball x δ)ᶜ := by
    rw [preimage_compl, hb]
  have hc0 (δ : ℝ) : (fun v : E ↦ ‖v‖) ⁻¹' (Iio δ)ᶜ = (Metric.ball 0 δ)ᶜ := by
    rw [preimage_compl, hb0]
  refine ⟨fun i ↦ (h.measurable i).comp (measurable_fst.dist measurable_snd),
    fun δ hδ K _ _ ↦ ?_, fun K _ _ ↦ ?_, ⟨fun i t ↦ (ϱ i t).toReal,
      fun i ↦ (h.measurable i).ennreal_toReal, fun K _ _ ↦ ?_⟩,
    fun i x y ↦ hfin i _, fun i x y ↦ by rw [dist_comm]⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto_compl_ball δ hδ) (fun _ ↦ zero_le) fun i ↦ iSup₂_le fun x _ ↦ le_of_eq ?_
    have := setLIntegral_preimage_norm_eq_dist x (fun t ↦ ϱ i t / ENNReal.ofReal t ^ p) (Iio δ)ᶜ
    rw [hc, hc0] at this
    simpa only [edist_dist, ofReal_norm] using this.symm
  · have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h.tendsto_ball
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 h1) ε hε] with i hi x _
    have := setLIntegral_preimage_norm_eq_dist x (ϱ i) (Iio 1)
    rw [hb, hb0] at this
    rw [← this, dist_comm]
    simpa using hi
  · simp only [sub_self, eNorm_zero, ENNReal.zero_div, lintegral_zero]
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    symm
    exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) zero_le

/-- An example of radial mollifiers: the normalized indicators of the balls of radius
`1 / (n + 1)`. -/
theorem isRadialMollifier_indicator_ball : IsRadialMollifier E atTop fun (n : ℕ) ↦
    (Iio (1 / ((n : ℝ) + 1))).indicator
      fun _ ↦ (volume (Metric.ball (0 : E) (1 / (n + 1))))⁻¹ := by
  have hi (n : ℕ) (c : ℝ≥0∞) (x : E) : (Iio (1 / ((n : ℝ) + 1))).indicator (fun _ ↦ c) ‖x‖ =
      (Metric.ball (0 : E) (1 / (n + 1))).indicator (fun _ ↦ c) x := by
    by_cases h : ‖x‖ < 1 / ((n : ℝ) + 1)
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by simpa using h)]
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by simpa using h)]
  refine ⟨fun n ↦ measurable_const.indicator measurableSet_Iio, ?_, fun δ hδ ↦ ?_⟩
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    simp only [hi]
    rw [lintegral_indicator_const measurableSet_ball, ENNReal.inv_mul_cancel
      (Metric.measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne]
  · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually_lt_const hδ] with n hn
    symm
    rw [setLIntegral_eq_zero_iff measurableSet_ball.compl]
    · refine ae_of_all _ fun x hx ↦ ?_
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      exact indicator_of_notMem (by simpa using hn.le.trans hx) _
    · exact (measurable_const.indicator measurableSet_Iio).comp measurable_norm

end AnalysisToolkit
