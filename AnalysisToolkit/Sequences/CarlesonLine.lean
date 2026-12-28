/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sequences.Carleson

/-!
# Carleson measures and sequences on the real line

Carleson measures for the discs centred on `ℝ ⊆ ℂ` (two-sided Carleson measures), Carleson
sequences, and Poisson integrals of Carleson measures.

## Main results

* `isCarleson_range_ofReal_iff`: `IsCarleson (range ofReal)` is the two-sided Carleson condition.
* `isCarlesonWith_volume_strip`: area on a horizontal strip.
* `exists_isCarlesonWith_one_add_abs_im`: for a separated set `Λ` with `∑ |Im a| δ_a` Carleson, the
  measure `∑ (1 + |Im a|) δ_a` is Carleson at scales `r ≥ 1`.
* `isCarleson_image_add_ofReal_mul_I`: stability under vertical translations.
* `IsCarlesonWith.lintegral_poisson_le_three_mul`,
  `IsCarlesonWith.setLIntegral_compl_ball_one_div_norm_sub_sq_le`: Poisson integrals.
* `integral_univ_inv_sub_sq_add_sq`: `∫ dx / ((x - a)² + y²) = π / |y|`.
* `integrable_inv_sub_sq_add_sq`: the function is integrable if `y ≠ 0`.

A sequence with weights `c` is the measure `(Measure.count.restrict Λ).withDensity c`.

**Provenance.** `OrtegaCerdaSeip/Carleson/{Basic, Sequences, Poisson}.lean` of MR1682065 (same
author, Apache-2.0). Changes: stated with `IsCarlesonWith`; separation is Euclidean separation (the
source assumes separation for `|z - w| / (1 + |z - w̄|)`, which is stronger). The integral
`∫ dx / ((x - a)² + y²)` with its integrability is added here: for `y > 0` it is Mathlib's Cauchy
distribution without the normalization (`ProbabilityTheory.integral_cauchyPDFReal_eq_one`,
`ProbabilityTheory.integrable_cauchyPDFReal`).
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal Real

namespace AnalysisToolkit

/-! ## The two-sided condition -/

/-- Carleson for the discs centred on the real line: `ν (ball x r) ≤ C r` for all `x ∈ ℝ`, `r > 0`.
The right-hand side is `IsTwoSidedCarleson ν` of MR1682065 and MR1949832, unfolded. -/
theorem isCarleson_range_ofReal_iff {ν : Measure ℂ} :
    IsCarleson (range ofReal) ν ↔
      ∃ C : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball (x : ℂ) r) ≤ C * ENNReal.ofReal r := by
  refine exists_congr fun K ↦ ⟨fun h x r hr ↦ h _ (mem_range_self x) r hr hr.le, fun h ↦ ?_⟩
  rintro _ ⟨x, rfl⟩ r hr _
  exact h x r hr

/-- The two-sided Carleson condition for a sequence: `∑_{a ∈ Λ ∩ D(x,r)} |Im a| ≤ C r`. The
left-hand side is `IsTwoSidedCarlesonSeq Λ` of MR1682065, unfolded. -/
theorem exists_tsum_abs_im_le_iff_isCarleson (Λ : Set ℂ) :
    (∃ C : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r) ↔
      IsCarleson (range ofReal)
        ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal |w.im|) := by
  simp only [isCarleson_range_ofReal_iff,
    count_restrict_withDensity_apply _ _ measurableSet_ball]

/-- The reflection `z ↦ conj z` preserves Carleson measures on the real line. -/
theorem IsCarlesonWith.map_conj {ν : Measure ℂ} {K : ℝ≥0} {r₀ : ℝ}
    (h : IsCarlesonWith (range ofReal) r₀ ν K) :
    IsCarlesonWith (range ofReal) r₀ (ν.map (starRingEnd ℂ)) K := by
  refine h.map Complex.continuous_conj.measurable ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨_, mem_range_self x, fun r z hz ↦ ?_⟩
  rw [mem_preimage, mem_ball, ← conj_ofReal x, Complex.dist_conj_conj] at hz
  exact hz

/-- Area on the strip `a ≤ Im z ≤ b` is a Carleson measure on the real line, with constant
`2 (b - a)`. -/
theorem isCarlesonWith_volume_strip (a b : ℝ) :
    IsCarlesonWith (range ofReal) 0 (volume.restrict {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
      (2 * (b - a)).toNNReal := by
  rcases lt_or_ge b a with hab | hab
  · have : {z : ℂ | a ≤ z.im ∧ z.im ≤ b} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ (hz.1.trans hz.2).not_gt hab
    intro x _ r _ _
    simp [this]
  rintro _ ⟨x, rfl⟩ r hr _
  rw [Measure.restrict_apply measurableSet_ball]
  have hsub : ball (x : ℂ) r ∩ {z : ℂ | a ≤ z.im ∧ z.im ≤ b} ⊆
      Ioo (x - r) (x + r) ×ℂ Icc a b := by
    rintro z ⟨hz, hzs⟩
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt hz
    rw [sub_re, ofReal_re, abs_lt] at h1
    exact ⟨⟨by linarith, by linarith⟩, hzs⟩
  refine (measure_mono hsub).trans_eq ?_
  have hvol : volume (Ioo (x - r) (x + r) ×ℂ Icc a b) =
      ENNReal.ofReal (x + r - (x - r)) * ENNReal.ofReal (b - a) := by
    rw [← Real.volume_Ioo, ← Real.volume_Icc, ← Measure.prod_prod, ← Measure.volume_eq_prod]
    exact volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Icc).nullMeasurableSet
  rw [hvol, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-! ## Carleson sequences -/

/-- A `δ`-separated set has at most `4 (r + δ)(2A + δ)/(πδ²)` points in the rectangle
`{t < Re z < t + r, |Im z| < A}`. -/
theorem encard_inter_rect_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b) (t r A : ℝ) :
    ((Λ ∩ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (4 * (r + δ) * (2 * A + δ) / (Real.pi * δ ^ 2)) := by
  set R := {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}
  rcases (Λ ∩ R).eq_empty_or_nonempty with h0 | ⟨z₀, -, h1, h2, h3⟩
  · simp [h0]
  have hr : 0 < r := by linarith
  have hA : 0 < A := (abs_nonneg _).trans_lt h3
  have hd : (Λ ∩ R).PairwiseDisjoint fun a ↦ ball a (δ / 2) := by
    simpa only [dBall_dist, inter_univ] using
      (pairwiseDisjoint_dBall (S := univ) (fun a _ b _ ↦ dist_comm a b)
        (fun a _ b _ c _ ↦ dist_triangle a b c) (subset_univ Λ) hΛ).subset inter_subset_left
  set T := Ioo (t - δ / 2) (t + r + δ / 2) ×ℂ Icc (-A - δ / 2) (A + δ / 2)
  have hsub : ∀ a ∈ Λ ∩ R, ball a (δ / 2) ⊆ T := by
    rintro a ⟨-, ha1, ha2, ha3⟩ w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    have him := (Complex.abs_im_le_norm (w - a)).trans_lt hw
    rw [sub_re, abs_lt] at hre
    rw [sub_im, abs_lt] at him
    rw [abs_lt] at ha3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hT : volume T = ENNReal.ofReal ((r + δ) * (2 * A + δ)) := by
    have : volume T = volume (Ioo (t - δ / 2) (t + r + δ / 2)) *
        volume (Icc (-A - δ / 2) (A + δ / 2)) := by
      rw [← Measure.prod_prod, ← Measure.volume_eq_prod]
      exact volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Icc).nullMeasurableSet
    rw [this, Real.volume_Ioo, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hpack := encard_mul_le_measure volume hd (T := T)
    (c := ENNReal.ofReal (Real.pi * (δ / 2) ^ 2)) (fun _ _ ↦ measurableSet_ball) hsub
    fun a _ ↦ le_of_eq <| by
      rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hc : ENNReal.ofReal (Real.pi * (δ / 2) ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [hT, ← ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos (by positivity)] at hpack
  refine hpack.trans_eq (congrArg _ ?_)
  field_simp
  ring

/-- Points of a Carleson sequence far from the real line are sparse:
`A · #{a ∈ Λ ∩ D(x, r) : |Im a| ≥ A} ≤ K r`. -/
theorem ofReal_mul_encard_le_of_isCarlesonWith {Λ : Set ℂ} {K : ℝ≥0}
    (h : IsCarlesonWith (range ofReal) 0
      ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal |w.im|) K)
    (x : ℝ) {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}).encard ≤ K * ENNReal.ofReal r := by
  have h1 := h _ (mem_range_self x) r hr hr.le
  rw [count_restrict_withDensity_apply _ _ measurableSet_ball] at h1
  refine le_trans ?_ h1
  calc ENNReal.ofReal A * ((Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}).encard : ℝ≥0∞)
      = ∑' _ : ↥(Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}), ENNReal.ofReal A := by
        rw [ENNReal.tsum_set_const, mul_comm]
    _ ≤ ∑' w : ↥(Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}), ENNReal.ofReal |(w : ℂ).im| :=
        tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal w.property.2
    _ ≤ ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| :=
        tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal |w.im|) inter_subset_left

/-- If `Λ` is separated and `∑_{a ∈ Λ} |Im a| δ_a` is a Carleson measure, then
`∑_{a ∈ Λ} (1 + |Im a|) δ_a` is a Carleson measure at the scales `r ≥ 1`. -/
theorem exists_isCarlesonWith_one_add_abs_im {Λ : Set ℂ} (hsep : IsSeparatedFor dist Λ)
    (hC : IsCarleson (range ofReal)
      ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal |w.im|)) :
    ∃ K : ℝ≥0, IsCarlesonWith (range ofReal) 1
      ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal (1 + |w.im|)) K := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep
  obtain ⟨K, hK⟩ := hC
  set C : ℝ := 4 * (2 + δ) ^ 2 / (Real.pi * δ ^ 2) with hCdef
  refine ⟨K + C.toNNReal + K, ?_⟩
  rintro _ ⟨x, rfl⟩ r hr0 hr
  rw [count_restrict_withDensity_apply _ _ measurableSet_ball]
  have hcover : Λ ∩ ball (x : ℂ) r ⊆ (Λ ∩ ball (x : ℂ) r ∩ {w | 1 ≤ |w.im|}) ∪
      (Λ ∩ {z : ℂ | x - r < z.re ∧ z.re < x - r + 2 * r ∧ |z.im| < 1}) := by
    rintro w ⟨hwΛ, hw⟩
    by_cases him : 1 ≤ |w.im|
    · exact Or.inl ⟨⟨hwΛ, hw⟩, him⟩
    · rw [mem_ball, dist_eq_norm] at hw
      have := (Complex.abs_re_le_norm (w - x)).trans_lt hw
      rw [sub_re, ofReal_re, abs_lt] at this
      exact Or.inr ⟨hwΛ, by linarith, by linarith, not_le.1 him⟩
  have hcount1 : ((Λ ∩ ball (x : ℂ) r ∩ {w | 1 ≤ |w.im|}).encard : ℝ≥0∞) ≤
      K * ENNReal.ofReal r := by
    have := ofReal_mul_encard_le_of_isCarlesonWith hK x hr0 1
    rwa [ENNReal.ofReal_one, one_mul] at this
  have hcount2 : ((Λ ∩ {z : ℂ | x - r < z.re ∧ z.re < x - r + 2 * r ∧ |z.im| < 1}).encard : ℝ≥0∞)
      ≤ C.toNNReal * ENNReal.ofReal r := by
    refine (encard_inter_rect_le hδ hΛ _ _ _).trans ?_
    change _ ≤ ENNReal.ofReal C * ENNReal.ofReal r
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hCdef, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hr hδ.le]
  have hsum : ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ≤ K * ENNReal.ofReal r := by
    have := hK _ (mem_range_self x) r hr0 hr0.le
    rwa [count_restrict_withDensity_apply _ _ measurableSet_ball] at this
  have hsplit : ∀ w : ↥(Λ ∩ ball (x : ℂ) r),
      ENNReal.ofReal (1 + |(w : ℂ).im|) = 1 + ENNReal.ofReal |(w : ℂ).im| := fun w ↦ by
    rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  rw [tsum_congr hsplit, tsum_add, ENNReal.tsum_set_one, ENNReal.coe_add,
    ENNReal.coe_add, add_mul, add_mul]
  refine add_le_add ?_ hsum
  refine (ENat.toENNReal_le.2 ((encard_le_encard hcover).trans (encard_union_le _ _))).trans ?_
  rw [ENat.toENNReal_add]
  exact add_le_add hcount1 hcount2

/-- In a discrete set the sum of `|Im a|` over a disc of radius `r ≤ 1` centred on the real line
is `O(r)`: the disc has a bounded number of points, each of height `< r`. -/
private theorem tsum_abs_im_le_of_le_one {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → δ ≤ dist u v) (x : ℝ) {r : ℝ} (hr1 : r ≤ 1) :
    ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|
      ≤ ((2 / δ + 1) ^ 2).toNNReal * ENNReal.ofReal r := by
  rcases le_or_gt r 0 with hr | hr
  · have : IsEmpty ↥(Λ ∩ ball (x : ℂ) r) := by rw [ball_eq_empty.2 hr, inter_empty]; infer_instance
    simp
  have hcount : ((Λ ∩ ball (x : ℂ) r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 / δ + 1) ^ 2) := by
    refine (encard_inter_ball_le hδ hΛ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Complex.finrank_real_complex]
    gcongr
    linarith
  have him : ∀ w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ≤ ENNReal.ofReal r :=
    fun w ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (Complex.abs_im_le_norm ((w : ℂ) - x)).trans_lt
        (by rw [← dist_eq_norm]; exact w.property.2 : ‖(w : ℂ) - x‖ < r)
      simpa using h1.le
  refine (tsum_le_tsum him).trans ?_
  rw [ENNReal.tsum_set_const]
  exact mul_le_mul_left hcount _

/-- The sum of `|Im|` of the vertical translates over a disc of radius `r ≥ 1`, by pulling back to
the disc of radius `r + |a|`. -/
private theorem tsum_abs_im_image_add_le {Λ : Set ℂ} {K : ℝ≥0}
    (hK : IsCarlesonWith (range ofReal) 1
      ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal (1 + |w.im|)) K)
    (a x : ℝ) {r : ℝ} (hr1 : 1 ≤ r) :
    ∑' w : ↥((fun w ↦ w + a * I) '' Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|
      ≤ ((1 + |a|).toNNReal * K * (1 + |a|).toNNReal : ℝ≥0) * ENNReal.ofReal r := by
  set e : ℂ → ℂ := fun w ↦ w + a * I with he
  have he_inj : Function.Injective e := add_left_injective _
  have ha : 0 ≤ |a| := abs_nonneg a
  have hbig := hK _ (mem_range_self x) (r + |a|) (by linarith) (by linarith)
  rw [count_restrict_withDensity_apply _ _ measurableSet_ball] at hbig
  rw [← image_inter_preimage e Λ,
    tsum_image (fun w : ℂ ↦ ENNReal.ofReal |w.im|) he_inj.injOn]
  have hsub : Λ ∩ e ⁻¹' ball (x : ℂ) r ⊆ Λ ∩ ball (x : ℂ) (r + |a|) := by
    rintro w ⟨hw, hwb⟩
    refine ⟨hw, ?_⟩
    rw [mem_preimage, mem_ball] at hwb
    rw [mem_ball]
    have hd : dist w (e w) = |a| := by simp [he]
    linarith [dist_triangle w (e w) x]
  have hpt : ∀ w : ↥(Λ ∩ e ⁻¹' ball (x : ℂ) r), ENNReal.ofReal |(e w).im| ≤
      ENNReal.ofReal (1 + |a|) * ENNReal.ofReal (1 + |(w : ℂ).im|) := fun w ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have him : (e w).im = (w : ℂ).im + a := by simp [he]
    rw [him]
    nlinarith [abs_add_le (w : ℂ).im a, abs_nonneg (w : ℂ).im,
      mul_nonneg ha (abs_nonneg (w : ℂ).im)]
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right ((tsum_mono_subtype
    (fun w : ℂ ↦ ENNReal.ofReal (1 + |w.im|)) hsub).trans hbig) _).trans ?_
  refine (show _ ≤ ENNReal.ofReal (1 + |a|) * (K * ENNReal.ofReal ((1 + |a|) * r)) by
    gcongr; nlinarith).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, ENNReal.coe_mul]
  -- `toNNReal` followed by the coercion is `ENNReal.ofReal`.
  change _ = ENNReal.ofReal (1 + |a|) * K * ENNReal.ofReal (1 + |a|) * _
  ring

/-- A vertical translate of a separated set with `∑ |Im a| δ_a` Carleson has the same property. -/
theorem isCarleson_image_add_ofReal_mul_I {Λ : Set ℂ} (hsep : IsSeparatedFor dist Λ)
    (hC : IsCarleson (range ofReal)
      ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal |w.im|)) (a : ℝ) :
    IsCarleson (range ofReal) ((Measure.count.restrict ((fun w ↦ w + a * I) '' Λ)).withDensity
      fun w ↦ ENNReal.ofReal |w.im|) := by
  obtain ⟨K, hK⟩ := exists_isCarlesonWith_one_add_abs_im hsep hC
  obtain ⟨δ, hδ, hΛ⟩ := hsep
  rw [← exists_tsum_abs_im_le_iff_isCarleson]
  set e : ℂ → ℂ := fun w ↦ w + a * I with he
  have hΛe : ∀ u ∈ e '' Λ, ∀ v ∈ e '' Λ, u ≠ v → δ ≤ dist u v := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (by rw [h])
    simpa [he] using hΛ u hu v hv huv
  set C₁ : ℝ := (2 / δ + 1) ^ 2
  set C₂ : ℝ≥0 := (1 + |a|).toNNReal * K * (1 + |a|).toNNReal
  refine ⟨C₁.toNNReal + C₂, fun x r _ ↦ ?_⟩
  rcases le_total r 1 with hr1 | hr1
  · -- small radii: a bounded number of points, each of height `< r`
    refine (tsum_abs_im_le_of_le_one hδ hΛe x hr1).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.coe_add]
    exact le_self_add
  · -- large radii: pull back to `Λ`
    refine (tsum_abs_im_image_add_le hK a x hr1).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.coe_add]
    exact le_add_self

/-! ## Poisson integrals -/

/-- The function `x ↦ 1 / ((x - a)² + y²)`, `y ≠ 0`, is integrable on `ℝ`. -/
theorem integrable_inv_sub_sq_add_sq (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Integrable fun x : ℝ ↦ ((x - a) ^ 2 + y ^ 2)⁻¹ := by
  refine (((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy)).comp_sub_right a).const_mul
    (y ^ 2)⁻¹).congr (.of_forall fun x ↦ ?_)
  simp only
  rw [← mul_inv]
  congr 1
  field_simp
  ring

/-- `∫ dx / ((x - a)² + y²) = π / |y|`; for `y = 0` both sides are `0`, by convention. -/
theorem integral_univ_inv_sub_sq_add_sq (a y : ℝ) :
    ∫ x : ℝ, ((x - a) ^ 2 + y ^ 2)⁻¹ = π / |y| := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hn : ¬ Integrable fun x : ℝ ↦ ((x - a) ^ 2 + (0 : ℝ) ^ 2)⁻¹ := by
      intro h
      have h1 : Integrable fun x : ℝ ↦ (x ^ 2)⁻¹ := by
        simpa using h.comp_add_right a
      have h3 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo 0 1) :=
        h1.integrableOn.congr_fun (fun x hx ↦ by
          simp only
          rw [Real.rpow_neg hx.1.le]
          norm_num) measurableSet_Ioo
      have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -2) one_pos).1 h3
      norm_num at this
    rw [integral_undef hn]
    simp
  have h : ∀ x : ℝ, (x ^ 2 + y ^ 2)⁻¹ = (y ^ 2)⁻¹ * (1 + (y⁻¹ * x) ^ 2)⁻¹ := fun x ↦ by
    rw [← mul_inv]
    congr 1
    field_simp
    ring
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ (x ^ 2 + y ^ 2)⁻¹) a]
  simp_rw [h]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv, div_inv_eq_mul, ← sq_abs y]
  have := abs_ne_zero.2 hy
  field_simp

/-- `∫_0^{1/t} √(t/s) ds = 2`. -/
private theorem lintegral_sqrt_div_eq {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioo 0 (1 / t), ENNReal.ofReal (Real.sqrt (t / s)) = 2 := by
  have hcongr : EqOn (fun s ↦ ENNReal.ofReal (Real.sqrt (t / s)))
      (fun s ↦ ENNReal.ofReal (Real.sqrt t * s ^ (-(1 / 2 : ℝ)))) (Ioo 0 (1 / t)) := by
    intro s hs
    simp only
    rw [Real.sqrt_div ht.le, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hint : IntegrableOn (fun s : ℝ ↦ Real.sqrt t * s ^ (-(1 / 2 : ℝ))) (Ioo 0 (1 / t)) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / t)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1.mono_set Ioo_subset_Ioc_self).const_mul _
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hs.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have : Real.sqrt t * (((1 / t) ^ (-(1 / 2 : ℝ) + 1) - (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1)) /
      (-(1 / 2 : ℝ) + 1)) = 2 := by
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow, Real.sqrt_div' _ ht.le, Real.sqrt_one]
    field_simp
  rw [this, ENNReal.ofReal_ofNat]

/-- The one-dimensional integral of the layer-cake argument:
`∫_0^{1/t} (√(t/s) + 1) ds = 2 + 1/t ≤ 3` for `t ≥ 1`. -/
private theorem lintegral_sqrt_div_add_one_le {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ s in Ioo 0 (1 / t), ENNReal.ofReal (Real.sqrt (t / s) + 1) ≤ 3 := by
  have ht0 : 0 < t := by linarith
  have hsplit : ∀ s, ENNReal.ofReal (Real.sqrt (t / s) + 1)
      = ENNReal.ofReal (Real.sqrt (t / s)) + 1 :=
    fun s ↦ by rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) zero_le_one, ENNReal.ofReal_one]
  simp_rw [hsplit]
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, one_mul, Real.volume_Ioo,
    lintegral_sqrt_div_eq ht0]
  have h1 : ENNReal.ofReal (1 / t - 0) ≤ 1 := by
    rw [sub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one ht0).2 ht)
  calc (2 : ℝ≥0∞) + ENNReal.ofReal (1 / t - 0) ≤ 2 + 1 := add_le_add_right h1 _
    _ = 3 := by norm_num

/-- The super-level sets of the Poisson-type integrand are discs:
for `0 < λ`, `t/(|w - s|² + t²) > λ ↔ |w - s| < √(t/λ - t²)` (for `λ ≥ 1/t` both sides are
empty). -/
private theorem setOf_lt_poisson_eq_ball {t : ℝ} (ht : 0 < t) (s : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    {w : ℂ | lam < t / (‖w - s‖ ^ 2 + t ^ 2)} = ball (s : ℂ) (Real.sqrt (t / lam - t ^ 2)) := by
  ext w
  have hpos : 0 < ‖w - s‖ ^ 2 + t ^ 2 := by positivity
  simp only [mem_ofPred_eq, mem_ball, dist_eq_norm]
  rw [lt_div_iff₀ hpos, Real.lt_sqrt (norm_nonneg _), lt_sub_iff_add_lt, lt_div_iff₀ hlam]
  constructor <;> intro h <;> linarith

/-- **Layer-cake reduction for the Poisson integrand.**  If the super-level sets of
`w ↦ t/(|w - s|² + t²)` have `ν`-measure at most `g λ` for `λ ∈ (0, 1/t)`, then the Poisson
integral is at most `∫_0^{1/t} g`. -/
private theorem lintegral_poisson_le_of_measure_lt_le {ν : Measure ℂ} (s : ℝ) {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ≥0∞}
    (hg : ∀ lam ∈ Ioo 0 (1 / t), ν {w | lam < t / (‖w - s‖ ^ 2 + t ^ 2)} ≤ g lam) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ ∫⁻ lam in Ioo 0 (1 / t), g lam := by
  set f : ℂ → ℝ := fun w ↦ t / (‖w - s‖ ^ 2 + t ^ 2)
  have hf_nn : 0 ≤ᵐ[ν] f := ae_of_all _ fun w ↦ by positivity
  have hf_meas : AEMeasurable f ν := by
    have hden : Continuous fun w : ℂ ↦ ‖w - s‖ ^ 2 + t ^ 2 := by fun_prop
    exact (continuous_const.div hden fun w ↦ by positivity).aemeasurable
  have hf_le : ∀ w, f w ≤ 1 / t := by
    intro w
    calc f w ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith [norm_nonneg (w - s)])
      _ = 1 / t := by field_simp
  rw [lintegral_eq_lintegral_meas_lt ν hf_nn hf_meas,
    ← Ioo_union_Ici_eq_Ioi (one_div_pos.2 ht), lintegral_union measurableSet_Ici
      ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self)]
  have h2 : ∫⁻ lam in Ici (1 / t), ν {w | lam < f w} = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ ↦ 0), lintegral_zero]
    intro lam hlam
    have : {w | lam < f w} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hf_le w).trans hlam
    simp only [this, measure_empty]
  rw [h2, add_zero]
  exact setLIntegral_mono' measurableSet_Ioo hg

/-- **Poisson bound.**  `∫ t/(|w - s|² + t²) dν(w) ≤ 3K` for `s ∈ ℝ` and `t ≥ 1`. -/
theorem IsCarlesonWith.lintegral_poisson_le_three_mul {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonWith (range ofReal) 1 ν K) (s : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ 3 * K := by
  have ht0 : 0 < t := by linarith
  refine (lintegral_poisson_le_of_measure_lt_le s ht0
    (g := fun lam ↦ K * ENNReal.ofReal (Real.sqrt (t / lam) + 1)) fun lam hlam ↦ ?_).trans ?_
  · rw [setOf_lt_poisson_eq_ball ht0 s hlam.1]
    refine (h.measure_ball_le_max one_pos (mem_range_self s) _).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    refine max_le ?_ (by linarith [Real.sqrt_nonneg (t / lam)])
    have := Real.sqrt_le_sqrt (show t / lam - t ^ 2 ≤ t / lam by nlinarith)
    linarith
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, mul_comm]
    exact mul_le_mul_left (lintegral_sqrt_div_add_one_le ht) _

/-- **Poisson bound, full scale.**  If `ν(D(x, r)) ≤ K r` for every disc centred on `ℝ`, then
`∫ t/(|w − s|² + t²) dν(w) ≤ 2K` for `s ∈ ℝ`, `t > 0`. -/
theorem IsCarlesonWith.lintegral_poisson_le_two_mul {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonWith (range ofReal) 0 ν K) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ 2 * K := by
  refine (lintegral_poisson_le_of_measure_lt_le s ht
    (g := fun lam ↦ K * ENNReal.ofReal (Real.sqrt (t / lam))) fun lam hlam ↦ ?_).trans ?_
  · rw [setOf_lt_poisson_eq_ball ht s hlam.1]
    rcases le_or_gt (Real.sqrt (t / lam - t ^ 2)) 0 with hr | hr
    · rw [ball_eq_empty.2 hr, measure_empty]
      exact bot_le
    · refine (h _ (mem_range_self s) _ hr hr.le).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_sqrt_div_eq ht, mul_comm]

/-- **Tail bound.**  `∫_{|x - w| ≥ R} dν(w)/|x - w|² ≤ 6K/R` for `x ∈ ℝ` and `R ≥ 1`. -/
theorem IsCarlesonWith.setLIntegral_compl_ball_one_div_norm_sub_sq_le {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonWith (range ofReal) 1 ν K) (x : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ w in (ball (x : ℂ) R)ᶜ, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (6 / R) * K := by
  have hR0 : 0 < R := by linarith
  have hpt : ∀ w ∈ (ball (x : ℂ) R)ᶜ, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ≤
      ENNReal.ofReal (2 / R) * ENNReal.ofReal (R / (‖w - x‖ ^ 2 + R ^ 2)) := by
    intro w hw
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hw
    rw [← ENNReal.ofReal_mul (by positivity), norm_sub_rev]
    apply ENNReal.ofReal_le_ofReal
    have hd : 0 < ‖w - x‖ := hR0.trans_le hw
    have : 2 / R * (R / (‖w - x‖ ^ 2 + R ^ 2)) = 2 / (‖w - x‖ ^ 2 + R ^ 2) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∫⁻ w in (ball (x : ℂ) R)ᶜ, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν
      ≤ ∫⁻ w in (ball (x : ℂ) R)ᶜ,
          ENNReal.ofReal (2 / R) * ENNReal.ofReal (R / (‖w - x‖ ^ 2 + R ^ 2)) ∂ν :=
        setLIntegral_mono' measurableSet_ball.compl hpt
    _ = ENNReal.ofReal (2 / R) *
          ∫⁻ w in (ball (x : ℂ) R)ᶜ, ENNReal.ofReal (R / (‖w - x‖ ^ 2 + R ^ 2)) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 / R) * ∫⁻ w, ENNReal.ofReal (R / (‖w - x‖ ^ 2 + R ^ 2)) ∂ν :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ ENNReal.ofReal (2 / R) * (3 * K) := mul_le_mul_right
        (h.lintegral_poisson_le_three_mul x hR) _
    _ = ENNReal.ofReal (6 / R) * K := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

/-- **Vertical tail.** `∫_{|Im w| ≥ A} dν(w)/|x - w|² ≤ 6K/A` for `x ∈ ℝ`, `A ≥ 1`. -/
theorem IsCarlesonWith.setLIntegral_le_abs_im_one_div_norm_sub_sq_le {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonWith (range ofReal) 1 ν K) (x : ℝ) {A : ℝ} (hA : 1 ≤ A) :
    ∫⁻ w in {w : ℂ | A ≤ |w.im|}, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (6 / A) * K := by
  have hsub : {w : ℂ | A ≤ |w.im|} ⊆ (ball (x : ℂ) A)ᶜ := by
    intro w hw
    rw [mem_ofPred_eq] at hw
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm]
    calc A ≤ |w.im| := hw
      _ = |(w - x).im| := by simp
      _ ≤ ‖w - x‖ := Complex.abs_im_le_norm _
  exact (lintegral_mono_set hsub).trans (h.setLIntegral_compl_ball_one_div_norm_sub_sq_le x hA)

end AnalysisToolkit
