/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Isoperimetry.SphereRiesz.Defs
import AnalysisToolkit.Isoperimetry.SphereRiesz.Lipschitz

/-!
# Riesz's rearrangement inequality on the sphere

## Main results

* `lintegral_mul_mul_le_of_isSymmRearrangement`: for `d ≥ 1`, `f`, `g` measurable with values in
  `ℝ≥0∞` and `φ` not increasing on `[0, ∞)`, the integral of `f(x) g(y) φ(|x - y|)` over
  `𝕊^d × 𝕊^d` does not decrease under symmetric decreasing rearrangement
  (`IsSymmRearrangement`, in `AnalysisToolkit.Isoperimetry.SphereRiesz.Defs`).

The case of Lipschitz functions is in `SphereRiesz.Lipschitz`; here indicators are approximated by
Lipschitz functions, and the general case follows by the layer cake formula.

**Provenance.** `ConcStab/Riesz/Main.lean` of MR4895872 (same author, Apache-2.0); the lemma
`lintegral_Ioi_indicator_lt` comes from `PeriodicRiesz/Rearrangement/Riesz.lean` of MR3742810.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace AnalysisToolkit

open SphereRiesz

variable {d : ℕ}

/-- Indicators of measurable sets are approximated in `L¹` by Lipschitz functions with values in
`[0, 1]`. -/
private theorem exists_lipschitz_approx {A : Set (Sph d)} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) : ∃ (h : Sph d → ℝ) (K : ℝ≥0), LipschitzWith K h ∧ (∀ x, h x ∈ Icc (0 : ℝ) 1) ∧
      ∫ x, |h x - A.indicator 1 x| ∂normSphereMeasure d ≤ ε := by
  set μ := normSphereMeasure d
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using half_pos hε
  obtain ⟨F, hFA, hF, hAF⟩ := hA.exists_isClosed_lt_add (measure_ne_top μ A) hε2
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
  have hlim := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF hδ
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const
    (ENNReal.lt_add_right (measure_ne_top μ F) hε2)).exists
  set h : Sph d → ℝ := fun x ↦ (thickenedIndicator (hδ k) F x : ℝ) with hh
  have h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.2 (thickenedIndicator_le_one (hδ k) F x)⟩
  have hL : LipschitzWith (1 / ((k : ℝ) + 1)).toNNReal⁻¹ h := .of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.dist_eq, Real.dist_eq, hh] using
      (lipschitzWith_thickenedIndicator (hδ k) F).dist_le_mul x y
  refine ⟨h, _, hL, h1, ?_⟩
  have hint : Integrable h μ := .of_bound hL.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h1 x).1]; exact (h1 x).2)
  have hi : ∀ S : Set (Sph d), MeasurableSet S → Integrable (S.indicator (1 : Sph d → ℝ)) μ :=
    fun S hS ↦ (integrable_const (1 : ℝ)).indicator hS
  have hpt : ∀ x, |h x - A.indicator 1 x| ≤
      h x - F.indicator 1 x + (A.indicator 1 x - F.indicator 1 x) := by
    intro x
    have hFh : F.indicator (1 : Sph d → ℝ) x ≤ h x := by
      refine indicator_le' (fun y hy ↦ ?_) (fun y _ ↦ (h1 y).1) x
      change 1 ≤ ((thickenedIndicator (hδ k) F y : ℝ≥0) : ℝ)
      rw [thickenedIndicator_one (hδ k) F hy, NNReal.coe_one]
    have hFA' : F.indicator (1 : Sph d → ℝ) x ≤ A.indicator 1 x :=
      indicator_le_indicator_of_subset hFA (fun _ ↦ zero_le_one) x
    rw [abs_le]
    constructor <;> linarith
  have hb : ∫ x, h x ∂μ ≤ μ.real F + ε / 2 := by
    have e : ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ∫⁻ x, (thickenedIndicator (hδ k) F x : ℝ≥0∞) ∂μ :=
      lintegral_congr fun x ↦ ENNReal.ofReal_coe_nnreal
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (h1 x).1)
      hint.aestronglyMeasurable, e]
    refine (ENNReal.toReal_mono (by finiteness) hk.le).trans_eq ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le, measureReal_def]
  have hAF' : μ.real A ≤ μ.real F + ε / 2 := by
    refine (ENNReal.toReal_mono (by finiteness) hAF.le).trans_eq ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le, measureReal_def]
  have i1 : Integrable (fun x ↦ h x - F.indicator 1 x) μ := hint.sub (hi F hF.measurableSet)
  have i2 : Integrable (fun x ↦ A.indicator (1 : Sph d → ℝ) x - F.indicator 1 x) μ :=
    (hi A hA).sub (hi F hF.measurableSet)
  refine (integral_mono (hint.sub (hi A hA)).abs (i1.add i2) hpt).trans ?_
  rw [integral_add' i1 i2, integral_sub hint (hi F hF.measurableSet),
    integral_sub (hi A hA) (hi F hF.measurableSet), integral_indicator_one hA,
    integral_indicator_one hF.measurableSet]
  linarith

/-- A function with values in `[0, 1]` has a rearrangement with values in `[0, 1]`. -/
private theorem exists_rearrangement_Icc (hd : 1 ≤ d) (e : Sph d) {h : Sph d → ℝ}
    (h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ∃ hs : Sph d → ℝ, (∀ x, hs x ∈ Icc (0 : ℝ) 1) ∧
      IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (h x)) fun x ↦ ENNReal.ofReal (hs x) := by
  obtain ⟨H, hH⟩ := exists_isSymmRearrangement hd e fun x ↦ ENNReal.ofReal (h x)
  have htop : ∀ x, min (H x) 1 ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨fun x ↦ (min (H x) 1).toReal, fun x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (H x) 1)
  simp only [ENNReal.ofReal_toReal (htop _)]
  refine ⟨hH.measurable.min measurable_const, fun x y hxy ↦ min_le_min_right _ (hH.anti x y hxy),
    fun t ↦ ?_⟩
  rcases lt_or_ge t 1 with ht | ht
  · simp only [lt_min_iff, ht, and_true]
    exact hH.measure_eq t
  · have h2 : ∀ x, ¬ t < ENNReal.ofReal (h x) := fun x ↦
      not_lt.2 ((ENNReal.ofReal_le_one.2 (h1 x).2).trans ht)
    simp [lt_min_iff, not_lt.2 ht, h2]

/-- The `L¹` distance from a function with values in `[0, 1]` to an indicator. -/
private theorem integral_abs_sub_indicator {A : Set (Sph d)} (hA : MeasurableSet A)
    {h : Sph d → ℝ} (hm : Measurable h) (h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    Integrable h (normSphereMeasure d) ∧
      ∫ x, |h x - A.indicator 1 x| ∂normSphereMeasure d = (normSphereMeasure d).real A +
        (∫ x, h x ∂normSphereMeasure d) - 2 * ∫ x in A, h x ∂normSphereMeasure d := by
  have hint : Integrable h (normSphereMeasure d) := .of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h1 x).1]; exact (h1 x).2)
  have hi : Integrable (A.indicator (1 : Sph d → ℝ)) (normSphereMeasure d) :=
    (integrable_const (1 : ℝ)).indicator hA
  have hpt : ∀ x, |h x - A.indicator 1 x| = A.indicator 1 x + h x - 2 * A.indicator h x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply]
      rw [abs_of_nonpos (by linarith [(h1 x).2])]
      ring
    · simp only [indicator_of_notMem hx, sub_zero, mul_zero, zero_add]
      exact abs_of_nonneg (h1 x).1
  have i1 : Integrable (fun x ↦ A.indicator (1 : Sph d → ℝ) x + h x) (normSphereMeasure d) :=
    hi.add hint
  refine ⟨hint, ?_⟩
  simp only [hpt]
  rw [integral_sub i1 ((hint.indicator hA).const_mul 2), integral_add hi hint,
    integral_const_mul, integral_indicator_one hA, integral_indicator hA]

/-- The Hardy-Littlewood inequality for a function and a set. -/
private theorem setIntegral_le_rearrangement {e : Sph d} {A A' : Set (Sph d)}
    (hA : IsSymmRearrangement e (A.indicator 1) (A'.indicator 1)) {h hs : Sph d → ℝ}
    (hhs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (h x)) fun x ↦ ENNReal.ofReal (hs x))
    (hAm : MeasurableSet A) (h0 : ∀ x, 0 ≤ h x) (hs0 : ∀ x, 0 ≤ hs x)
    (hint : Integrable h (normSphereMeasure d))
    (hsint : Integrable hs (normSphereMeasure d)) :
    ∫ x in A, h x ∂normSphereMeasure d ≤ ∫ x in A', hs x ∂normSphereMeasure d := by
  obtain ⟨hAs, hμ, hdown⟩ := hA.of_indicator
  set μ := normSphereMeasure d
  have hcake : ∀ (S : Set (Sph d)) (a : Sph d → ℝ), (∀ x, 0 ≤ a x) → Integrable a μ →
      ENNReal.ofReal (∫ x in S, a x ∂μ) = ∫⁻ t in Ioi (0 : ℝ), μ.restrict S {x | t < a x} := by
    intro S a ha hai
    rw [ofReal_integral_eq_lintegral_ofReal hai.restrict (ae_of_all _ ha)]
    exact lintegral_eq_lintegral_meas_lt _ (ae_of_all _ ha) hai.aemeasurable.restrict
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ hs0 x), hcake A h h0 hint,
    hcake A' hs hs0 hsint]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have heq := superlevel_of_ofReal hs0 h0 hhs.measure_eq t
  have hanti := anti_of_isSymmRearrangement hhs hs0
  rw [Measure.restrict_apply' hAm, Measure.restrict_apply' hAs]
  -- the two sets on the right are nested
  by_cases hsub : {x | t < hs x} ⊆ A'
  · rw [inter_eq_self_of_subset_left hsub, heq]
    exact measure_mono inter_subset_left
  obtain ⟨x, hx : t < hs x, hxA⟩ := not_subset.1 hsub
  have hsub' : A' ⊆ {x | t < hs x} := fun y hy ↦ by
    have hyx : dist y e ≤ dist x e := le_of_not_ge fun h ↦ hxA (hdown x y h hy)
    exact hx.trans_le (hanti y x hyx)
  rw [inter_eq_self_of_subset_right hsub', hμ]
  exact measure_mono inter_subset_right

/-- Rearrangement does not increase the `L¹` distance to an indicator. -/
private theorem integral_abs_sub_rearrangement_le {e : Sph d} {A A' : Set (Sph d)}
    (hAm : MeasurableSet A) (hA : IsSymmRearrangement e (A.indicator 1) (A'.indicator 1))
    {h hs : Sph d → ℝ} (hm : Measurable h) (hsm : Measurable hs)
    (h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) (hs1 : ∀ x, hs x ∈ Icc (0 : ℝ) 1)
    (hhs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (h x)) fun x ↦ ENNReal.ofReal (hs x)) :
    ∫ x, |hs x - A'.indicator 1 x| ∂normSphereMeasure d ≤
      ∫ x, |h x - A.indicator 1 x| ∂normSphereMeasure d := by
  obtain ⟨hAs, hμ, -⟩ := hA.of_indicator
  obtain ⟨hint, e1⟩ := integral_abs_sub_indicator hAm hm h1
  obtain ⟨hsint, e2⟩ := integral_abs_sub_indicator hAs hsm hs1
  have hsup := superlevel_of_ofReal (fun x ↦ (hs1 x).1) (fun x ↦ (h1 x).1) hhs.measure_eq
  have hmap := (map_eq_iff_superlevel hsm hm).2 hsup
  have hI : ∫ x, hs x ∂normSphereMeasure d = ∫ x, h x ∂normSphereMeasure d := by
    have a := integral_map (μ := normSphereMeasure d) (f := id) hsm.aemeasurable
      aestronglyMeasurable_id
    have b := integral_map (μ := normSphereMeasure d) (f := id) hm.aemeasurable
      aestronglyMeasurable_id
    rw [hmap, b] at a
    exact a.symm
  have hHL := setIntegral_le_rearrangement hA hhs hAm (fun x ↦ (h1 x).1) (fun x ↦ (hs1 x).1)
    hint hsint
  have hμr : (normSphereMeasure d).real A' = (normSphereMeasure d).real A := by
    rw [measureReal_def, hμ, measureReal_def]
  rw [e1, e2, hI, hμr]
  linarith

/-- The bilinear form is Lipschitz in `L¹` for functions with values in `[0, 1]`. -/
private theorem pairing_sub_le {W : Sph d × Sph d → ℝ} {C : ℝ} (hW : Measurable W)
    (hC : ∀ z, ‖W z‖ ≤ C) {a b a' b' : Sph d → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha' : Measurable a') (hb' : Measurable b') (h1 : ∀ x, a x ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ x, b x ∈ Icc (0 : ℝ) 1) (h3 : ∀ x, a' x ∈ Icc (0 : ℝ) 1)
    (h4 : ∀ x, b' x ∈ Icc (0 : ℝ) 1) :
    pairing W a b - pairing W a' b' ≤ C * ((∫ x, |a x - a' x| ∂normSphereMeasure d) +
      ∫ x, |b x - b' x| ∂normSphereMeasure d) := by
  have hn1 : ∀ c : Sph d → ℝ, (∀ x, c x ∈ Icc (0 : ℝ) 1) → ∀ x, ‖c x‖ ≤ 1 := fun c hc x ↦ by
    rw [Real.norm_of_nonneg (hc x).1]
    exact (hc x).2
  have hd : ∀ c c' : Sph d → ℝ, Measurable c → Measurable c' → (∀ x, c x ∈ Icc (0 : ℝ) 1) →
      (∀ x, c' x ∈ Icc (0 : ℝ) 1) → Integrable (fun x ↦ |c x - c' x|) (normSphereMeasure d) := by
    intro c c' hc hc' k k'
    refine (Integrable.of_bound (hc.sub hc').aestronglyMeasurable (1 + 1) (ae_of_all _ fun x ↦ ?_)
      ).abs
    exact (norm_sub_le _ _).trans (add_le_add (hn1 c k x) (hn1 c' k' x))
  have i1 := integrable_pairing hW ha hb hC (hn1 a h1) (hn1 b h2)
  have i2 := integrable_pairing hW ha' hb' hC (hn1 a' h3) (hn1 b' h4)
  have j1 : Integrable (fun z : Sph d × Sph d ↦ |a z.1 - a' z.1|)
      ((normSphereMeasure d).prod (normSphereMeasure d)) := (hd a a' ha ha' h1 h3).comp_fst _
  have j2 : Integrable (fun z : Sph d × Sph d ↦ |b z.2 - b' z.2|)
      ((normSphereMeasure d).prod (normSphereMeasure d)) := (hd b b' hb hb' h2 h4).comp_snd _
  have hsum := (integral_add j1 j2).trans (congrArg₂ (· + ·)
    (integral_fun_fst (μ := normSphereMeasure d) (ν := normSphereMeasure d)
      fun x ↦ |a x - a' x|)
    (integral_fun_snd (μ := normSphereMeasure d) (ν := normSphereMeasure d)
      fun x ↦ |b x - b' x|))
  simp only [probReal_univ, one_smul] at hsum
  rw [pairing, pairing, ← integral_sub i1 i2, ← hsum, ← integral_const_mul]
  refine integral_mono (i1.sub i2) ((j1.add j2).const_mul C) fun z ↦ ?_
  have : 0 ≤ C := (norm_nonneg _).trans (hC z)
  have key : |a z.1 * b z.2 - a' z.1 * b' z.2| ≤ |a z.1 - a' z.1| + |b z.2 - b' z.2| := by
    have e : a z.1 * b z.2 - a' z.1 * b' z.2 =
        (a z.1 - a' z.1) * b z.2 + a' z.1 * (b z.2 - b' z.2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (hn1 b h2 z.2)
    · exact mul_le_of_le_one_left (abs_nonneg _) (hn1 a' h3 z.1)
  calc a z.1 * b z.2 * W z - a' z.1 * b' z.2 * W z
      = (a z.1 * b z.2 - a' z.1 * b' z.2) * W z := by ring
    _ ≤ |a z.1 * b z.2 - a' z.1 * b' z.2| * ‖W z‖ := by
        rw [Real.norm_eq_abs, ← abs_mul]
        exact le_abs_self _
    _ ≤ (|a z.1 - a' z.1| + |b z.2 - b' z.2|) * C := by
        gcongr
        exact hC z
    _ = C * (|a z.1 - a' z.1| + |b z.2 - b' z.2|) := mul_comm _ _

/-- The Riesz inequality for indicators and a bounded kernel. -/
private theorem integral_indicator_le (hd : 1 ≤ d) {e : Sph d} {A B A' B' : Set (Sph d)}
    (hA : IsSymmRearrangement e (A.indicator 1) (A'.indicator 1))
    (hB : IsSymmRearrangement e (B.indicator 1) (B'.indicator 1)) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∫ x, ∫ y, A.indicator 1 x * B.indicator 1 y * φ (dist x y)
        ∂normSphereMeasure d ∂normSphereMeasure d ≤
      ∫ x, ∫ y, A'.indicator 1 x * B'.indicator 1 y * φ (dist x y)
        ∂normSphereMeasure d ∂normSphereMeasure d := by
  obtain ⟨W, C, hWm, hWb, hW⟩ := exists_kernel (d := d) hφ
  have hAs := hA.of_indicator.1
  have hBs := hB.of_indicator.1
  have hi : ∀ S : Set (Sph d), ∀ x, S.indicator (1 : Sph d → ℝ) x ∈ Icc (0 : ℝ) 1 := fun S x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  have him : ∀ S : Set (Sph d), MeasurableSet S → Measurable (S.indicator (1 : Sph d → ℝ)) :=
    fun S hS ↦ measurable_one.indicator hS
  have hbd : ∀ c : Sph d → ℝ, (∀ x, c x ∈ Icc (0 : ℝ) 1) → ∃ D, ∀ x, ‖c x‖ ≤ D :=
    fun c hc ↦ ⟨1, fun x ↦ by rw [Real.norm_of_nonneg (hc x).1]; exact (hc x).2⟩
  rw [hW _ _ (him A hAm) (him B hBm) (hbd _ (hi A)) (hbd _ (hi B)),
    hW _ _ (him A' hAs) (him B' hBs) (hbd _ (hi A')) (hbd _ (hi B'))]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hWb (e, e))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (4 * C + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨h, K, hL, h1, ha⟩ := exists_lipschitz_approx hAm hδ0
  obtain ⟨k, K', hL', k1, hb⟩ := exists_lipschitz_approx hBm hδ0
  have hm := hL.continuous.measurable
  have km := hL'.continuous.measurable
  obtain ⟨hs, s1, hhs⟩ := exists_rearrangement_Icc hd e h1
  obtain ⟨ks, t1, hks⟩ := exists_rearrangement_Icc hd e k1
  have hsm := measurable_of_ofReal hhs.measurable fun x ↦ (s1 x).1
  have ksm := measurable_of_ofReal hks.measurable fun x ↦ (t1 x).1
  have hR := integral_mul_mul_le_of_lipschitzWith hd (hL.weaken (le_max_left K K')) (hL'.weaken
      (le_max_right K K'))
    (fun x ↦ (h1 x).1) (fun x ↦ (k1 x).1) hhs hks (fun x ↦ (s1 x).1) (fun x ↦ (t1 x).1) hφ
  rw [hW _ _ hm km (hbd _ h1) (hbd _ k1), hW _ _ hsm ksm (hbd _ s1) (hbd _ t1)] at hR
  have p1 := pairing_sub_le hWm hWb (him A hAm) (him B hBm) hm km (hi A) (hi B) h1 k1
  have p2 := pairing_sub_le hWm hWb hsm ksm (him A' hAs) (him B' hBs) s1 t1 (hi A') (hi B')
  have q1 := (integral_abs_sub_rearrangement_le hAm hA hm hsm h1 s1 hhs).trans ha
  have q2 := (integral_abs_sub_rearrangement_le hBm hB km ksm k1 t1 hks).trans hb
  simp only [abs_sub_comm (A.indicator 1 _), abs_sub_comm (B.indicator 1 _)] at p1
  have r1 := p1.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) hC0)
  have r2 := p2.trans (mul_le_mul_of_nonneg_left (add_le_add q1 q2) hC0)
  have hδε : (4 * C + 1) * δ = ε := by
    rw [hδ]
    field_simp
  nlinarith

/-- The inequality for indicators, with values in `ℝ≥0∞` and a bounded kernel. -/
private theorem lintegral_sets_le_of_bounded (hd : 1 ≤ d) {e : Sph d} {A B A' B' : Set (Sph d)}
    (hA : IsSymmRearrangement e (A.indicator 1) (A'.indicator 1))
    (hB : IsSymmRearrangement e (B.indicator 1) (B'.indicator 1)) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) {ψ : ℝ → ℝ≥0∞} (hψ : Antitone ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hψc : ∀ t, ψ t ≤ c) :
    ∫⁻ z, A.indicator 1 z.1 * B.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) ≤
      ∫⁻ z, A'.indicator 1 z.1 * B'.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  set φ : ℝ → ℝ := fun t ↦ (ψ t).toReal with hφ
  have hfin : ∀ t, ψ t ≠ ⊤ := fun t ↦ ne_top_of_le_ne_top hc (hψc t)
  have hφa : Antitone φ := fun a b hab ↦ ENNReal.toReal_mono (hfin a) (hψ hab)
  have hWm : Measurable fun z : Sph d × Sph d ↦ φ (dist z.1 z.2) :=
    hφa.measurable.comp measurable_dist
  have hWb : ∀ z : Sph d × Sph d, ‖φ (dist z.1 z.2)‖ ≤ c.toReal := fun z ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hc (hψc _)
  have key : ∀ S T : Set (Sph d), MeasurableSet S → MeasurableSet T →
      ∫⁻ z, S.indicator 1 z.1 * T.indicator 1 z.2 * ψ (dist z.1 z.2)
          ∂(normSphereMeasure d).prod (normSphereMeasure d) =
        ENNReal.ofReal (∫ x, ∫ y, S.indicator 1 x * T.indicator 1 y * φ (dist x y)
          ∂normSphereMeasure d ∂normSphereMeasure d) := by
    intro S T hS hT
    have h1 : ∀ U : Set (Sph d), ∀ x, ‖U.indicator (1 : Sph d → ℝ) x‖ ≤ 1 := fun U x ↦ by
      by_cases hx : x ∈ U <;> simp [hx]
    have hi := integrable_pairing hWm (measurable_one.indicator hS) (measurable_one.indicator hT)
      hWb (h1 S) (h1 T)
    have h0 : ∀ U : Set (Sph d), ∀ x, 0 ≤ U.indicator (1 : Sph d → ℝ) x := fun U x ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [integral_integral hi, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z ↦
      mul_nonneg (mul_nonneg (h0 S _) (h0 T _)) ENNReal.toReal_nonneg)]
    refine lintegral_congr fun z ↦ ?_
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ T <;>
      simp [h₁, h₂, hφ, ENNReal.ofReal_toReal (hfin _)]
  rw [key A B hAm hBm, key A' B' hA.of_indicator.1
    hB.of_indicator.1]
  exact ENNReal.ofReal_le_ofReal (integral_indicator_le hd hA hB hAm hBm (hφa.antitoneOn _))

/-- The inequality for indicators and every kernel, by monotone convergence. -/
private theorem lintegral_sets_le (hd : 1 ≤ d) {e : Sph d} {A B A' B' : Set (Sph d)}
    (hA : IsSymmRearrangement e (A.indicator 1) (A'.indicator 1))
    (hB : IsSymmRearrangement e (B.indicator 1) (B'.indicator 1)) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) {ψ : ℝ → ℝ≥0∞} (hψ : Antitone ψ) :
    ∫⁻ z, A.indicator 1 z.1 * B.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) ≤
      ∫⁻ z, A'.indicator 1 z.1 * B'.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  set ψj : ℕ → ℝ → ℝ≥0∞ := fun j t ↦ min (ψ t) j
  have hmono : ∀ j, Antitone (ψj j) := fun j a b hab ↦ min_le_min_right _ (hψ hab)
  have hsup : ∀ t, ψ t = ⨆ j, ψj j t := fun t ↦ by
    change ψ t = ⨆ j : ℕ, ψ t ⊓ (j : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have key : ∀ S T : Set (Sph d), MeasurableSet S → MeasurableSet T →
      ∫⁻ z, S.indicator 1 z.1 * T.indicator 1 z.2 * ψ (dist z.1 z.2)
          ∂(normSphereMeasure d).prod (normSphereMeasure d) =
        ⨆ j, ∫⁻ z, S.indicator 1 z.1 * T.indicator 1 z.2 * ψj j (dist z.1 z.2)
          ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
    intro S T hS hT
    rw [← lintegral_iSup]
    · refine lintegral_congr fun z ↦ ?_
      rw [hsup, ENNReal.mul_iSup]
    · exact fun j ↦ (((measurable_one.indicator hS).comp measurable_fst).mul
        ((measurable_one.indicator hT).comp measurable_snd)).mul
          ((hmono j).measurable.comp measurable_dist)
    · exact fun i j hij z ↦ mul_le_mul_right (min_le_min_left _ (Nat.cast_le.2 hij)) _
  rw [key A B hAm hBm, key A' B' hA.of_indicator.1
    hB.of_indicator.1]
  exact iSup_mono fun j ↦ lintegral_sets_le_of_bounded hd hA hB hAm hBm (hmono j)
    (ENNReal.natCast_ne_top j) fun t ↦ min_le_right _ _

/-! ### Layer cake -/

-- Copied from `MR3742810`, `PeriodicRiesz/Rearrangement/Riesz.lean`.
/-- The layer cake formula for a value in `ℝ≥0∞`. -/
private theorem lintegral_Ioi_indicator_lt (a : ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < a}.indicator 1 s = a := by
  have hm : MeasurableSet {s : ℝ | ENNReal.ofReal s < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [ENNReal.ofReal_lt_top]
  have h : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs.le ha
  rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

/-- The functional is an integral, over two levels, of the functionals of the superlevel sets. -/
private theorem lintegral_layerCake {f g : Sph d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {Ψ : Sph d × Sph d → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, f z.1 * g z.2 * Ψ z ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z,
        {x | ENNReal.ofReal s < f x}.indicator 1 z.1 *
          {x | ENNReal.ofReal t < g x}.indicator 1 z.2 * Ψ z
          ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  set F : (Sph d × Sph d) × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    {x | ENNReal.ofReal p.2.1 < f x}.indicator (1 : Sph d → ℝ≥0∞) p.1.1 *
      {x | ENNReal.ofReal p.2.2 < g x}.indicator (1 : Sph d → ℝ≥0∞) p.1.2 * Ψ p.1 with hF
  have hind : ∀ (a : Sph d → ℝ≥0∞), Measurable a →
      Measurable fun q : Sph d × ℝ ↦
        {x | ENNReal.ofReal q.2 < a x}.indicator (1 : Sph d → ℝ≥0∞) q.1 := by
    intro a ha
    have : MeasurableSet {q : Sph d × ℝ | ENNReal.ofReal q.2 < a q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (ha.comp measurable_fst)
    exact measurable_one.indicator this
  have hFm : Measurable F :=
    (((hind f hf).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul
      ((hind g hg).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))).mul (hΨ.comp measurable_fst)
  have hcake : ∀ (a : Sph d → ℝ≥0∞) (x : Sph d),
      a x = ∫⁻ s in Ioi (0 : ℝ),
        {y | ENNReal.ofReal s < a y}.indicator (1 : Sph d → ℝ≥0∞) x := by
    intro a x
    conv_lhs => rw [← lintegral_Ioi_indicator_lt (a x)]
    rfl
  have hpt : ∀ z, f z.1 * g z.2 * Ψ z =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (z, s, t) := by
    intro z
    have h2 : Measurable fun t : ℝ ↦
        {x | ENNReal.ofReal t < g x}.indicator (1 : Sph d → ℝ≥0∞) z.2 :=
      (hind g hg).comp (measurable_const.prodMk measurable_id)
    have h1 : Measurable fun s : ℝ ↦
        {x | ENNReal.ofReal s < f x}.indicator (1 : Sph d → ℝ≥0∞) z.1 :=
      (hind f hf).comp (measurable_const.prodMk measurable_id)
    conv_lhs => rw [hcake f z.1, hcake g z.2]
    rw [← lintegral_mul_const _ h1, ← lintegral_mul_const _ (h1.mul_const _)]
    refine lintegral_congr fun s ↦ ?_
    simp only [hF]
    rw [lintegral_mul_const _ (h2.const_mul _), lintegral_const_mul _ h2]
  have hin : Measurable fun q : (Sph d × Sph d) × ℝ ↦ ∫⁻ t in Ioi (0 : ℝ), F (q.1, q.2, t) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun p : ((Sph d × Sph d) × ℝ) × ℝ ↦ F (p.1.1, p.1.2, p.2))
      (hFm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  simp only [hpt]
  rw [lintegral_lintegral_swap (by exact hin.aemeasurable)]
  refine lintegral_congr fun s ↦ ?_
  refine lintegral_lintegral_swap (by exact (hFm.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable)

/-- **Riesz's rearrangement inequality** on the sphere `𝕊^d`, `d ≥ 1`: the functional
`∫∫ f(x) g(y) φ(|x - y|)`, with `φ` not increasing, does not decrease if `f` and `g` are replaced
by their symmetric decreasing rearrangements with the same pole. -/
theorem lintegral_mul_mul_le_of_isSymmRearrangement (hd : 1 ≤ d) {e : Sph d} {f g f' g' : Sph d →
    ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hf' : IsSymmRearrangement e f f') (hg' : IsSymmRearrangement e g g')
    {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ici 0)) :
    ∫⁻ x, ∫⁻ y, f x * g y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d ≤
      ∫⁻ x, ∫⁻ y, f' x * g' y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d := by
  set ψ : ℝ → ℝ≥0∞ := fun t ↦ φ (max t 0) with hψ
  have hψa : Antitone ψ := fun a b hab ↦
    hφ (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have h : ∀ x y : Sph d, φ (dist x y) = ψ (dist x y) := fun x y ↦ by
    simp only [hψ, max_eq_left dist_nonneg]
  have hΨ : Measurable fun z : Sph d × Sph d ↦ ψ (dist z.1 z.2) :=
    hψa.measurable.comp measurable_dist
  have hprod : ∀ a b : Sph d → ℝ≥0∞, Measurable a → Measurable b →
      ∫⁻ x, ∫⁻ y, a x * b y * ψ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d =
        ∫⁻ z, a z.1 * b z.2 * ψ (dist z.1 z.2)
          ∂(normSphereMeasure d).prod (normSphereMeasure d) := fun a b ha hb ↦
    (lintegral_prod _ (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
      hΨ).aemeasurable).symm
  simp only [h]
  rw [hprod f g hf hg, hprod f' g' hf'.measurable hg'.measurable,
    lintegral_layerCake hf hg hΨ, lintegral_layerCake hf'.measurable hg'.measurable hΨ]
  exact lintegral_mono fun s ↦ lintegral_mono fun t ↦
    lintegral_sets_le hd (hf'.superlevel_indicator _) (hg'.superlevel_indicator _)
      (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg) hψa

end AnalysisToolkit
