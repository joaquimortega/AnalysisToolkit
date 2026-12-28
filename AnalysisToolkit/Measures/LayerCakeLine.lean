/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The layer-cake formula for real functions of either sign

Mathlib's layer-cake formula (`MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul`) is for
nonnegative functions and integrates the levels from `0`. Here the function `u` is real and the
levels are integrated from `-∞`.

## Main results

* `AnalysisToolkit.sigmaFinite_of_measure_superlevel_lt_top`: a measure for which all the
  superlevel sets of one function are finite is σ-finite.
* `AnalysisToolkit.lintegral_setLIntegral_Iic_eq`:
  `∫ (∫_{(-∞, u x]} k dν) dm x = ∫ k t · m {t ≤ u} dν t`.
* `AnalysisToolkit.setLIntegral_Iic_ofReal_of_hasDerivAt`: if `K' = k ≥ 0` and `K → 0` at `-∞`,
  then `∫_{(-∞, y]} k = K y`.
* `AnalysisToolkit.lintegral_ofReal_comp_eq_of_hasDerivAt`: for such `K`,
  `∫ K (u x) dm x = ∫ k t · m {t ≤ u} dt`.

**Provenance.** MR4929479, `Monotonicity/Crossing.lean` (same author, Apache-2.0). The first lemma
is stated for functions with values in a preorder, the second for any measure on the space
and any s-finite measure on `ℝ`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u : X → ℝ}

/-- A measure for which all the superlevel sets of one function are finite is σ-finite. The
function need not be measurable. -/
theorem sigmaFinite_of_measure_superlevel_lt_top {β : Type*} [Preorder β]
    [IsCodirectedOrder β] [(atBot : Filter β).IsCountablyGenerated] {u : X → β}
    (h : ∀ t, m {x | t ≤ u x} < ⊤) : SigmaFinite m := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty m]
    infer_instance
  have : Nonempty β := ⟨u x₀⟩
  obtain ⟨t, ht⟩ := exists_seq_tendsto (atBot : Filter β)
  refine Measure.sigmaFinite_of_countable (S := range fun n ↦ {x | t n ≤ u x})
    (countable_range _) (forall_mem_range.2 fun n ↦ h _) ?_
  refine sUnion_eq_univ_iff.2 fun x ↦ ?_
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_le_atBot (u x))).exists
  exact ⟨_, mem_range_self n, hn⟩

/-- The layer-cake formula from `-∞` for an s-finite measure `m`. -/
private theorem lintegral_setLIntegral_Iic_eq_of_sFinite [SFinite m] {ν : Measure ℝ} [SFinite ν]
    (hu : AEMeasurable u m) {k : ℝ → ℝ≥0∞} (hk : AEMeasurable k ν) :
    ∫⁻ x, (∫⁻ t in Iic (u x), k t ∂ν) ∂m = ∫⁻ t, k t * m {x | t ≤ u x} ∂ν := by
  obtain ⟨v, hv, huv⟩ := hu
  obtain ⟨j, hj, hkj⟩ := hk
  have hS : MeasurableSet {p : X × ℝ | p.2 ≤ v p.1} :=
    measurableSet_le measurable_snd (hv.comp measurable_fst)
  have hf : Measurable fun p : X × ℝ ↦ {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) p :=
    (hj.comp measurable_snd).indicator hS
  have h1 : ∫⁻ x, (∫⁻ t in Iic (u x), k t ∂ν) ∂m = ∫⁻ x, (∫⁻ t in Iic (v x), j t ∂ν) ∂m := by
    refine lintegral_congr_ae (huv.mono fun x hx ↦ ?_)
    simp only [hx]
    exact lintegral_congr_ae (ae_restrict_of_ae hkj)
  have h2 : ∫⁻ t, k t * m {x | t ≤ u x} ∂ν = ∫⁻ t, j t * m {x | t ≤ v x} ∂ν := by
    refine lintegral_congr_ae (hkj.mono fun t ht ↦ ?_)
    have : m {x | t ≤ u x} = m {x | t ≤ v x} :=
      measure_congr (eventuallyEqSet_iff.2 (huv.mono fun x hx ↦ by simp [hx]))
    simp only [ht, this]
  rw [h1, h2]
  calc ∫⁻ x, (∫⁻ t in Iic (v x), j t ∂ν) ∂m
      = ∫⁻ x, ∫⁻ t, {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) (x, t) ∂ν ∂m := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_Iic]
        rfl
    _ = ∫⁻ t, ∫⁻ x, {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) (x, t) ∂m ∂ν :=
        lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ t, j t * m {x | t ≤ v x} ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator_const (measurableSet_le measurable_const hv)]
        rfl

/-- An upper set of real numbers has a countable subset with elements below each of its points. -/
private theorem exists_countable_subset_forall_le {A : Set ℝ} (hA : IsUpperSet A) :
    ∃ S ⊆ A, S.Countable ∧ ∀ t ∈ A, ∃ s ∈ S, s ≤ t := by
  refine ⟨A ∩ range ((↑) : ℚ → ℝ) ∪ {a | IsLeast A a},
    union_subset inter_subset_left fun a ha ↦ ha.1,
    ((countable_range _).mono inter_subset_right).union
      (Set.Subsingleton.countable fun a ha b hb ↦ IsLeast.unique ha hb), fun t ht ↦ ?_⟩
  by_cases h : IsLeast A t
  · exact ⟨t, .inr h, le_rfl⟩
  obtain ⟨a, ha, hat⟩ : ∃ a ∈ A, a < t := by
    by_contra hcon
    push Not at hcon
    exact h ⟨ht, hcon⟩
  obtain ⟨q, haq, hqt⟩ := exists_rat_btwn hat
  exact ⟨q, .inl ⟨hA haq.le ha, mem_range_self q⟩, hqt.le⟩

/-- If `k` has a nonzero integral up to a level whose superlevel set has infinite measure, both
sides of the layer-cake formula are infinite. -/
private theorem lintegral_setLIntegral_Iic_eq_of_measure_eq_top {ν : Measure ℝ} {v : X → ℝ}
    (hv : Measurable v) {k : ℝ → ℝ≥0∞} (hk : AEMeasurable k ν) {t : ℝ}
    (hFt : ∫⁻ s in Iic t, k s ∂ν ≠ 0) (ht : m {x | t ≤ v x} = ⊤) :
    ∫⁻ x, (∫⁻ s in Iic (v x), k s ∂ν) ∂m = ∫⁻ s, k s * m {x | s ≤ v x} ∂ν := by
  set F : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ t in Iic y, k t ∂ν
  have hFm : Monotone F := fun a b hab ↦ lintegral_mono_set (Iic_subset_Iic.2 hab)
  have hL : ⊤ ≤ ∫⁻ x, F (v x) ∂m :=
    calc ⊤ = ∫⁻ _ in {x | t ≤ v x}, F t ∂m := by
          rw [setLIntegral_const, ht, ENNReal.mul_top hFt]
      _ ≤ ∫⁻ x in {x | t ≤ v x}, F (v x) ∂m :=
          setLIntegral_mono (hFm.measurable.comp hv) fun x hx ↦ hFm hx
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hR : ⊤ ≤ ∫⁻ s, k s * m {x | s ≤ v x} ∂ν :=
    calc ⊤ = ∫⁻ s in Iic t, k s * ⊤ ∂ν := by
          rw [lintegral_mul_const'' _ hk.restrict, ENNReal.mul_top hFt]
      _ ≤ ∫⁻ s in Iic t, k s * m {x | s ≤ v x} ∂ν := by
          refine setLIntegral_mono' measurableSet_Iic fun s hs ↦ ?_
          gcongr
          exact ht ▸ measure_mono fun x (hx : t ≤ v x) ↦ le_trans hs hx
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [top_le_iff.1 hL, top_le_iff.1 hR]

/-- A function `k ≥ 0` vanishes almost everywhere on the levels `t` with `∫_{(-∞, t]} k = 0`. -/
private theorem ae_eq_zero_of_setLIntegral_Iic_eq_zero {ν : Measure ℝ} {k : ℝ → ℝ≥0∞}
    (hk : AEMeasurable k ν) : ∀ᵐ t ∂ν, ∫⁻ s in Iic t, k s ∂ν = 0 → k t = 0 := by
  obtain ⟨T, hTA, hT, hTcov⟩ := exists_countable_subset_forall_le
    (A := Neg.neg ⁻¹' {t | ∫⁻ s in Iic t, k s ∂ν = 0}) fun a b hab ha ↦
      nonpos_iff_eq_zero.1 ((lintegral_mono_set (Iic_subset_Iic.2 (neg_le_neg hab))).trans_eq ha)
  have h0 : ∀ᵐ t ∂ν, ∀ s ∈ T, t ∈ Iic (-s) → k t = 0 :=
    (ae_ball_iff hT).2 fun s hs ↦ (ae_restrict_iff'₀ measurableSet_Iic.nullMeasurableSet).1
      ((lintegral_eq_zero_iff' hk.restrict).1 (hTA hs))
  filter_upwards [h0] with t ht ht0
  obtain ⟨s, hs, hst⟩ := hTcov (-t) (by simpa using ht0)
  exact ht s hs (le_neg.1 hst)

/-- **Layer cake from `-∞`**: `∫ (∫_{(-∞, u x]} k dν) dm x = ∫ k t · m {t ≤ u} dν t`. -/
theorem lintegral_setLIntegral_Iic_eq {ν : Measure ℝ} [SFinite ν]
    (hu : AEMeasurable u m) {k : ℝ → ℝ≥0∞} (hk : AEMeasurable k ν) :
    ∫⁻ x, (∫⁻ t in Iic (u x), k t ∂ν) ∂m = ∫⁻ t, k t * m {x | t ≤ u x} ∂ν := by
  obtain ⟨v, hv, huv⟩ := hu
  have h1 : ∫⁻ x, (∫⁻ t in Iic (u x), k t ∂ν) ∂m = ∫⁻ x, (∫⁻ t in Iic (v x), k t ∂ν) ∂m :=
    lintegral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])
  have h2 (t : ℝ) : m {x | t ≤ u x} = m {x | t ≤ v x} :=
    measure_congr (eventuallyEqSet_iff.2 (huv.mono fun x hx ↦ by simp [hx]))
  simp only [h1, h2]
  set F : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ t in Iic y, k t ∂ν
  have hFm : Monotone F := fun a b hab ↦ lintegral_mono_set (Iic_subset_Iic.2 hab)
  by_cases htop : ∃ t, F t ≠ 0 ∧ m {x | t ≤ v x} = ⊤
  · obtain ⟨t, hFt, ht⟩ := htop
    exact lintegral_setLIntegral_Iic_eq_of_measure_eq_top hv hk hFt ht
  -- otherwise `m` is σ-finite where the integrand of the left side does not vanish
  push Not at htop
  set A : Set ℝ := {t | F t ≠ 0}
  have hA : IsUpperSet A := fun a b hab ha hb ↦
    ha (nonpos_iff_eq_zero.1 ((hFm hab).trans_eq hb))
  set N := {x | v x ∈ A}
  have hN : MeasurableSet N := hv (hFm.measurable (measurableSet_singleton 0).compl)
  obtain ⟨S, hSA, hS, hcov⟩ := exists_countable_subset_forall_le hA
  have : SigmaFinite (m.restrict N) := by
    refine Measure.sigmaFinite_of_countable (S := insert Nᶜ ((fun s ↦ {x | s ≤ v x}) '' S))
      ((hS.image _).insert _) (forall_mem_insert.2 ⟨by simp [Measure.restrict_apply hN.compl],
        forall_mem_image.2 fun s hs ↦
          (Measure.restrict_apply_le _ _).trans_lt (htop s (hSA hs)).lt_top⟩)
      (sUnion_eq_univ_iff.2 fun x ↦ ?_)
    by_cases hx : x ∈ N
    · obtain ⟨s, hs, hsx⟩ := hcov _ hx
      exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hs), hsx⟩
    · exact ⟨_, mem_insert _ _, hx⟩
  have hL : ∫⁻ x, F (v x) ∂m = ∫⁻ x, F (v x) ∂(m.restrict N) :=
    (setLIntegral_eq_of_support_subset fun x hx ↦ hx).symm
  have hk0 : ∀ᵐ t ∂ν, F t = 0 → k t = 0 := ae_eq_zero_of_setLIntegral_Iic_eq_zero hk
  have hR : ∫⁻ t, k t * m {x | t ≤ v x} ∂ν = ∫⁻ t, k t * m.restrict N {x | t ≤ v x} ∂ν := by
    refine lintegral_congr_ae (hk0.mono fun t ht ↦ ?_)
    by_cases h : F t = 0
    · simp [ht h]
    · have hsub : {x | t ≤ v x} ⊆ N := fun x hx ↦ hA hx h
      simp only [Measure.restrict_apply' hN, inter_eq_left.2 hsub]
  rw [hL, hR]
  exact lintegral_setLIntegral_Iic_eq_of_sFinite hv.aemeasurable hk

/-- If `K' = k ≥ 0` and `K → 0` at `-∞`, then `∫_{(-∞, y]} k = K y`. -/
theorem setLIntegral_Iic_ofReal_of_hasDerivAt {K k : ℝ → ℝ} (hK : ∀ t, HasDerivAt K (k t) t)
    (h0 : ∀ t, 0 ≤ k t) (hlim : Tendsto K atBot (𝓝 0)) (y : ℝ) :
    ∫⁻ t in Iic y, ENNReal.ofReal (k t) = ENNReal.ofReal (K y) := by
  have hcont : Continuous K := continuous_iff_continuousAt.2 fun t ↦ (hK t).continuousAt
  have hmono : Monotone K := monotone_of_hasDerivAt_nonneg hK h0
  have hK0 : ∀ t, 0 ≤ K t := fun t ↦
    le_of_tendsto hlim ((eventually_le_atBot t).mono fun s hs ↦ hmono hs)
  have hint : ∀ a, IntegrableOn k (Ioc a y) := fun a ↦
    intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn (fun t _ ↦ hK t)
      fun t _ ↦ h0 t
  have hI : IntegrableOn k (Iic y) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (l := atBot) (a := id) (K y) y
      hint tendsto_id ((eventually_le_atBot y).mono fun a ha ↦ ?_)
    have h1 : ∫ t in a..y, ‖k t‖ = ∫ t in a..y, k t :=
      intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (h0 t)
    rw [id, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hK t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 (hint a))]
    linarith [hK0 a]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h0),
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hK t) hI hlim, sub_zero]

/-- **Layer cake for a primitive**: if `K' = k ≥ 0` and `K → 0` at `-∞`, then
`∫ K (u x) dm x = ∫ k t · m {t ≤ u} dt`. -/
theorem lintegral_ofReal_comp_eq_of_hasDerivAt (hu : AEMeasurable u m) {K k : ℝ → ℝ}
    (hK : ∀ t, HasDerivAt K (k t) t) (h0 : ∀ t, 0 ≤ k t) (hlim : Tendsto K atBot (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (K (u x)) ∂m = ∫⁻ t, ENNReal.ofReal (k t) * m {x | t ≤ u x} := by
  have hk : k = deriv K := funext fun t ↦ (hK t).deriv.symm
  have hkm : Measurable fun t ↦ ENNReal.ofReal (k t) :=
    hk ▸ (measurable_deriv K).ennreal_ofReal
  rw [← lintegral_setLIntegral_Iic_eq hu hkm.aemeasurable]
  exact lintegral_congr fun x ↦ (setLIntegral_Iic_ofReal_of_hasDerivAt hK h0 hlim _).symm

end AnalysisToolkit
