/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.BoundedVariation.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.Slicing.Criterion
public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Measurability of the essential boundary, and the theorem of De Giorgi and Federer

The essential interior, exterior and boundary are those of Tau Ceti
(`TauCeti.essentialInterior`, `TauCeti.essentialExterior`, `TauCeti.essentialBoundary`).

## Main results

* `measurableSet_essentialInterior`, `measurableSet_essentialExterior`,
  `measurableSet_essentialBoundary`: the three sets are measurable, for every set `s`, measurable
  or not, and every locally finite measure on a second countable pseudometric space.
* `essentialBoundary_preimage_linearIsometryEquiv`: the essential boundary commutes with linear
  isometries.
* `perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter_of_nullMeasurableSet`,
  `perimeter_eq_euclideanHausdorffMeasure_essentialBoundary`: the perimeter of a set, in an open
  set or in the whole space, is the measure `μHE[d - 1]` (the Hausdorff measure `H^{d-1}` with the
  Euclidean normalization) of its essential boundary, for every null measurable set in every
  dimension `d`, also when the perimeter is infinite. Tau Ceti has it for `d ≥ 2` and locally
  finite perimeter (`TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`), for
  the line (`TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter`) and the inequality `≤`
  (`TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter`).

For the measurability, the proportion of `s` in the closed ball of radius `r` around `x` is a
measurable function of `x`, and it is continuous from the right in `r`; so the density can be
computed along rational radii.

**Provenance.** MR4805837, `LinearStatistics/EssentialBoundary.lean` (same author, Apache-2.0);
the measurability statements are new.
-/

public section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

section Measurability

variable {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsLocallyFiniteMeasure μ]

/-- The measure of the part of `s` in the closed ball of radius `r` is a measurable function of
the centre. -/
private lemma measurable_measure_inter_closedBall (s : Set α) (r : ℝ) :
    Measurable fun x ↦ μ (s ∩ Metric.closedBall x r) := by
  have h (x : α) : μ (s ∩ Metric.closedBall x r) =
      μ.restrict (toMeasurable μ s) (Metric.closedBall x r) := by
    rw [Measure.restrict_toMeasurable_of_sfinite, Measure.restrict_apply measurableSet_closedBall,
      inter_comm]
  simp_rw [h]
  have hm : MeasurableSet {q : α × α | dist q.2 q.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left (ν := μ.restrict (toMeasurable μ s)) hm

/-- The measure of the part of `s` in a small closed ball is continuous from the right in the
radius. -/
private lemma tendsto_measure_inter_closedBall (s : Set α) (x : α) {r R : ℝ} (hr : r < R)
    (hR : μ (Metric.closedBall x R) ≠ ∞) :
    Tendsto (fun t ↦ μ (s ∩ Metric.closedBall x t)) (𝓝[>] r)
      (𝓝 (μ (s ∩ Metric.closedBall x r))) := by
  have h (t : ℝ) : μ (s ∩ Metric.closedBall x t) =
      μ.restrict (toMeasurable μ s) (Metric.closedBall x t) := by
    rw [Measure.restrict_toMeasurable_of_sfinite, Measure.restrict_apply measurableSet_closedBall,
      inter_comm]
  simp_rw [h]
  have hI : ⋂ t > r, Metric.closedBall x t = Metric.closedBall x r := by
    ext y
    simp only [mem_iInter, Metric.mem_closedBall]
    exact ⟨le_of_forall_gt_imp_ge_of_dense, fun h t ht ↦ h.trans ht.le⟩
  rw [← hI]
  exact tendsto_measure_biInter_gt (fun t _ ↦ measurableSet_closedBall.nullMeasurableSet)
    (fun i j _ hij ↦ Metric.closedBall_subset_closedBall hij)
    ⟨R, hr, ne_top_of_le_ne_top hR (Measure.restrict_apply_le _ _)⟩

/-- A density may be computed along rational radii. -/
private lemma hasDensityAt_iff_tendsto_rat (s : Set α) (x : α) (d : ℝ≥0∞) :
    HasDensityAt μ s x d ↔
      Tendsto (fun q : ℚ ↦ μ (s ∩ Metric.closedBall x q) / μ (Metric.closedBall x q))
        (comap ((↑) : ℚ → ℝ) (𝓝[>] 0)) (𝓝 d) := by
  rw [hasDensityAt_iff]
  set f : ℝ → ℝ≥0∞ := fun r ↦ μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) with hf
  change Tendsto f (𝓝[>] 0) (𝓝 d) ↔ Tendsto (f ∘ ((↑) : ℚ → ℝ)) _ (𝓝 d)
  refine ⟨fun h ↦ h.comp tendsto_comap, fun h C hC ↦ ?_⟩
  obtain ⟨D, hD, hDc, hDC⟩ := exists_mem_nhds_isClosed_subset hC
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > (0 : ℝ), ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 δ → f q ∈ D := by
    obtain ⟨t, ht, hts⟩ := mem_comap.1 (h hD)
    obtain ⟨δ, hδ, hδt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
    exact ⟨δ, hδ, fun q hq ↦ hts (hδt hq)⟩
  obtain ⟨R, hR, hfin⟩ : ∃ R > (0 : ℝ), μ (Metric.closedBall x R) ≠ ∞ := by
    obtain ⟨U, hU, hμU⟩ := μ.finiteAt_nhds x
    obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    exact ⟨R, hR, ((measure_mono hRU).trans_lt hμU).ne⟩
  -- every rational radius to the right of `r` lies in the range where `f ∈ D`
  have hrat (r : ℝ) : ∃ᶠ t in 𝓝[>] r, t ∈ range ((↑) : ℚ → ℝ) := by
    refine (nhdsGT_basis r).frequently_iff.2 fun b hb ↦ ?_
    obtain ⟨q, hq⟩ := exists_rat_btwn hb
    exact ⟨q, hq, q, rfl⟩
  by_cases hpos : ∀ r > 0, μ (Metric.closedBall x r) ≠ 0
  · refine mem_map.2 (mem_of_superset (Ioo_mem_nhdsGT (lt_min hδ hR)) fun r hr ↦ hDC ?_)
    have hrR : r < R := hr.2.trans_le (min_le_right _ _)
    have hball := tendsto_measure_inter_closedBall (μ := μ) univ x hrR hfin
    simp only [univ_inter] at hball
    have hlim : Tendsto f (𝓝[>] r) (𝓝 (f r)) :=
      ENNReal.Tendsto.div (tendsto_measure_inter_closedBall s x hrR hfin)
        (.inr (hpos r hr.1)) hball
        (.inl (ne_top_of_le_ne_top hfin (measure_mono (Metric.closedBall_subset_closedBall
          hrR.le))))
    refine hDc.mem_of_frequently_of_tendsto ?_ hlim
    refine ((hrat r).and_eventually (Ioo_mem_nhdsGT (hr.2.trans_le (min_le_left _ _)))).mono ?_
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    exact hsub q ⟨hr.1.trans hq.1, hq.2⟩
  · -- some ball is null, so `f` vanishes near `0`
    push Not at hpos
    obtain ⟨r₀, hr₀, h0⟩ := hpos
    have hf0 (r : ℝ) (hr : r ≤ r₀) : f r = 0 := by
      have : μ (s ∩ Metric.closedBall x r) = 0 :=
        measure_mono_null (inter_subset_right.trans (Metric.closedBall_subset_closedBall hr)) h0
      simp [hf, this]
    obtain ⟨q, hq⟩ := exists_rat_btwn (lt_min hδ hr₀)
    have h0D : (0 : ℝ≥0∞) ∈ D := by
      simpa [hf0 q (hq.2.le.trans (min_le_right _ _))] using
        hsub q ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩
    refine mem_map.2 (mem_of_superset (Ioo_mem_nhdsGT hr₀) fun r hr ↦ hDC ?_)
    rwa [hf0 r hr.2.le]

private lemma measurableSet_setOf_hasDensityAt (s : Set α) (d : ℝ≥0∞) :
    MeasurableSet {x | HasDensityAt μ s x d} := by
  simp only [hasDensityAt_iff_tendsto_rat]
  refine measurableSet_tendsto (𝓝 d) fun q ↦
    (measurable_measure_inter_closedBall s q).div ?_
  simpa only [univ_inter] using measurable_measure_inter_closedBall (μ := μ) univ q

/-- The essential interior of any set is measurable. -/
theorem measurableSet_essentialInterior (s : Set α) :
    MeasurableSet (essentialInterior μ s) := by
  rw [show essentialInterior μ s = {x | HasDensityAt μ s x 1} from
    Set.ext fun _ ↦ mem_essentialInterior]
  exact measurableSet_setOf_hasDensityAt s 1

/-- The essential exterior of any set is measurable. -/
theorem measurableSet_essentialExterior (s : Set α) :
    MeasurableSet (essentialExterior μ s) := by
  rw [show essentialExterior μ s = {x | HasDensityAt μ s x 0} from
    Set.ext fun _ ↦ mem_essentialExterior]
  exact measurableSet_setOf_hasDensityAt s 0

/-- The essential boundary of any set is measurable. -/
theorem measurableSet_essentialBoundary (s : Set α) :
    MeasurableSet (essentialBoundary μ s) := by
  rw [essentialBoundary_def]
  exact ((measurableSet_essentialInterior s).union (measurableSet_essentialExterior s)).compl

end Measurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The essential boundary commutes with linear isometries. -/
theorem essentialBoundary_preimage_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : Set F) :
    essentialBoundary volume (e ⁻¹' s) = e ⁻¹' essentialBoundary volume s := by
  have h (d : ℝ≥0∞) (x : E) : HasDensityAt volume (e ⁻¹' s) x d ↔
      HasDensityAt volume s (e x) d := by
    rw [hasDensityAt_iff, hasDensityAt_iff]
    refine tendsto_congr fun r ↦ ?_
    have hb : Metric.closedBall x r = e ⁻¹' Metric.closedBall (e x) r := by
      ext y; simp
    have hm (t : Set F) : volume (e ⁻¹' t) = volume t :=
      e.measurePreserving.measure_preimage_equiv (f := e.toHomeomorph.toMeasurableEquiv) t
    rw [hb, ← preimage_inter, hm, hm]
  ext x
  simp only [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior, mem_preimage, h]

/-- **De Giorgi and Federer**: the perimeter of a set in an open set `Ω` is the measure `H^{d-1}`
of the part of its essential boundary in `Ω`, also when one of them is infinite. Here `H^{d-1}` is
`μHE[d - 1]`, the Hausdorff measure with the Euclidean normalization, a constant multiple of
Mathlib's `μH[d - 1]`; the constant is `1` for `d ≤ 2`. In dimension `0` both sides are `0`. -/
theorem perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter_of_nullMeasurableSet
    {s : Set E} (hs : NullMeasurableSet s volume) (Ω : TopologicalSpace.Opens E) :
    TauCeti.perimeter volume Ω s =
      μHE[Module.finrank ℝ E - 1] (essentialBoundary volume s ∩ Ω) := by
  refine le_antisymm (perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter Ω hs) ?_
  -- it is enough to treat a Borel set
  obtain ⟨t, ht, hst⟩ := hs
  rw [essentialBoundary_congr_ae hst,
    show TauCeti.perimeter volume Ω s = TauCeti.perimeter volume Ω t by
      rw [perimeter_def, perimeter_def]
      exact totalVariationOn_congr_ae (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set hst))]
  rcases (by omega : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1 ∨ 2 ≤ Module.finrank ℝ E) with
    h0 | h1 | h2
  · have : Subsingleton E := Module.finrank_zero_iff.1 h0
    have hb : essentialBoundary volume t = ∅ := by
      rcases Subsingleton.eq_empty_or_singleton (s := t) Set.subsingleton_of_subsingleton with
        rfl | ⟨x, rfl⟩
      · ext y
        simp [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior,
          hasDensityAt_iff]
      · rw [show ({x} : Set E) = univ from Subsingleton.eq_univ_of_nonempty ⟨x, rfl⟩]
        ext y
        have hy (r : ℝ) (hr : r ∈ Ioi 0) : (1 : ℝ≥0∞) =
            volume (univ ∩ Metric.closedBall y r) / volume (Metric.closedBall y r) := by
          rw [univ_inter, ENNReal.div_self (Metric.measure_closedBall_pos _ _ hr).ne'
            measure_closedBall_lt_top.ne]
        simp only [mem_essentialBoundary, mem_essentialInterior, mem_empty_iff_false, iff_false]
        exact fun h ↦ h.1 (hasDensityAt_iff.2
          (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono hy)))
    simp [hb]
  · let e : ℝ ≃ₗᵢ[ℝ] E :=
      (stdOrthonormalBasis ℝ ℝ).equiv (stdOrthonormalBasis ℝ E) (finCongr (by simp [h1]))
    have h3 := e.perimeter_comap (s := t) (Ω := Ω) e.measurePreserving
      e.symm.continuous.measurable
    rw [← h3, TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter
      (ht.preimage e.continuous.measurable).nullMeasurableSet, h1,
      essentialBoundary_preimage_linearIsometryEquiv,
      Nat.sub_self, euclideanHausdorffMeasure_zero_apply]
    have h4 : (e ⁻¹' (essentialBoundary volume t ∩ Ω)).encard =
        (essentialBoundary volume t ∩ Ω).encard :=
      Set.encard_preimage_of_bijective e.bijective _
    rw [← h4]
    exact le_rfl
  · by_cases htop : TauCeti.perimeter volume Ω t = (⊤ : ℝ≥0∞)
    · rw [htop]; exact le_top
    · exact (perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter h2
        ((locallyIntegrable_const (1 : ℝ)).indicator ht |>.locallyIntegrableOn _)
        fun K _ hK ↦ ⟨Ω, hK, by rwa [← perimeter_def]⟩).ge

/-- **De Giorgi and Federer** on the whole space: the perimeter of a null measurable set is the
measure `H^{d-1}` (`μHE[d - 1]`, with the Euclidean normalization) of its essential boundary, also
when one of them is infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure_essentialBoundary {s : Set E}
    (hs : NullMeasurableSet s volume) :
    TauCeti.perimeter volume ⊤ s =
      μHE[Module.finrank ℝ E - 1] (essentialBoundary volume s) := by
  simpa using perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter_of_nullMeasurableSet
    hs ⊤

end AnalysisToolkit
