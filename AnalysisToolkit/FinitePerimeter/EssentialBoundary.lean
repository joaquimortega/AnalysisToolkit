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
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Measurability of the essential boundary, and the theorem of De Giorgi and Federer

The essential interior, exterior and boundary are those of Tau Ceti
(`TauCeti.essentialInterior`, `TauCeti.essentialExterior`, `TauCeti.essentialBoundary`).

## Main results

* `measurableSet_essentialInterior`, `measurableSet_essentialExterior`,
  `measurableSet_essentialBoundary`: the three sets are measurable, for every set `s`, measurable
  or not, and every measure on a pseudometric space where the open sets are measurable.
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

For the measurability, the measure of the part of `s` in the open ball of radius `r` around `x` is a
lower semicontinuous function of `x`, and the density can be computed with open balls of rational
radii.

**Provenance.** MR4805837, `LinearStatistics/EssentialBoundary.lean` (same author, Apache-2.0);
the measurability statements are new.
-/

public section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

section Measurability

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α}

/-- The measure of the part of `s` in the open ball of radius `r` is a measurable function of the
centre. -/
private lemma measurable_measure_inter_ball (s : Set α) (r : ℝ) :
    Measurable fun x ↦ μ (s ∩ Metric.ball x r) := by
  have h (x : α) : μ (s ∩ Metric.ball x r) = μ.restrict s (Metric.eball x (ENNReal.ofReal r)) := by
    rw [Metric.eball_ofReal, Measure.restrict_apply measurableSet_ball, inter_comm]
  simp_rw [h]
  exact (Measure.lowerSemicontinuous_measure_eball _ _).measurable

/-- The measures of the parts of `s` in the open balls of radius `t` tend to the one in the closed
ball of radius `r` as `t` decreases to `r`. -/
private lemma tendsto_measure_inter_ball (s : Set α) (x : α) {r R : ℝ} (hr : r < R)
    (hR : μ (Metric.closedBall x R) ≠ ∞) :
    Tendsto (fun t ↦ μ (s ∩ Metric.ball x t)) (𝓝[>] r) (𝓝 (μ (s ∩ Metric.closedBall x r))) := by
  have hb (t : ℝ) : μ (s ∩ Metric.ball x t) = μ.restrict s (Metric.ball x t) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  have hI : ⋂ t > r, Metric.ball x t = Metric.closedBall x r := by
    ext y
    simp only [mem_iInter, Metric.mem_closedBall, Metric.mem_ball]
    exact ⟨fun h ↦ le_of_forall_gt fun t ht ↦ h t ht, fun h t ht ↦ h.trans_lt ht⟩
  rw [← inter_comm, ← Measure.restrict_apply measurableSet_closedBall, ← hI]
  simp_rw [hb]
  exact tendsto_measure_biInter_gt (fun t _ ↦ measurableSet_ball.nullMeasurableSet)
    (fun i j _ hij ↦ Metric.ball_subset_ball hij)
    ⟨R, hr, ne_top_of_le_ne_top hR ((Measure.restrict_apply_le _ _).trans
      (measure_mono Metric.ball_subset_closedBall))⟩

/-- The measures of the parts of `s` in the closed balls of radius `t` tend to the one in the open
ball of radius `r` as `t` increases to `r`. -/
private lemma tendsto_measure_inter_closedBall (s : Set α) (x : α) (r : ℝ) :
    Tendsto (fun t ↦ μ (s ∩ Metric.closedBall x t)) (𝓝[<] r) (𝓝 (μ (s ∩ Metric.ball x r))) := by
  simpa [Measure.restrict_apply, measurableSet_ball, measurableSet_closedBall, inter_comm] using
    tendsto_setLIntegral_closedBall_nhdsLT (μ.restrict s) (fun _ ↦ 1) x r

/-- The proportion of `s` in the open balls is, at small radii, the left limit of the proportion in
the closed balls, which is the right limit of the first one. If all the balls about `x` have measure
`∞`, or one is null, both proportions vanish near `0`. -/
private lemma eventually_tendsto_proportion (μ : Measure α) (s : Set α) (x : α) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ μ (s ∩ Metric.closedBall x t) / μ (Metric.closedBall x t)) (𝓝[<] r)
        (𝓝 (μ (s ∩ Metric.ball x r) / μ (Metric.ball x r))) ∧
      Tendsto (fun t ↦ μ (s ∩ Metric.ball x t) / μ (Metric.ball x t)) (𝓝[>] r)
        (𝓝 (μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))) := by
  have hhalf (r : ℝ) (hr : 0 < r) : μ (Metric.closedBall x (r / 2)) ≤ μ (Metric.ball x r) :=
    measure_mono (Metric.closedBall_subset_ball (half_lt_self hr))
  -- the case of proportions that vanish near `0`
  have key {R : ℝ} (hR : 0 < R)
      (h : ∀ t ∈ Ioo 0 R, μ (s ∩ Metric.closedBall x t) / μ (Metric.closedBall x t) = 0 ∧
        μ (s ∩ Metric.ball x t) / μ (Metric.ball x t) = 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ μ (s ∩ Metric.closedBall x t) / μ (Metric.closedBall x t)) (𝓝[<] r)
        (𝓝 (μ (s ∩ Metric.ball x r) / μ (Metric.ball x r))) ∧
      Tendsto (fun t ↦ μ (s ∩ Metric.ball x t) / μ (Metric.ball x t)) (𝓝[>] r)
        (𝓝 (μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have h1 : ∀ᶠ t in 𝓝 r, t ∈ Ioo 0 R := Ioo_mem_nhds hr.1 hr.2
    rw [(h r hr).1, (h r hr).2]
    exact ⟨tendsto_const_nhds.congr' ((h1.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦
        (h t ht).1.symm),
      tendsto_const_nhds.congr' ((h1.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦
        (h t ht).2.symm)⟩
  by_cases hfin : ∃ R > (0 : ℝ), μ (Metric.closedBall x R) ≠ ∞
  swap
  · push Not at hfin
    refine key one_pos fun t ht ↦ ⟨by rw [hfin t ht.1, ENNReal.div_top], ?_⟩
    rw [top_le_iff.1 ((hfin _ (half_pos ht.1)).ge.trans (hhalf t ht.1)), ENNReal.div_top]
  by_cases hpos : ∀ r > 0, μ (Metric.closedBall x r) ≠ 0
  swap
  · push Not at hpos
    obtain ⟨R, hR, h0⟩ := hpos
    refine key hR fun t ht ↦ ?_
    have h1 : μ (s ∩ Metric.closedBall x t) = 0 := measure_mono_null
      (inter_subset_right.trans (Metric.closedBall_subset_closedBall ht.2.le)) h0
    have h2 : μ (s ∩ Metric.ball x t) = 0 :=
      measure_mono_null (inter_subset_inter_right _ Metric.ball_subset_closedBall) h1
    simp [h1, h2]
  obtain ⟨R, hR, hRfin⟩ := hfin
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hb : μ (Metric.ball x r) ≠ 0 := fun h ↦
    hpos _ (half_pos hr.1) (nonpos_iff_eq_zero.1 ((hhalf r hr.1).trans h.le))
  have hcfin : μ (Metric.closedBall x r) ≠ ∞ :=
    ne_top_of_le_ne_top hRfin (measure_mono (Metric.closedBall_subset_closedBall hr.2.le))
  have hbfin : μ (Metric.ball x r) ≠ ∞ :=
    ne_top_of_le_ne_top hcfin (measure_mono Metric.ball_subset_closedBall)
  have h1 := tendsto_measure_inter_closedBall (μ := μ) univ x r
  have h2 := tendsto_measure_inter_ball (μ := μ) univ x hr.2 hRfin
  simp only [univ_inter] at h1 h2
  exact ⟨ENNReal.Tendsto.div (tendsto_measure_inter_closedBall s x r) (.inr hb) h1 (.inl hbfin),
    ENNReal.Tendsto.div (tendsto_measure_inter_ball s x hr.2 hRfin) (.inr (hpos r hr.1)) h2
      (.inl hcfin)⟩

/-- If `u → d` at `0⁺` along the set `A`, and the values of `v` at small points are cluster points
of `u` along `A`, then `v → d` at `0⁺`. -/
private lemma tendsto_of_eventually_mapClusterPt {u v : ℝ → ℝ≥0∞} {A : Set ℝ} {d : ℝ≥0∞}
    (hu : Tendsto u (𝓝[>] 0 ⊓ 𝓟 A) (𝓝 d))
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), MapClusterPt (v r) (𝓝 r ⊓ 𝓟 A) u) : Tendsto v (𝓝[>] 0) (𝓝 d) := by
  intro C hC
  obtain ⟨D, hD, hDc, hDC⟩ := exists_mem_nhds_isClosed_subset hC
  obtain ⟨δ, hδ, hδD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (mem_inf_principal.1 (hu hD))
  rw [mem_map]
  filter_upwards [h, Ioo_mem_nhdsGT hδ] with r hr hrδ
  refine hDC (by_contra fun hrD ↦ ?_)
  refine (mapClusterPt_iff_frequently.1 hr _ (hDc.isOpen_compl.mem_nhds hrD)) ?_
  filter_upwards [mem_inf_of_left (Ioo_mem_nhds hrδ.1 hrδ.2),
    mem_inf_of_right (mem_principal_self A)] with t ht htA
  exact not_not_intro (hδD ht htA)

/-- A density may be computed with open balls, along rational radii. -/
private lemma hasDensityAt_iff_tendsto_rat (s : Set α) (x : α) (d : ℝ≥0∞) :
    HasDensityAt μ s x d ↔
      Tendsto (fun q : ℚ ↦ μ (s ∩ Metric.ball x q) / μ (Metric.ball x q))
        (comap ((↑) : ℚ → ℝ) (𝓝[>] 0)) (𝓝 d) := by
  rw [hasDensityAt_iff]
  have h := eventually_tendsto_proportion μ s x
  refine ⟨fun hd ↦ Tendsto.comp (g := fun r : ℝ ↦ μ (s ∩ Metric.ball x r) / μ (Metric.ball x r))
    (tendsto_of_eventually_mapClusterPt (A := univ) (by simpa using hd) (h.mono fun r hr ↦ ?_))
    tendsto_comap, fun hd ↦ ?_⟩
  · exact hr.1.mapClusterPt.mono (by simp [nhdsWithin_le_nhds])
  refine tendsto_of_eventually_mapClusterPt (A := range ((↑) : ℚ → ℝ))
    (u := fun r : ℝ ↦ μ (s ∩ Metric.ball x r) / μ (Metric.ball x r)) ?_ (h.mono fun r hr ↦ ?_)
  · rw [← map_comap]
    exact hd
  have : (𝓝[>] r ⊓ 𝓟 (range ((↑) : ℚ → ℝ))).NeBot := by
    refine frequently_mem_iff_neBot.1 ((nhdsGT_basis r).frequently_iff.2 fun b hb ↦ ?_)
    obtain ⟨q, hq⟩ := exists_rat_btwn hb
    exact ⟨q, hq, q, rfl⟩
  exact (hr.2.mono_left inf_le_left).mapClusterPt.mono (inf_le_inf_right _ nhdsWithin_le_nhds)

private lemma measurableSet_setOf_hasDensityAt (s : Set α) (d : ℝ≥0∞) :
    MeasurableSet {x | HasDensityAt μ s x d} := by
  simp only [hasDensityAt_iff_tendsto_rat]
  refine measurableSet_tendsto (𝓝 d) fun q ↦ (measurable_measure_inter_ball s q).div ?_
  simpa only [univ_inter] using measurable_measure_inter_ball (μ := μ) univ q

/-- The essential interior of any set is measurable, for any measure. -/
theorem measurableSet_essentialInterior (s : Set α) :
    MeasurableSet (essentialInterior μ s) := by
  rw [show essentialInterior μ s = {x | HasDensityAt μ s x 1} from
    Set.ext fun _ ↦ mem_essentialInterior]
  exact measurableSet_setOf_hasDensityAt s 1

/-- The essential exterior of any set is measurable, for any measure. -/
theorem measurableSet_essentialExterior (s : Set α) :
    MeasurableSet (essentialExterior μ s) := by
  rw [show essentialExterior μ s = {x | HasDensityAt μ s x 0} from
    Set.ext fun _ ↦ mem_essentialExterior]
  exact measurableSet_setOf_hasDensityAt s 0

/-- The essential boundary of any set is measurable, for any measure. -/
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
