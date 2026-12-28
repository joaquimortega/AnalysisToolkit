/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Minkowski.GraphChart
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Cutting a smooth boundary into pieces

## Main results

* `AnalysisToolkit.RiemannianManifold.Minkowski.exists_pieces`: a compact smooth
  boundary of finite measure is
  covered by finitely many compact pieces, each in a box of a graph chart, whose measures add up to
  at most the measure of the boundary.
* `AnalysisToolkit.RiemannianManifold.Minkowski.GraphChart.eventually_volume_le`: the volume
  of the points
  outside `A` within distance `ε` of one piece is at most a constant close to `1`, times `ε`, times
  the volume of a small neighbourhood of the projection of the piece.
* `AnalysisToolkit.RiemannianManifold.Minkowski.exists_mem_frontier_edist_lt`: a
  point outside an open set
  which is `ε`-close to its closure is `ε`-close to its boundary.

**Provenance.** MR4929479, `Monotonicity/Geometry/Minkowski/Pieces.lean`; long proofs divided.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold.Minkowski

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {A : Set M} {η : ℝ≥0}

/-- The volume of the slab of height `t` above the graph of `g`, over the set `S`. -/
private theorem volume_slab_above_graph {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {g : F → ℝ} (hg : Measurable g)
    {S : Set F} (hS : MeasurableSet S)
    (t : ℝ) :
    volume {w : WithLp 2 (F × ℝ) | w.fst ∈ S ∧ w.snd - g w.fst ∈ Icc 0 t}
      = ENNReal.ofReal t * volume S := by
  set A : Set (F × ℝ) := {p | p.1 ∈ S ∧ p.2 - g p.1 ∈ Icc 0 t} with hAdef
  have hA : MeasurableSet A :=
    (measurable_fst hS).inter ((measurable_snd.sub (hg.comp measurable_fst)) measurableSet_Icc)
  have h1 : volume (WithLp.ofLp (p := 2) ⁻¹' A) = volume A :=
    (WithLp.volume_preserving_ofLp F ℝ).measure_preimage hA.nullMeasurableSet
  refine h1.trans ?_
  have h2 : ∀ y, volume (Prod.mk y ⁻¹' A) = S.indicator (fun _ ↦ ENNReal.ofReal t) y := by
    intro y
    by_cases hy : y ∈ S
    · have : Prod.mk y ⁻¹' A = Icc (g y) (g y + t) := by
        ext z
        simp [hAdef, hy, mem_Icc, add_comm]
      rw [this, Real.volume_Icc, indicator_of_mem hy, add_sub_cancel_left]
    · have : Prod.mk y ⁻¹' A = ∅ := by
        ext z
        simp [hAdef, hy]
      rw [this, measure_empty, indicator_of_notMem hy]
  rw [Measure.volume_eq_prod, Measure.prod_apply hA, lintegral_congr h2,
    lintegral_indicator_const hS]

/-- The distances to a point, separately in the base and in the height, are continuous. -/
private theorem continuous_dists {F : Type*} [NormedAddCommGroup F] (y : F) (z : ℝ) :
    Continuous (fun w : WithLp 2 (F × ℝ) ↦ dist w.fst y) ∧
      Continuous (fun w : WithLp 2 (F × ℝ) ↦ dist w.snd z) := by
  have h := WithLp.prod_continuous_ofLp 2 F ℝ
  exact ⟨(continuous_fst.comp h).dist continuous_const,
    (continuous_snd.comp h).dist continuous_const⟩

namespace GraphChart

variable (Φ : GraphChart I A η)

/-- The half height of the boxes of a graph chart. -/
noncomputable def height : ℝ := (1 + η) / 2 * Φ.radius

/-- The compact box of base radius `s`. -/
def box (s : ℝ) : Set M :=
  Φ.chart.symm '' {w | dist w.fst Φ.base ≤ s ∧ dist w.snd (Φ.graph Φ.base) ≤ Φ.height}

/-- The open box of base radius `s`. -/
private def openBox (s : ℝ) : Set M :=
  Φ.chart.source ∩ Φ.chart ⁻¹' {w | dist w.fst Φ.base < s ∧ dist w.snd (Φ.graph Φ.base) < Φ.height}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The boxes have positive height. -/
private theorem height_pos : 0 < Φ.height := by
  have := Φ.radius_pos
  unfold height
  positivity

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The boxes are lower than the cylinder. -/
private theorem height_lt_radius (hη : η < 1) : Φ.height < Φ.radius := by
  have : (η : ℝ) < 1 := hη
  have := Φ.radius_pos
  unfold height
  nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The open box is open. -/
private theorem isOpen_openBox (s : ℝ) : IsOpen (Φ.openBox s) := by
  have h := continuous_dists Φ.base (Φ.graph Φ.base)
  exact Φ.chart.isOpen_inter_preimage
    ((isOpen_lt h.1 continuous_const).and (isOpen_lt h.2 continuous_const))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- A point of the compact box lies in the source, with coordinates in the closed box. -/
private theorem mem_box (hη : η < 1) {s : ℝ} (hs : s < Φ.radius) {x : M} (hx : x ∈ Φ.box s) :
    x ∈ Φ.chart.source ∧ dist (Φ.chart x).fst Φ.base ≤ s ∧
      dist (Φ.chart x).snd (Φ.graph Φ.base) ≤ Φ.height := by
  obtain ⟨w, hw, rfl⟩ := hx
  have hwt : w ∈ Φ.chart.target :=
    Φ.cylinder_subset w (hw.1.trans_lt hs) (hw.2.trans_lt (Φ.height_lt_radius hη))
  rw [Φ.chart.right_inv hwt]
  exact ⟨Φ.chart.map_target hwt, hw⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The open box lies in the compact box. -/
private theorem openBox_subset_box (s : ℝ) : Φ.openBox s ⊆ Φ.box s :=
  fun x hx ↦ ⟨Φ.chart x, ⟨hx.2.1.le, hx.2.2.le⟩, Φ.chart.left_inv hx.1⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The closed box is compact. -/
private theorem isCompact_box (hη : η < 1) {s : ℝ} (hs : s < Φ.radius) : IsCompact (Φ.box s) := by
  set C : Set (WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ)) :=
    {w | dist w.fst Φ.base ≤ s ∧ dist w.snd (Φ.graph Φ.base) ≤ Φ.height}
  have hCc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h := continuous_dists Φ.base (Φ.graph Φ.base)
      exact (isClosed_le h.1 continuous_const).and (isClosed_le h.2 continuous_const)
    · refine (Metric.isBounded_closedBall (x := WithLp.toLp 2 (Φ.base, Φ.graph Φ.base))
        (r := s + Φ.height)).subset fun w hw ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans ?_
      rw [WithLp.sub_fst, WithLp.sub_snd, ← dist_eq_norm, ← dist_eq_norm]
      exact add_le_add hw.1 hw.2
  refine hCc.image_of_continuousOn (Φ.chart.continuousOn_symm.mono fun w hw ↦ ?_)
  exact Φ.cylinder_subset w (hw.1.trans_lt hs) (hw.2.trans_lt (Φ.height_lt_radius hη))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- On the part of `∂A` in the box but not in the open box, the distance to the axis is `s`. -/
private theorem dist_fst_eq_of_mem_diff (hη : η < 1) {s : ℝ} (hs : s < Φ.radius) {x : M}
    (hx : x ∈ (frontier A ∩ Φ.box s) \ Φ.openBox s) : dist (Φ.chart x).fst Φ.base = s := by
  obtain ⟨⟨hxf, hxb⟩, hxo⟩ := hx
  obtain ⟨hxs, h1, h2⟩ := Φ.mem_box hη hs hxb
  refine h1.antisymm (not_lt.1 fun hlt ↦ hxo ⟨hxs, hlt, ?_⟩)
  have hz := Φ.eq_graph x hxs (h1.trans_lt hs) (h2.trans_lt (Φ.height_lt_radius hη)) hxf
  rw [hz]
  refine (Φ.lipschitz_graph.dist_le_mul _ _).trans_lt ?_
  have : (η : ℝ) < 1 := hη
  have h3 : (η : ℝ) * dist (Φ.chart x).fst Φ.base ≤ η * Φ.radius :=
    mul_le_mul_of_nonneg_left (h1.trans hs.le) η.coe_nonneg
  refine h3.trans_lt ?_
  unfold height
  nlinarith [Φ.radius_pos]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- There are boxes whose boundary meets `∂A` in a null set. -/
private theorem exists_null_radius (hη : η < 1) [MeasurableSpace M] [BorelSpace M] (m : Measure M)
    (hm : m (frontier A) ≠ ⊤) :
    ∃ s ∈ Ioo 0 Φ.radius, m ((frontier A ∩ Φ.box s) \ Φ.openBox s) = 0 := by
  set S : Ioo 0 Φ.radius → Set M := fun s ↦ (frontier A ∩ Φ.box s) \ Φ.openBox s
  have : IsFiniteMeasure (m.restrict (frontier A)) := isFiniteMeasure_restrict.2 hm
  have hmeas : ∀ s, MeasurableSet (S s) := fun s ↦
    (isClosed_frontier.measurableSet.inter
      (Φ.isCompact_box hη (mem_Ioo.1 s.property).2).isClosed.measurableSet).diff
        (Φ.isOpen_openBox s).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro s t hst
    refine disjoint_left.2 fun x hxs hxt ↦ hst (Subtype.ext ?_)
    rw [← Φ.dist_fst_eq_of_mem_diff hη (mem_Ioo.1 s.property).2 hxs,
      ← Φ.dist_fst_eq_of_mem_diff hη (mem_Ioo.1 t.property).2 hxt]
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := m.restrict (frontier A))
    hmeas hdisj
  have : ∃ s, ¬ 0 < m.restrict (frontier A) (S s) := by
    by_contra h
    push Not at h
    have huniv : (univ : Set (Ioo 0 Φ.radius)).Countable := hcount.mono fun s _ ↦ h s
    have : Countable (Ioo 0 Φ.radius) := countable_univ_iff.1 huniv
    exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 Φ.radius_pos)
      (countable_coe_iff.1 this)
  obtain ⟨s, hs⟩ := this
  refine ⟨s, s.property, ?_⟩
  rw [not_lt, nonpos_iff_eq_zero, Measure.restrict_apply (hmeas s)] at hs
  rwa [inter_eq_left.2 fun x (hx : x ∈ S s) ↦ hx.1.1] at hs

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- In the chart, a point outside `A` at distance less than `ε` of a point `q` of `∂A`, both in the
cylinder, lies in a thin slab above the graph, over a neighbourhood of the projection of `q`. -/
private theorem dist_fst_lt_and_mem_slab {x q : M} (hx : x ∈ Φ.chart.source)
    (hx1 : dist (Φ.chart x).fst Φ.base < Φ.radius)
    (hx2 : dist (Φ.chart x).snd (Φ.graph Φ.base) < Φ.radius) (hq : q ∈ Φ.chart.source)
    (hq1 : dist (Φ.chart q).fst Φ.base < Φ.radius)
    (hq2 : dist (Φ.chart q).snd (Φ.graph Φ.base) < Φ.radius) (hxA : x ∉ A) (hqA : q ∈ frontier A)
    {ε : ℝ}
    (hxq : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      edist x q < ENNReal.ofReal ε) :
    dist (Φ.chart x).fst (Φ.chart q).fst < (1 + η) * ε ∧
      (Φ.chart x).snd - Φ.graph (Φ.chart x).fst ∈ Icc 0 ((1 + η) * ((1 + η) * ε)) := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  set ε' : ℝ := (1 + η) * ε
  have hd : dist (Φ.chart x) (Φ.chart q) < ε' := by
    rw [← edist_lt_ofReal]
    refine (Φ.lipschitz hx hq).trans_lt ?_
    rw [show ε' = (1 + η) * ε from rfl,
      ENNReal.ofReal_mul (by positivity), ← NNReal.coe_one, ← NNReal.coe_add,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.mul_lt_mul_right (by simp) ENNReal.coe_ne_top hxq
  have hfst : dist (Φ.chart x).fst (Φ.chart q).fst < ε' := by
    refine lt_of_le_of_lt ?_ hd
    rw [dist_eq_norm, dist_eq_norm, ← WithLp.sub_fst]
    exact WithLp.norm_fst_le _ _
  have hsnd : dist (Φ.chart x).snd (Φ.chart q).snd < ε' := by
    refine lt_of_le_of_lt ?_ hd
    rw [dist_eq_norm, dist_eq_norm, ← WithLp.sub_snd]
    exact WithLp.norm_snd_le _ _
  have hzq := Φ.eq_graph q hq hq1 hq2 hqA
  have hge : Φ.graph (Φ.chart x).fst ≤ (Φ.chart x).snd :=
    not_lt.1 fun h ↦ hxA ((Φ.mem_iff x hx hx1 hx2).2 h)
  have hle : (Φ.chart x).snd - Φ.graph (Φ.chart x).fst ≤ (1 + η) * ε' := by
    have h1 := Φ.lipschitz_graph.dist_le_mul (Φ.chart q).fst (Φ.chart x).fst
    rw [dist_comm (Φ.chart q).fst, Real.dist_eq] at h1
    have h2 : (η : ℝ) * dist (Φ.chart x).fst (Φ.chart q).fst ≤ η * ε' :=
      mul_le_mul_of_nonneg_left hfst.le η.coe_nonneg
    rw [Real.dist_eq, hzq] at hsnd
    have h3 := (abs_lt.1 hsnd).2
    have h4 := (le_abs_self _).trans (h1.trans h2)
    linarith
  exact ⟨hfst, sub_nonneg.2 hge, hle⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The points outside `A` close to a piece `K` of `∂A` in a box are, in the chart, in a thin slab
above the graph, over a neighbourhood of the projection of `K`. -/
private theorem subset_image_symm_slab (hη : η < 1) {s : ℝ} (hs : s < Φ.radius) {K : Set M}
    (hK : K ⊆ frontier A ∩ Φ.box s) :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    ∀ᶠ ε : ℝ in 𝓝[>] 0, {x | x ∉ A ∧ ∃ q ∈ K, edist x q < ENNReal.ofReal ε} ⊆
      Φ.chart.symm '' ({w | w.fst ∈ Metric.thickening ((1 + η) * ε)
          ((fun x ↦ (Φ.chart x).fst) '' K) ∧
        w.snd - Φ.graph w.fst ∈ Icc 0 ((1 + η) * ((1 + η) * ε))} ∩ Φ.chart.target) := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  set P := (fun x ↦ (Φ.chart x).fst) '' K
  set O := Φ.chart.source ∩ Φ.chart ⁻¹'
    {w | dist w.fst Φ.base < Φ.radius ∧ dist w.snd (Φ.graph Φ.base) < Φ.radius}
  have hOo : IsOpen O := by
    have h := continuous_dists Φ.base (Φ.graph Φ.base)
    exact Φ.chart.isOpen_inter_preimage
      ((isOpen_lt h.1 continuous_const).and (isOpen_lt h.2 continuous_const))
  have hbO : Φ.box s ⊆ O := fun x hx ↦ by
    obtain ⟨hxs, h1, h2⟩ := Φ.mem_box hη hs hx
    exact ⟨hxs, h1.trans_lt hs, h2.trans_lt (Φ.height_lt_radius hη)⟩
  obtain ⟨δ, hδ, hsub⟩ := (Φ.isCompact_box hη hs).exists_thickening_subset_open hOo hbO
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  rintro x ⟨hxA, q, hqK, hxq⟩
  have hqb := (hK hqK).2
  have hxO : x ∈ O := by
    refine hsub ((Metric.mem_thickening_iff_exists_edist_lt _ _).2 ⟨q, hqb, ?_⟩)
    exact hxq.trans_le (ENNReal.ofReal_le_ofReal hε.2.le)
  obtain ⟨hxs, hx1, hx2⟩ := hxO
  obtain ⟨hqs, hq1, hq2⟩ := hbO hqb
  obtain ⟨hfst, hslab⟩ :=
    Φ.dist_fst_lt_and_mem_slab hxs hx1 hx2 hqs hq1 hq2 hxA (hK hqK).1 hxq
  refine ⟨Φ.chart x, ⟨⟨?_, hslab⟩, Φ.chart.map_source hxs⟩, Φ.chart.left_inv hxs⟩
  exact Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hqK, hfst⟩

/-- **One piece.** The points outside `A` within distance `ε` of a compact piece `K` of `∂A` in a
box have volume at most `(1 + η)ⁿ⁺² ε |P_{(1+η)ε}|`, where `P` is the projection of `K` to the base.
-/
theorem eventually_volume_le [Nontrivial E] [MeasurableSpace M] [BorelSpace M] (hη : η < 1)
    {s : ℝ} (hs : s < Φ.radius) {K : Set M} (hK : K ⊆ frontier A ∩ Φ.box s) :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      riemannianVolume I M {x | x ∉ A ∧ ∃ q ∈ K, edist x q < ENNReal.ofReal ε}
        ≤ ENNReal.ofReal ε * (((1 + η : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E + 2) *
          volume (Metric.thickening ((1 + η) * ε) ((fun x ↦ (Φ.chart x).fst) '' K))) := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  set P := (fun x ↦ (Φ.chart x).fst) '' K
  filter_upwards [Φ.subset_image_symm_slab hη hs hK, self_mem_nhdsWithin] with ε hcover
    (hε : 0 < ε)
  set ε' : ℝ := (1 + η) * ε with hε'
  have : 0 < ε' := mul_pos (by positivity) hε
  set G : Set (WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ)) :=
    {w | w.fst ∈ Metric.thickening ε' P ∧ w.snd - Φ.graph w.fst ∈ Icc 0 ((1 + η) * ε')}
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hdim : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ))
      = finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_self]
    omega
  have hG : μHE[finrank ℝ E] G = ENNReal.ofReal ((1 + η) * ε') *
      volume (Metric.thickening ε' P) := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ))
    rw [hdim] at h
    rw [h]
    exact volume_slab_above_graph Φ.lipschitz_graph.continuous.measurable
      Metric.isOpen_thickening.measurableSet _
  have hconst : ENNReal.ofReal ((1 + η) * ε')
      = ENNReal.ofReal ε * ((1 + η : ℝ≥0) : ℝ≥0∞) ^ 2 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul hε.le, hε', NNReal.coe_add, NNReal.coe_one]
    congr 1
    ring
  rw [riemannianVolume_eq_euclideanHausdorffMeasure I M]
  refine (measure_mono hcover).trans ?_
  refine ((Φ.lipschitz_symm.mono inter_subset_right).euclideanHausdorffMeasure_image_le
    _).trans ?_
  refine (mul_le_mul_right (measure_mono inter_subset_left) _).trans_eq ?_
  rw [hG, hconst, pow_add]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The projection to the base of a compact piece is compact. -/
theorem isCompact_proj (hη : η < 1) {s : ℝ} (hs : s < Φ.radius) {K : Set M} (hKc : IsCompact K)
    (hK : K ⊆ frontier A ∩ Φ.box s) : IsCompact ((fun x ↦ (Φ.chart x).fst) '' K) := by
  refine hKc.image_of_continuousOn ?_
  refine (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp_continuousOn
    (Φ.chart.continuousOn.mono fun x hx ↦ ?_)
  exact (Φ.mem_box hη hs (hK hx).2).1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- The projection to the base of a piece `K` has measure at most `(1 + η)ⁿ⁻¹ ℋ(K)`. -/
theorem volume_proj_le [MeasurableSpace M] [BorelSpace M] (hη : η < 1) {s : ℝ} (hs : s < Φ.radius)
    {K : Set M} (hK : K ⊆ frontier A ∩ Φ.box s) :
    volume ((fun x ↦ (Φ.chart x).fst) '' K)
      ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1) * hypersurfaceMeasure I M K := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hfst : LipschitzWith 1
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ) ↦ w.fst) :=
    LipschitzWith.of_dist_le_mul fun v w ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← WithLp.sub_fst]
      exact WithLp.norm_fst_le _ _
  have h := hfst.comp_lipschitzOnWith (Φ.lipschitz.mono
    fun x hx ↦ (Φ.mem_box hη hs (hK hx).2).1)
  rw [one_mul] at h
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact h.euclideanHausdorffMeasure_image_le _

end GraphChart

omit [SecondCountableTopology M] in
/-- Every boundary point lies in an open box whose boundary meets `∂A` in a null set. -/
private theorem exists_box [MeasurableSpace M] [BorelSpace M] (hA : IsOpen A)
    (hsm : HasSmoothBoundary I A) (hη0 : 0 < η) (hη1 : η < 1) (m : Measure M)
    (htop : m (frontier A) ≠ ⊤) {p : M} (hp : p ∈ frontier A) :
    ∃ (Φ : GraphChart I A η) (s : ℝ), s ∈ Ioo 0 Φ.radius ∧ p ∈ Φ.openBox s ∧
      m ((frontier A ∩ Φ.box s) \ Φ.openBox s) = 0 := by
  obtain ⟨Φ, hps, hp1, hp2⟩ := exists_graphChart hA hsm hp hη0
  obtain ⟨s, hs, hs0⟩ := Φ.exists_null_radius hη1 m htop
  refine ⟨Φ, s, hs, ⟨hps, ?_, ?_⟩, hs0⟩
  · rw [hp1, dist_self]
    exact hs.1
  · rw [hp2, dist_self]
    exact Φ.height_pos

/-- **The pieces.** A compact smooth boundary of finite measure is covered by finitely many compact
pieces, each in a box of a graph chart, whose measures add up to at most the measure of `∂A`. -/
theorem exists_pieces [MeasurableSpace M] [BorelSpace M] (hA : IsOpen A)
    (hAc : IsCompact (closure A)) (hsm : HasSmoothBoundary I A) (hη0 : 0 < η) (hη1 : η < 1)
    (m : Measure M) (htop : m (frontier A) ≠ ⊤) :
    ∃ (k : ℕ) (Φ : Fin k → GraphChart I A η) (s : Fin k → ℝ) (K : Fin k → Set M),
      (∀ i, s i < (Φ i).radius) ∧ (∀ i, K i ⊆ frontier A ∩ (Φ i).box (s i)) ∧
      (∀ i, IsCompact (K i)) ∧ frontier A ⊆ ⋃ i, K i ∧ ∑ i, m (K i) ≤ m (frontier A) := by
  classical
  have hbox := fun p : frontier A ↦
    exists_box hA hsm hη0 hη1 m htop p.property
  choose Φ s hs hp hnull using hbox
  have hΓ : IsCompact (frontier A) :=
    hAc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hΓ.elim_finite_subcover (fun p ↦ (Φ p).openBox (s p))
    (fun p ↦ (Φ p).isOpen_openBox _) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hp _⟩
  set c : Fin t.card → frontier A := fun i ↦ (t.equivFin.symm i : frontier A) with hc
  set N : Fin t.card → Set M := fun i ↦ (Φ (c i)).openBox (s (c i)) with hN
  set K : Fin t.card → Set M := fun i ↦
    (frontier A ∩ (Φ (c i)).box (s (c i))) \ ⋃ j, ⋃ (_ : j < i), N j
  have hKsub : ∀ i, K i ⊆ frontier A ∩ (Φ (c i)).box (s (c i)) := fun i ↦ sdiff_subset
  have hKc : ∀ i, IsCompact (K i) := fun i ↦
    (hΓ.inter_right ((Φ (c i)).isCompact_box hη1 (hs (c i)).2).isClosed).diff
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (Φ (c j)).isOpen_openBox _)
  have hKcover : frontier A ⊆ ⋃ i, K i := by
    intro x hx
    obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.1 (ht hx)
    have hne : (Finset.univ.filter fun i ↦ x ∈ N i).Nonempty := by
      refine ⟨t.equivFin ⟨p, hpt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [hN, hc] using hxp
    set i := (Finset.univ.filter fun i ↦ x ∈ N i).min' hne
    have hxi : x ∈ N i := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine mem_iUnion.2 ⟨i, ⟨hx, (Φ (c i)).openBox_subset_box _ hxi⟩, fun h ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact hj.not_ge (Finset.min'_le (Finset.univ.filter fun k ↦ x ∈ N k) j (by simp [hxj]))
  have hKsum : ∑ i, m (K i) ≤ m (frontier A) := by
    have hd : ∀ i j, j < i → m (K i ∩ K j) = 0 := by
      intro i j hji
      refine measure_mono_null ?_ (hnull (c j))
      exact fun x hx ↦ ⟨hKsub j hx.2, fun h ↦ hx.1.2 (mem_iUnion₂.2 ⟨j, hji, h⟩)⟩
    have hdisj : Pairwise (Function.onFun (AEDisjoint m) K) := by
      intro i j hij
      rcases hij.lt_or_gt with h | h
      · exact (show AEDisjoint m (K j) (K i) from hd j i h).symm
      · exact hd i j h
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion₀ hdisj
      fun i ↦ (hKc i).isClosed.measurableSet.nullMeasurableSet]
    exact measure_mono (iUnion_subset fun i x hx ↦ (hKsub i hx).1)
  exact ⟨_, fun i ↦ Φ (c i), fun i ↦ s (c i), K, fun i ↦ (hs (c i)).2, hKsub, hKc, hKcover,
    hKsum⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] in
/-- A point outside an open set `A` which is `ε`-close to the closure of `A` is `ε`-close to the
boundary of `A`: a path of length `< ε` to the closure crosses the boundary. -/
theorem exists_mem_frontier_edist_lt (hA : IsOpen A) {x a : M} (hx : x ∉ A)
    (ha : a ∈ closure A) {ε : ℝ≥0∞} :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    edist x a < ε → ∃ q ∈ frontier A, edist x q < ε := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  intro hxa
  have hfr : ∀ q ∈ closure A, q ∉ A → q ∈ frontier A := fun q hq hqA ↦
    ⟨hq, fun h ↦ hqA (hA.interior_eq ▸ h)⟩
  by_cases hxc : x ∈ closure A
  · exact ⟨x, hfr x hxc hx, by rw [edist_self]; exact zero_le.trans_lt hxa⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt (I := I) hxa
  set T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' closure A
  have hTc : IsClosed T := hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_closure
  have hTne : T.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by rwa [mem_preimage, hγ1]⟩
  have hTb : BddBelow T := ⟨0, fun t ht ↦ ht.1.1⟩
  have ht₀ : sInf T ∈ T := hTc.csInf_mem hTne hTb
  set t₀ := sInf T
  have h0 : 0 < t₀ := by
    refine ht₀.1.1.lt_of_ne fun h ↦ hxc ?_
    have := ht₀.2
    rwa [mem_preimage, ← h, hγ0] at this
  have hnA : γ t₀ ∉ A := by
    intro h
    have h1 : γ ⁻¹' A ∈ 𝓝[Icc 0 1] t₀ :=
      (hγ.continuousOn t₀ ht₀.1).preimage_mem_nhdsWithin (hA.mem_nhds h)
    have h2 : 𝓝[Ioo 0 t₀] t₀ ≤ 𝓝[Icc 0 1] t₀ :=
      nhdsWithin_mono _ fun t ht ↦ ⟨ht.1.le, ht.2.le.trans ht₀.1.2⟩
    have : (𝓝[Ioo 0 t₀] t₀).NeBot := right_nhdsWithin_Ioo_neBot h0
    obtain ⟨t, htA, ht⟩ := Filter.nonempty_of_mem (inter_mem (h2 h1)
      (self_mem_nhdsWithin : Ioo 0 t₀ ∈ 𝓝[Ioo 0 t₀] t₀))
    exact ht.2.not_ge (csInf_le hTb ⟨⟨ht.1.le, ht.2.le.trans ht₀.1.2⟩, subset_closure htA⟩)
  refine ⟨γ t₀, hfr _ ht₀.2 hnA, lt_of_le_of_lt ?_ hlen⟩
  refine le_trans ?_ (Manifold.pathELength_mono (I := I) (γ := γ) le_rfl ht₀.1.2)
  exact Manifold.riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht₀.1.2)) hγ0 rfl h0.le

end AnalysisToolkit.RiemannianManifold.Minkowski
