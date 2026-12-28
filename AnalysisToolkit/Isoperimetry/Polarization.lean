/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Polarization and neighbourhoods of balls

Two-point symmetrization in a metric space `X` with a measure `m`. A reflection `σ` with a side
function `s` replaces a set `A` by `polarization σ s A`: each pair `{x, σ x}` that meets `A` in one
point only is represented by the point on the side `s ≥ 0`. This keeps the measure and does not
increase the measure of the `ε`-neighbourhoods. If any two points of `X` are exchanged by a
reflection, then among the sets of given measure the balls have the smallest neighbourhoods: this
is the isoperimetric inequality without a boundary measure. It applies to spheres, Euclidean spaces
and hyperbolic spaces.

## Main definitions

* `IsReflection m σ s`: an isometric involution `σ` that preserves `m`, with a continuous function
  `s` that changes its sign under `σ`; points on the same side are nearer than their mirror images.
* `polarization σ s A`: the polarization of the set `A` towards the side `s ≥ 0`.

## Main results

* `IsReflection.measure_polarization`: polarization keeps the measure.
* `IsReflection.thickening_polarization_subset`: the neighbourhood of the polarization lies in the
  polarization of the neighbourhood.
* `measure_thickening_ball_le`: balls have the smallest neighbourhoods.
* `inner_reflection_orthogonal_singleton`, `inner_reflection_orthogonal_singleton_le`: reflections
  in hyperplanes of an inner product space, to build `IsReflection`.
* `ball_add_subset_thickening_of_segments`: to compare the neighbourhoods of a ball with larger
  balls in a given space.

## Proof of the main result

Let `A` be compact. Among the compact sets in a large ball with measure at least `m A` and with an
`ε`-neighbourhood not larger than that of `A`, one maximizes the integral of a weight that decreases
with the distance to the centre. A maximizer contains the ball up to a null set: otherwise some
polarization would increase that integral. Here the density theorem is not needed: all balls of the
same radius have the same measure, and a set of positive measure fills more than half of some small
balls centred at its points, by Fubini's theorem. A bounded set has the neighbourhoods of its
closure, and the neighbourhoods of an unbounded set have infinite measure.

**Provenance.** `Isoperimetric/Polarization.lean` of MR4929479 (same author, Apache-2.0). Changes:
the file uses Mathlib only, `IsReflection.isCompact_polarization` is public, the main theorem is for
all sets and asks nothing of the measure besides the reflections, docstrings.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisToolkit.Isoperimetry

/-! ### Tools for the examples -/

/-- The reflection in the hyperplane orthogonal to `e` changes the sign of the product with `e`. -/
theorem inner_reflection_orthogonal_singleton {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e x : F) :
    inner ℝ ((ℝ ∙ e)ᗮ.reflection x) e = -inner ℝ x e := by
  have h := (ℝ ∙ e)ᗮ.reflection.inner_map_map x e
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right] at h
  linarith

/-- If `z` and `w` are on the same side of the hyperplane orthogonal to `e`, then `z` has a smaller
product with the mirror image of `w` than with `w`. -/
theorem inner_reflection_orthogonal_singleton_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {e z w : F} (hz : 0 ≤ inner ℝ z e) (hw : 0 ≤ inner ℝ w e) :
    inner ℝ z ((ℝ ∙ e)ᗮ.reflection w) ≤ inner ℝ z w := by
  have hRw : (ℝ ∙ e)ᗮ.reflection w = w - (2 * inner ℝ e w / ‖e‖ ^ 2) • e := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      RCLike.ofReal_real_eq_id, id_eq, neg_sub]
    module
  rw [hRw, inner_sub_right, real_inner_smul_right, real_inner_comm w e]
  have : 0 ≤ 2 * inner ℝ w e / ‖e‖ ^ 2 * inner ℝ z e := by positivity
  linarith

/-- If every point `x` of the ball of radius `r + ε` is joined to the centre by points at all
intermediate distances, then this ball lies in the `ε`-neighbourhood of the ball of radius `r`. -/
theorem ball_add_subset_thickening_of_segments {X : Type*} [PseudoMetricSpace X] {o : X} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (h : ∀ x ∈ Metric.ball o (r + ε), ∀ t ∈ Icc 0 (dist o x),
      ∃ y, dist o y ≤ t ∧ dist y x ≤ dist o x - t) :
    Metric.ball o (r + ε) ⊆ Metric.thickening ε (Metric.ball o r) := by
  intro x hx
  have hxo : dist o x < r + ε := Metric.mem_ball'.1 hx
  have hrε : 0 < r + ε := add_pos hr hε
  set d := dist o x
  have hd0 : 0 ≤ d := dist_nonneg
  set t := d * r / (r + ε) with ht
  have ht0 : 0 ≤ t := by positivity
  have htr : t < r := by
    rw [ht, div_lt_iff₀ hrε, mul_comm r]
    exact mul_lt_mul_of_pos_right hxo hr
  have htd : t ≤ d := by
    rw [ht, div_le_iff₀ hrε]
    exact mul_le_mul_of_nonneg_left (by linarith) hd0
  have hdt : d - t < ε := by
    have h1 : d - t = d * ε / (r + ε) := by
      rw [ht]
      field_simp
      ring
    rw [h1, div_lt_iff₀ hrε, mul_comm ε]
    exact mul_lt_mul_of_pos_right hxo hε
  obtain ⟨y, hoy, hyx⟩ := h x hx t ⟨ht0, htd⟩
  refine Metric.mem_thickening_iff.2 ⟨y, Metric.mem_ball'.2 (hoy.trans_lt htr), ?_⟩
  rw [dist_comm]
  exact hyx.trans_lt hdt

/-! ### Reflections and polarization -/

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}

/-- `σ` is a reflection of `X` that preserves the measure `m`, and `s` is a function that is
positive on one side of its mirror and negative on the other. Two points on the same side are nearer
to each other than to their mirror images. -/
structure IsReflection (m : Measure X) (σ : X → X) (s : X → ℝ) : Prop where
  /-- `σ` preserves distances. -/
  isometry : Isometry σ
  /-- `σ` is its own inverse. -/
  involutive : Function.Involutive σ
  /-- `σ` preserves the measure. -/
  measurePreserving : MeasurePreserving σ m m
  /-- The side function is continuous. -/
  continuous : Continuous s
  /-- `σ` exchanges the two sides of the mirror. -/
  apply_reflection : ∀ x, s (σ x) = -s x
  /-- Two points on the same side are nearer to each other than to their mirror images. -/
  dist_le : ∀ x y, 0 ≤ s x → 0 ≤ s y → dist x y ≤ dist x (σ y)

/-- The polarization (two-point symmetrization) of the set `A` for the reflection `σ` with side
function `s`: the points `x` with `x` and `σ x` in `A`, and those with `0 ≤ s x` and `x` or `σ x` in
`A`. -/
def polarization (σ : X → X) (s : X → ℝ) (A : Set X) : Set X :=
  (A ∩ σ ⁻¹' A) ∪ ({x | 0 ≤ s x} ∩ (A ∪ σ ⁻¹' A))

omit [BorelSpace X] in
/-- A reflection fixes the points of its mirror. -/
theorem IsReflection.apply_eq_self {σ : X → X} {s : X → ℝ} (h : IsReflection m σ s) {x : X}
    (hx : s x = 0) : σ x = x := by
  have h1 := h.dist_le x (σ x) hx.ge (by rw [h.apply_reflection, hx, neg_zero])
  rw [h.involutive x, dist_self, dist_le_zero] at h1
  exact h1.symm

/-- The measure of a set is the sum of its measures on the two sides of a mirror and on it. -/
private theorem measure_split {s : X → ℝ} (hs : Continuous s) (B : Set X) :
    m B = m (B ∩ {x | 0 < s x}) + m (B ∩ {x | s x < 0}) + m (B ∩ {x | s x = 0}) := by
  have hP : MeasurableSet {x | 0 < s x} := (isOpen_lt continuous_const hs).measurableSet
  have hN : MeasurableSet {x | s x < 0} := (isOpen_lt hs continuous_const).measurableSet
  have h1 : (B \ {x | 0 < s x}) ∩ {x | s x < 0} = B ∩ {x | s x < 0} := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦
      ⟨⟨hx.1, fun h : 0 < s x ↦ not_lt_of_gt h (show s x < 0 from hx.2)⟩, hx.2⟩⟩
  have h2 : (B \ {x | 0 < s x}) \ {x | s x < 0} = B ∩ {x | s x = 0} := by
    ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_inter_iff, not_lt, and_assoc]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
  rw [← measure_inter_add_sdiff B hP, ← measure_inter_add_sdiff (B \ {x | 0 < s x}) hN, h1, h2,
    add_assoc]

/-- Polarization preserves the measure. -/
theorem IsReflection.measure_polarization {σ : X → X} {s : X → ℝ} (h : IsReflection m σ s)
    {A : Set X} (hA : MeasurableSet A) : m (polarization σ s A) = m A := by
  have hσ : Measurable σ := h.isometry.continuous.measurable
  have hσA : MeasurableSet (σ ⁻¹' A) := hσ hA
  have hP : MeasurableSet {x | 0 < s x} := (isOpen_lt continuous_const h.continuous).measurableSet
  have hN : MeasurableSet {x | s x < 0} := (isOpen_lt h.continuous continuous_const).measurableSet
  have hZ : polarization σ s A ∩ {x | s x = 0} = A ∩ {x | s x = 0} := by
    ext x
    refine and_congr_left fun (hx : s x = 0) ↦ ?_
    simp [polarization, h.apply_eq_self hx, hx]
  have hpos : polarization σ s A ∩ {x | 0 < s x} = (A ∪ σ ⁻¹' A) ∩ {x | 0 < s x} := by
    ext x
    refine and_congr_left fun (hx : 0 < s x) ↦ ?_
    simp only [polarization, mem_union, mem_inter_iff, mem_ofPred_eq, hx.le, true_and]
    tauto
  have hneg : polarization σ s A ∩ {x | s x < 0} = (A ∩ σ ⁻¹' A) ∩ {x | s x < 0} := by
    ext x
    refine and_congr_left fun (hx : s x < 0) ↦ ?_
    simp [polarization, not_le.2 hx]
  have hswap : ∀ B : Set X, MeasurableSet B →
      m (σ ⁻¹' B ∩ {x | 0 < s x}) = m (B ∩ {x | s x < 0}) := by
    intro B hB
    have : σ ⁻¹' B ∩ {x | 0 < s x} = σ ⁻¹' (B ∩ {x | s x < 0}) := by
      ext x
      simp [h.apply_reflection]
    rw [this, h.measurePreserving.measure_preimage (hB.inter hN).nullMeasurableSet]
  have hinter : m ((A ∩ σ ⁻¹' A) ∩ {x | s x < 0}) = m ((A ∩ σ ⁻¹' A) ∩ {x | 0 < s x}) := by
    rw [← hswap _ (hA.inter hσA)]
    congr 2
    ext x
    simp [h.involutive x, and_comm]
  rw [measure_split h.continuous (polarization σ s A), measure_split h.continuous A, hZ, hpos,
    hneg, hinter, ← hswap A hA, union_inter_distrib_right,
    inter_inter_distrib_right A (σ ⁻¹' A), measure_union_add_inter _ (hσA.inter hP)]

omit [BorelSpace X] in
/-- The `ε`-neighbourhood of the polarization is contained in the polarization of the
`ε`-neighbourhood. -/
theorem IsReflection.thickening_polarization_subset {σ : X → X} {s : X → ℝ}
    (h : IsReflection m σ s) (A : Set X) (ε : ℝ) :
    Metric.thickening ε (polarization σ s A) ⊆ polarization σ s (Metric.thickening ε A) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.1 hx
  have hmem : ∀ z b : X, b ∈ A → dist z b < ε → z ∈ Metric.thickening ε A :=
    fun z b hb hz ↦ Metric.mem_thickening_iff.2 ⟨b, hb, hz⟩
  have hσσ : ∀ y z, dist (σ y) (σ z) = dist y z := h.isometry.dist_eq
  have hσl : ∀ y z, dist (σ y) z = dist y (σ z) := fun y z ↦ by
    rw [← hσσ (σ y) z, h.involutive y]
  by_cases haa : a ∈ A ∧ σ a ∈ A
  · exact Or.inl ⟨hmem x a haa.1 hxa, hmem (σ x) (σ a) haa.2 (by rwa [hσσ])⟩
  have ha' : 0 ≤ s a ∧ (a ∈ A ∨ σ a ∈ A) := by
    rcases ha with ha | ha
    · exact absurd ha haa
    · exact ha
  by_cases hsx : 0 ≤ s x
  · refine Or.inr ⟨hsx, ?_⟩
    rcases ha'.2 with h1 | h1
    · exact Or.inl (hmem x a h1 hxa)
    · exact Or.inr (hmem (σ x) (σ a) h1 (by rwa [hσσ]))
  have hsσ : 0 ≤ s (σ x) := by rw [h.apply_reflection]; linarith
  have h1 : dist (σ x) a < ε := by
    refine (h.dist_le (σ x) a hsσ ha'.1).trans_lt ?_
    rwa [hσσ]
  have h2 : dist x (σ a) < ε := by rwa [← hσl]
  rcases ha'.2 with h3 | h3
  · exact Or.inl ⟨hmem x a h3 hxa, hmem (σ x) a h3 h1⟩
  · exact Or.inl ⟨hmem x (σ a) h3 h2, hmem (σ x) (σ a) h3 (by rwa [hσσ])⟩

omit [BorelSpace X] in
/-- The polarization of a compact set is compact. -/
theorem IsReflection.isCompact_polarization {σ : X → X} {s : X → ℝ}
    (h : IsReflection m σ s) {C : Set X} (hC : IsCompact C) : IsCompact (polarization σ s C) := by
  have hσ : σ ⁻¹' C = σ '' C := (congrFun h.involutive.image_eq_preimage_symm C).symm
  have h1 : IsCompact (σ ⁻¹' C) := hσ ▸ hC.image h.isometry.continuous
  exact (hC.inter_right (hC.isClosed.preimage h.isometry.continuous)).union
    ((hC.union h1).inter_left (isClosed_le continuous_const h.continuous))

/-- A measure that is finite on compact sets is upper semicontinuous for the Hausdorff distance. -/
private theorem upperSemicontinuous_measure [ProperSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] :
    UpperSemicontinuous fun C : TopologicalSpace.NonemptyCompacts X ↦ μ C := by
  intro C c hc
  have h1 := tendsto_measure_cthickening_of_isCompact (μ := μ) C.isCompact
  obtain ⟨δ, hδc, hδ⟩ := (((h1.mono_left nhdsWithin_le_nhds).eventually_lt_const hc).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  filter_upwards [Metric.ball_mem_nhds C hδ] with C' hC'
  refine (measure_mono fun x hx ↦ ?_).trans_lt hδc
  rw [Metric.mem_ball, TopologicalSpace.NonemptyCompacts.dist_eq] at hC'
  obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hC'
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded C'.nonempty C.nonempty
      C'.isCompact.isBounded C.isCompact.isBounded)
  exact Metric.mem_cthickening_of_dist_le x y δ _ hy hxy.le

omit [BorelSpace X] in
/-- The measure of the `ε`-neighbourhood is lower semicontinuous for the Hausdorff distance. -/
private theorem lowerSemicontinuous_measure_thickening (ε : ℝ) :
    LowerSemicontinuous fun C : TopologicalSpace.NonemptyCompacts X ↦
      m (Metric.thickening ε (C : Set X)) := by
  intro C c hc
  have hU : Metric.thickening ε (C : Set X) = ⋃ δ : Iio ε, Metric.thickening (δ : ℝ) C := by
    refine subset_antisymm (fun x hx ↦ ?_)
      (iUnion_subset fun δ ↦ Metric.thickening_mono (le_of_lt δ.property) _)
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
    obtain ⟨δ, h1, h2⟩ := exists_between hxy
    exact mem_iUnion.2 ⟨⟨δ, h2⟩, Metric.mem_thickening_iff.2 ⟨y, hy, h1⟩⟩
  have hmono : Monotone fun δ : Iio ε ↦ Metric.thickening (δ : ℝ) (C : Set X) :=
    fun a b hab ↦ Metric.thickening_mono (show (a : ℝ) ≤ b from hab) _
  simp only [hU, hmono.measure_iUnion, lt_iSup_iff] at hc
  obtain ⟨⟨δ, hδ : δ < ε⟩, hcδ⟩ := hc
  filter_upwards [Metric.ball_mem_nhds C (sub_pos.2 hδ)] with C' hC'
  have hsub : (C : Set X) ⊆ Metric.thickening (ε - δ) C' := by
    intro x hx
    rw [Metric.mem_ball', TopologicalSpace.NonemptyCompacts.dist_eq] at hC'
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hC'
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty C'.nonempty
        C.isCompact.isBounded C'.isCompact.isBounded)
    exact Metric.mem_thickening_iff.2 ⟨y, hy, hxy⟩
  refine hcδ.trans_le (measure_mono ?_)
  refine (Metric.thickening_subset_of_subset δ hsub).trans ?_
  exact (Metric.thickening_thickening_subset _ _ _).trans_eq (by rw [add_sub_cancel])

omit [BorelSpace X] in
/-- What a polarization adds to a set: the points of the side `s > 0` whose mirror image only is in
the set. -/
private theorem IsReflection.polarization_sdiff {σ : X → X} {s : X → ℝ} (h : IsReflection m σ s)
    (C : Set X) : polarization σ s C \ C = {x | 0 < s x} ∩ (σ ⁻¹' C \ C) := by
  ext x
  constructor
  · rintro ⟨hx, hxC⟩
    rcases hx with hx | ⟨hs, hx | hx⟩
    · exact absurd hx.1 hxC
    · exact absurd hx hxC
    have hpos : 0 < s x := lt_of_le_of_ne hs fun h0 ↦ hxC (by
      rwa [mem_preimage, h.apply_eq_self h0.symm] at hx)
    exact ⟨hpos, hx, hxC⟩
  · exact fun hx ↦ ⟨Or.inr ⟨le_of_lt (show 0 < s x from hx.1), Or.inr hx.2.1⟩, hx.2.2⟩

omit [BorelSpace X] in
/-- What a polarization removes from a set: the mirror images of the points that it adds. -/
private theorem IsReflection.sdiff_polarization {σ : X → X} {s : X → ℝ} (h : IsReflection m σ s)
    (C : Set X) : C \ polarization σ s C = σ ⁻¹' ({x | 0 < s x} ∩ (σ ⁻¹' C \ C)) := by
  ext x
  simp only [polarization, Set.mem_sdiff, mem_union, mem_inter_iff, mem_preimage,
    mem_ofPred_eq, h.apply_reflection, h.involutive x, neg_pos]
  constructor
  · rintro ⟨hxC, hx⟩
    have hσx : σ x ∉ C := fun hσx ↦ hx (Or.inl ⟨hxC, hσx⟩)
    exact ⟨not_le.1 fun hs ↦ hx (Or.inr ⟨hs, Or.inl hxC⟩), hxC, hσx⟩
  · rintro ⟨hs, hxC, hσx⟩
    exact ⟨hxC, fun hx ↦ hx.elim (fun hx ↦ hσx hx.2) fun hx ↦ not_le.2 hs hx.1⟩

/-- A polarization towards `o` increases the integral of a function that decreases with the
distance to `o`, strictly if it moves a set of positive measure strictly nearer to `o`. -/
private theorem IsReflection.setLIntegral_lt_polarization {σ : X → X} {s : X → ℝ}
    (h : IsReflection m σ s) {C E : Set X} (hC : MeasurableSet C) {w : X → ℝ≥0∞}
    (hw : Measurable w) (hfin : ∫⁻ x in C, w x ∂m ≠ ⊤)
    (hfin' : ∫⁻ x in polarization σ s C, w x ∂m ≠ ⊤)
    (hle : ∀ x, x ∉ C → σ x ∈ C → 0 < s x → w (σ x) ≤ w x) (hE : MeasurableSet E)
    (hE0 : m E ≠ 0) (hEC : ∀ x ∈ E, x ∉ C ∧ σ x ∈ C ∧ 0 < s x ∧ w (σ x) < w x) :
    ∫⁻ x in C, w x ∂m < ∫⁻ x in polarization σ s C, w x ∂m := by
  have hσ : Measurable σ := h.isometry.continuous.measurable
  set D : Set X := {x | 0 < s x} ∩ (σ ⁻¹' C \ C)
  have hDm : MeasurableSet D :=
    (isOpen_lt continuous_const h.continuous).measurableSet.inter ((hσ hC).diff hC)
  have hPm : MeasurableSet (polarization σ s C) :=
    (hC.inter (hσ hC)).union
      ((isClosed_le continuous_const h.continuous).measurableSet.inter (hC.union (hσ hC)))
  have hadd : polarization σ s C \ C = D := h.polarization_sdiff C
  have hrem : C \ polarization σ s C = σ ⁻¹' D := h.sdiff_polarization C
  have hswap : ∫⁻ x in σ ⁻¹' D, w x ∂m = ∫⁻ x in D, w (σ x) ∂m := by
    have := h.measurePreserving.setLIntegral_comp_preimage hDm (hw.comp hσ)
    simpa only [Function.comp_apply, h.involutive _] using this
  have hED : E ⊆ D := fun x hx ↦ ⟨(hEC x hx).2.2.1, (hEC x hx).2.1, (hEC x hx).1⟩
  have hDfin : ∫⁻ x in D, w x ∂m ≠ ⊤ :=
    ne_top_of_le_ne_top hfin' (lintegral_mono_set (hadd ▸ sdiff_subset))
  have hlt : ∫⁻ x in D, w (σ x) ∂m < ∫⁻ x in D, w x ∂m := by
    have hleD : ∀ x ∈ D, w (σ x) ≤ w x := fun x hx ↦ hle x hx.2.2 hx.2.1 hx.1
    rw [← lintegral_inter_add_sdiff (fun x ↦ w (σ x)) D hE,
      ← lintegral_inter_add_sdiff w D hE, inter_eq_self_of_subset_right hED]
    refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ ?_
    · refine ne_top_of_le_ne_top hDfin ((setLIntegral_mono hw fun x hx ↦ ?_).trans
        (lintegral_mono_set sdiff_subset))
      exact hleD x hx.1
    · refine setLIntegral_strict_mono hE hE0 hw ?_ (ae_of_all _ fun x hx ↦ (hEC x hx).2.2.2)
      exact ne_top_of_le_ne_top hDfin ((setLIntegral_mono hw fun x hx ↦ hleD x (hED hx)).trans
        (lintegral_mono_set hED))
    · exact setLIntegral_mono hw fun x hx ↦ hleD x hx.1
  have h1 := lintegral_inter_add_sdiff (μ := m) w C hPm
  have h2 := lintegral_inter_add_sdiff (μ := m) w (polarization σ s C) hC
  rw [hrem, hswap] at h1
  rw [hadd, inter_comm] at h2
  rw [← h1, ← h2]
  exact ENNReal.add_lt_add_left
    (ne_top_of_le_ne_top hfin (lintegral_mono_set inter_subset_left)) hlt

omit [BorelSpace X] in
/-- A reflection with the sides exchanged. -/
private theorem IsReflection.neg {σ : X → X} {s : X → ℝ} (h : IsReflection m σ s) :
    IsReflection m σ fun x ↦ -s x where
  isometry := h.isometry
  involutive := h.involutive
  measurePreserving := h.measurePreserving
  continuous := h.continuous.neg
  apply_reflection x := by rw [h.apply_reflection]
  dist_le x y hx hy := by
    have h1 := h.dist_le (σ x) (σ y) (by rwa [h.apply_reflection]) (by rwa [h.apply_reflection])
    rwa [h.isometry.dist_eq, h.isometry.dist_eq] at h1

/-- If any two points are exchanged by a reflection, the balls of the same radius have the same
measure. -/
private theorem measure_ball_eq_of_reflections
    (hrefl : ∀ x y : X, x ≠ y → ∃ σ s, IsReflection m σ s ∧ σ x = y) (x y : X) (r : ℝ) :
    m (Metric.ball x r) = m (Metric.ball y r) := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  obtain ⟨σ, s, h, rfl⟩ := hrefl x y hxy
  have hpre : σ ⁻¹' Metric.ball (σ x) r = Metric.ball x r := by
    ext z
    simp [h.isometry.dist_eq]
  rw [← hpre, h.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]

/-- The pairs of points of `K` and `L` at distance less than `δ`, counted from either side. -/
private theorem setLIntegral_measure_ball_inter_comm [ProperSpace X]
    [IsFiniteMeasureOnCompacts m] {K L : Set X} (δ : ℝ) :
    ∫⁻ x in K, m (Metric.ball x δ ∩ L) ∂m = ∫⁻ y in L, m (Metric.ball y δ ∩ K) ∂m := by
  have hT : MeasurableSet {p : X × X | dist p.1 p.2 < δ} :=
    measurableSet_lt measurable_dist measurable_const
  have h1 := Measure.prod_apply (μ := m.restrict K) (ν := m.restrict L) hT
  have h2 := Measure.prod_apply_symm (μ := m.restrict K) (ν := m.restrict L) hT
  have e1 (x : X) : Prod.mk x ⁻¹' {p : X × X | dist p.1 p.2 < δ} = Metric.ball x δ := by
    ext y
    simp [dist_comm]
  have e2 (y : X) : (fun x ↦ (x, y)) ⁻¹' {p : X × X | dist p.1 p.2 < δ} = Metric.ball y δ := rfl
  simp only [e1, e2, Measure.restrict_apply measurableSet_ball] at h1 h2
  exact h1.symm.trans h2

/-- **Density step.** If the balls of the same radius have the same measure, a set of positive
finite measure fills more than half of a ball of radius `δ` centred at one of its points, for every
small `δ > 0`. -/
private theorem eventually_exists_half_lt_measure_inter [ProperSpace X]
    [IsFiniteMeasureOnCompacts m]
    (hball : ∀ (x y : X) (r : ℝ), m (Metric.ball x r) = m (Metric.ball y r)) {S : Set X}
    (hS : MeasurableSet S) (h0 : m S ≠ 0) (hfin : m S ≠ ⊤) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ S, m (Metric.ball x δ) / 2 < m (S ∩ Metric.ball x δ) := by
  obtain ⟨K, hKS, hK, hK0⟩ := hS.exists_lt_isCompact_of_ne_top hfin (pos_iff_ne_zero.2 h0)
  have hKt : m K ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨U, hKU, hU, hUK⟩ := K.exists_isOpen_lt_add hKt (ENNReal.half_pos hK0.ne').ne'
  obtain ⟨δ₀, hδ₀, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  by_contra hcon
  push Not at hcon
  obtain ⟨o, -⟩ := nonempty_of_measure_ne_zero hK0.ne'
  set v := m (Metric.ball o δ)
  have hvt : v ≠ ⊤ := measure_ball_lt_top.ne
  have hv0 : v ≠ 0 := fun hv ↦ hK0.ne' <| hK.measure_zero_of_nhdsWithin fun x _ ↦
    ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ.1), (hball x o δ).trans hv⟩
  have hle : v * m K ≤ v / 2 * m K + v * m (U \ K) :=
    calc v * m K = ∫⁻ x in K, m (Metric.ball x δ) ∂m := by
          rw [setLIntegral_congr_fun hK.measurableSet fun x _ ↦ hball x o δ, setLIntegral_const]
      _ ≤ ∫⁻ x in K, (v / 2 + m (Metric.ball x δ ∩ (U \ K))) ∂m := by
          refine setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_
          have hxU : Metric.ball x δ ⊆ U :=
            ((Metric.ball_subset_ball hδ.2.le).trans
              (Metric.ball_subset_thickening hx _)).trans hsub
          refine (measure_mono (t := S ∩ Metric.ball x δ ∪ Metric.ball x δ ∩ (U \ K))
            fun y hy ↦ ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
          · by_cases hyK : y ∈ K
            exacts [Or.inl ⟨hKS hyK, hy⟩, Or.inr ⟨hy, hxU hy, hyK⟩]
          · exact (hcon x (hKS hx)).trans_eq (by rw [hball x o δ])
      _ = v / 2 * m K + ∫⁻ y in U \ K, m (Metric.ball y δ ∩ K) ∂m := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            setLIntegral_measure_ball_inter_comm]
      _ ≤ v / 2 * m K + v * m (U \ K) := by
          refine add_le_add le_rfl ((lintegral_mono fun y ↦ ?_).trans_eq (setLIntegral_const _ _))
          exact (measure_mono inter_subset_left).trans_eq (hball y o δ)
  have hUK' : m (U \ K) < m K / 2 := by
    rw [measure_sdiff hKU hK.measurableSet.nullMeasurableSet hKt]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hKU) (by rwa [add_comm])
  have hhalf : v / 2 * m K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.div_ne_top hvt two_ne_zero) hKt
  refine hle.not_gt ?_
  calc v / 2 * m K + v * m (U \ K) < v / 2 * m K + v * (m K / 2) :=
        ENNReal.add_lt_add_left hhalf (ENNReal.mul_lt_mul_right hv0 hvt hUK')
    _ = v * m K := by
        rw [← mul_div_assoc, ← ENNReal.mul_div_right_comm, ENNReal.add_halves]

/-- If a set of measure at least `m B` misses a part of `B` of positive measure, then it has a part
of positive measure outside `B`. -/
private theorem measure_sdiff_ne_zero_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C) (hBfin : μ B ≠ ⊤) (hle : μ B ≤ μ C)
    (h0 : μ (B \ C) ≠ 0) : μ (C \ B) ≠ 0 := by
  intro hCB
  have h1 := measure_inter_add_sdiff (μ := μ) C hB
  rw [hCB, add_zero, inter_comm] at h1
  have h2 := measure_inter_add_sdiff (μ := μ) B hC
  rw [← h1] at hle
  refine h0 (nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left
    (ne_top_of_le_ne_top hBfin (measure_mono (inter_subset_left (t := C)))) ?_))
  rw [h2, add_zero]
  exact hle

/-- **The step that increases the integral.** If a compact set `C` of measure at least
`m (ball o r)` misses a part of the ball of positive measure, then some reflection towards `o` moves
a set of positive measure of `C` from outside the ball to a part of the ball outside `C`. -/
private theorem exists_reflection_density [ProperSpace X] [IsFiniteMeasureOnCompacts m]
    (hrefl : ∀ x y : X, x ≠ y → ∃ σ s, IsReflection m σ s ∧ σ x = y) {C : Set X}
    (hC : IsCompact C) {o : X} {r : ℝ} (hr : m (Metric.ball o r) ≤ m C)
    (h0 : m (Metric.ball o r \ C) ≠ 0) :
    ∃ σ s E, IsReflection m σ s ∧ 0 ≤ s o ∧ MeasurableSet E ∧ m E ≠ 0 ∧
      ∀ z ∈ E, z ∉ C ∧ σ z ∈ C ∧ 0 < s z ∧ dist o z < r ∧ r ≤ dist o (σ z) := by
  set B := Metric.ball o r
  have hBm : MeasurableSet B := measurableSet_ball
  have hBfin : m B ≠ ⊤ := measure_ball_lt_top.ne
  have h0' : m (C \ B) ≠ 0 := measure_sdiff_ne_zero_of_le hBm hC.measurableSet hBfin hr h0
  have hball := measure_ball_eq_of_reflections hrefl
  obtain ⟨δ, ⟨x, hx, h1⟩, y, hy, h2⟩ := ((eventually_exists_half_lt_measure_inter hball
    (hBm.diff hC.measurableSet) h0 (measure_ne_top_of_subset sdiff_subset hBfin)).and
    (eventually_exists_half_lt_measure_inter hball (hC.measurableSet.diff hBm) h0'
      (measure_ne_top_of_subset sdiff_subset hC.measure_lt_top.ne))).exists
  have hxy : x ≠ y := fun e ↦ hx.2 (e ▸ hy.1)
  obtain ⟨σ, s, h, hσx, hso⟩ : ∃ σ s, IsReflection m σ s ∧ σ x = y ∧ 0 ≤ s o := by
    obtain ⟨σ, s, h, hσx⟩ := hrefl x y hxy
    rcases le_total 0 (s o) with hs | hs
    exacts [⟨σ, s, h, hσx, hs⟩, ⟨σ, _, h.neg, hσx, neg_nonneg.2 hs⟩]
  have hpre : σ ⁻¹' Metric.ball y δ = Metric.ball x δ := by
    rw [← hσx]
    ext z
    simp [h.isometry.dist_eq]
  set P := (B \ C) ∩ Metric.ball x δ
  set Q := σ ⁻¹' ((C \ B) ∩ Metric.ball y δ)
  have hPm : MeasurableSet P := (hBm.diff hC.measurableSet).inter measurableSet_ball
  have hQm : MeasurableSet Q := h.isometry.continuous.measurable
    ((hC.measurableSet.diff hBm).inter measurableSet_ball)
  have hmQ : m Q = m ((C \ B) ∩ Metric.ball y δ) :=
    h.measurePreserving.measure_preimage
      ((hC.measurableSet.diff hBm).inter measurableSet_ball).nullMeasurableSet
  have hQsub : Q ⊆ Metric.ball x δ := hpre ▸ preimage_mono inter_subset_right
  have hPQ : m (P ∩ Q) ≠ 0 := by
    intro hPQ
    rw [hball y x δ, ← hmQ] at h2
    have h3 := ENNReal.add_lt_add h1 h2
    rw [ENNReal.add_halves, ← measure_union_add_inter P hQm, hPQ, add_zero] at h3
    exact h3.not_ge (measure_mono (union_subset inter_subset_right hQsub))
  refine ⟨σ, s, P ∩ Q, h, hso, hPm.inter hQm, hPQ, fun z hz ↦ ?_⟩
  have hz1 : dist o z < r := Metric.mem_ball'.1 hz.1.1.1
  have hz2 : r ≤ dist o (σ z) := not_lt.1 fun h ↦ hz.2.1.2 (Metric.mem_ball'.2 h)
  refine ⟨hz.1.1.2, hz.2.1.1, ?_, hz1, hz2⟩
  by_contra hsz
  have h3 := h.dist_le o (σ z) hso (by rw [h.apply_reflection]; linarith)
  rw [h.involutive] at h3
  exact ((hz1.trans_le hz2).trans_le h3).false

omit [BorelSpace X] in
/-- A polarization towards a point `o` of the side `s ≥ 0` does not leave a ball centred at `o`. -/
private theorem IsReflection.polarization_subset_closedBall {σ : X → X} {s : X → ℝ}
    (h : IsReflection m σ s) {C : Set X} {o : X} {R : ℝ} (ho : 0 ≤ s o)
    (hC : C ⊆ Metric.closedBall o R) : polarization σ s C ⊆ Metric.closedBall o R := by
  rintro x (hx | ⟨hsx, hx | hx⟩)
  · exact hC hx.1
  · exact hC hx
  · exact Metric.mem_closedBall'.2
      ((h.dist_le o x ho hsx).trans (Metric.mem_closedBall'.1 (hC hx)))

/-- **Existence of a maximizer.** Among the compact subsets of `K` with measure at least `m A` and
with an `ε`-neighbourhood not larger than that of `A`, one maximizes the integral of `w`. -/
private theorem exists_isMaxOn_setLIntegral [ProperSpace X] [IsFiniteMeasureOnCompacts m]
    {A K : Set X} (hA : IsCompact A) (hA0 : m A ≠ 0) (hK : IsCompact K) (hAK : A ⊆ K)
    {w : X → ℝ≥0∞} (hw : ∫⁻ x in K, w x ∂m ≠ ⊤) (ε : ℝ) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ K ∧ m A ≤ m C ∧
      m (Metric.thickening ε C) ≤ m (Metric.thickening ε A) ∧
      ∀ P : Set X, IsCompact P → P ⊆ K → m A ≤ m P →
        m (Metric.thickening ε P) ≤ m (Metric.thickening ε A) →
        ∫⁻ x in P, w x ∂m ≤ ∫⁻ x in C, w x ∂m := by
  set ν := (m.restrict K).withDensity w with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hw
  have hνapp : ∀ S ⊆ K, MeasurableSet S → ν S = ∫⁻ x in S, w x ∂m := fun S hS hSm ↦ by
    rw [hν, withDensity_apply _ hSm, Measure.restrict_restrict_of_subset hS]
  set 𝒞 : Set (TopologicalSpace.NonemptyCompacts X) := {C | (C : Set X) ⊆ K ∧ m A ≤ m C ∧
    m (Metric.thickening ε (C : Set X)) ≤ m (Metric.thickening ε A)}
  have h𝒞c : IsCompact 𝒞 :=
    (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact hK).inter_right
      (((upperSemicontinuous_measure m).isClosed_preimage (m A)).inter
        ((lowerSemicontinuous_measure_thickening ε).isClosed_preimage _))
  have h𝒞ne : 𝒞.Nonempty :=
    ⟨⟨⟨A, hA⟩, nonempty_of_measure_ne_zero hA0⟩, hAK, le_rfl, le_rfl⟩
  obtain ⟨C, ⟨hCK, hAC, hCε⟩, hmax⟩ :=
    ((upperSemicontinuous_measure ν).upperSemicontinuousOn 𝒞).exists_isMaxOn h𝒞ne h𝒞c
  refine ⟨C, C.isCompact, hCK, hAC, hCε, fun P hP hPK hAP hPε ↦ ?_⟩
  have hPne : P.Nonempty := nonempty_of_measure_ne_zero fun h ↦ hA0 (nonpos_iff_eq_zero.1 (h ▸ hAP))
  rw [← hνapp _ hCK C.isCompact.measurableSet, ← hνapp P hPK hP.measurableSet]
  exact hmax (a := ⟨⟨P, hP⟩, hPne⟩) ⟨hPK, hAP, hPε⟩

/-- `measure_thickening_ball_le` for a compact set and a measure that is finite on compact sets and
positive on open sets. -/
private theorem measure_thickening_ball_le_of_isCompact [ProperSpace X]
    [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (hrefl : ∀ x y : X, x ≠ y → ∃ σ s, IsReflection m σ s ∧ σ x = y) {A : Set X}
    (hA : IsCompact A) (o : X) {r : ℝ} (hr : m (Metric.ball o r) ≤ m A) (ε : ℝ) :
    m (Metric.thickening ε (Metric.ball o r)) ≤ m (Metric.thickening ε A) := by
  rcases le_or_gt r 0 with hr0 | hr0
  · simp [Metric.ball_eq_empty.2 hr0]
  have hmA : 0 < m A := (Metric.measure_ball_pos m o hr0).trans_le hr
  obtain ⟨R₀, hR₀⟩ := hA.isBounded.subset_closedBall o
  set R := max R₀ r
  set K := Metric.closedBall o R
  have hKc : IsCompact K := isCompact_closedBall o R
  have hAK : A ⊆ K := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hKfin : m K ≠ ⊤ := hKc.measure_lt_top.ne
  set w : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (R + 1 - dist o x)
  have hwm : Measurable w := by fun_prop
  have hwle : ∀ x, w x ≤ ENNReal.ofReal (R + 1) := fun x ↦
    ENNReal.ofReal_le_ofReal (by linarith [dist_nonneg (x := o) (y := x)])
  have hfin : ∀ S ⊆ K, ∫⁻ x in S, w x ∂m ≠ ⊤ := fun S hS ↦
    ((setLIntegral_mono measurable_const fun x _ ↦ hwle x).trans_lt (by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono hS).trans_lt hKfin.lt_top))).ne
  obtain ⟨C, hCc, hCK, hAC, hCε, hmax⟩ :=
    exists_isMaxOn_setLIntegral hA hmA.ne' hKc hAK (hfin K subset_rfl) ε
  have hCm : MeasurableSet C := hCc.measurableSet
  have hBC : m (Metric.ball o r \ C) = 0 := by
    by_contra h0
    obtain ⟨σ, s, E, h, hso, hEm, hE0, hE⟩ := exists_reflection_density hrefl hCc (hr.trans hAC) h0
    have hnear : ∀ x, 0 < s x → dist o x ≤ dist o (σ x) := fun x hx ↦ h.dist_le o x hso hx.le
    have hPK : polarization σ s C ⊆ K := h.polarization_subset_closedBall hso hCK
    have hPc := h.isCompact_polarization hCc
    have hPε : m (Metric.thickening ε (polarization σ s C)) ≤ m (Metric.thickening ε A) := by
      refine (measure_mono (h.thickening_polarization_subset _ ε)).trans ?_
      rw [h.measure_polarization Metric.isOpen_thickening.measurableSet]
      exact hCε
    refine not_lt.2 (hmax _ hPc hPK (hAC.trans_eq (h.measure_polarization hCm).symm) hPε) ?_
    refine h.setLIntegral_lt_polarization hCm hwm (hfin _ hCK) (hfin _ hPK)
      (fun x _ _ hx ↦ ENNReal.ofReal_le_ofReal (by linarith [hnear x hx])) hEm hE0 ?_
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hE z hz
    have hrR : r ≤ R := le_max_right _ _
    exact ⟨h1, h2, h3, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)⟩
  have hsub : Metric.ball o r ⊆ C := by
    rw [← sdiff_eq_empty]
    exact ((Metric.isOpen_ball.sdiff hCc.isClosed).measure_eq_zero_iff m).1 hBC
  exact (measure_mono (Metric.thickening_subset_of_subset ε hsub)).trans hCε

/-- If the balls of radius `ε` have the same positive measure, the `ε`-neighbourhood of an unbounded
set has infinite measure. -/
private theorem measure_thickening_eq_top_of_not_isBounded {ε : ℝ}
    (hball : ∀ x y : X, m (Metric.ball x ε) = m (Metric.ball y ε))
    (h0 : ∀ x, m (Metric.ball x ε) ≠ 0) {A : Set X} (hA : ¬ Bornology.IsBounded A) :
    m (Metric.thickening ε A) = ⊤ := by
  have : Std.Symm fun x y : X ↦ 2 * ε ≤ dist x y := ⟨fun x y h ↦ by rwa [dist_comm]⟩
  obtain ⟨f, hfA, hf⟩ := exists_seq_of_forall_finset_exists' (· ∈ A) (fun x y ↦ 2 * ε ≤ dist x y)
    fun s _ ↦ by
      by_contra hcon
      push Not at hcon
      refine hA ((s.finite_toSet.isBounded.thickening (δ := 2 * ε)).subset fun y hy ↦ ?_)
      obtain ⟨x, hx, hxy⟩ := hcon y hy
      exact Metric.mem_thickening_iff.2 ⟨x, hx, by rwa [dist_comm]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ Metric.ball (f n) ε) := fun i j hij ↦
    Metric.ball_disjoint_ball (by linarith [hf hij])
  have hsum : m (⋃ n, Metric.ball (f n) ε) = ⊤ := by
    rw [measure_iUnion hdisj fun _ ↦ measurableSet_ball, tsum_congr fun n ↦ hball (f n) (f 0)]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (h0 _)
  exact top_le_iff.1 (hsum ▸ measure_mono
    (iUnion_subset fun n ↦ Metric.ball_subset_thickening (hfA n) ε))

/-- **The isoperimetric inequality for neighbourhoods.** In a proper space where any two points are
exchanged by a reflection, the `ε`-neighbourhood of a set `A` has at least the measure of the
`ε`-neighbourhood of a ball of measure at most `m A`. The set need not be measurable. -/
theorem measure_thickening_ball_le [ProperSpace X]
    (hrefl : ∀ x y : X, x ≠ y → ∃ σ s, IsReflection m σ s ∧ σ x = y) (A : Set X) (o : X) {r : ℝ}
    (hr : m (Metric.ball o r) ≤ m A) (ε : ℝ) :
    m (Metric.thickening ε (Metric.ball o r)) ≤ m (Metric.thickening ε A) := by
  rcases le_or_gt ε 0 with hε | hε
  · simp [Metric.thickening_of_nonpos hε]
  have hball := measure_ball_eq_of_reflections hrefl
  by_cases h0 : ∃ ρ > 0, m (Metric.ball o ρ) = 0
  · obtain ⟨ρ, hρ, h0⟩ := h0
    have : m = 0 := Measure.measure_univ_eq_zero.1 <| measure_null_of_locally_null _ fun x _ ↦
      ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hρ), (hball x o ρ).trans h0⟩
    simp [this]
  push Not at h0
  have h0' : ∀ x, ∀ ρ > 0, m (Metric.ball x ρ) ≠ 0 := fun x ρ hρ ↦ hball x o ρ ▸ h0 ρ hρ
  by_cases hAb : Bornology.IsBounded A
  swap
  · simp [measure_thickening_eq_top_of_not_isBounded (fun x y ↦ hball x y ε)
      (fun x ↦ h0' x ε hε) hAb]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have hr0 : r ≤ 0 := not_lt.1 fun h ↦ h0 r h (by simpa using hr)
    simp [Metric.ball_eq_empty.2 hr0]
  rcases eq_or_ne (m (Metric.ball o ε)) ⊤ with htop | htop
  · have : ⊤ ≤ m (Metric.thickening ε A) := (htop.symm.trans (hball o a ε)).trans_le
      (measure_mono (Metric.ball_subset_thickening ha ε))
    exact le_top.trans this
  have : IsLocallyFiniteMeasure m :=
    ⟨fun x ↦ ⟨_, Metric.ball_mem_nhds x hε, (hball x o ε).trans_lt htop.lt_top⟩⟩
  have : m.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ hm ↦ by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    exact h0' x ρ hρ (measure_mono_null hsub hm)⟩
  rw [← Metric.thickening_closure (s := A)]
  exact measure_thickening_ball_le_of_isCompact hrefl hAb.isCompact_closure o
    (hr.trans (measure_mono subset_closure)) ε

end AnalysisToolkit.Isoperimetry
