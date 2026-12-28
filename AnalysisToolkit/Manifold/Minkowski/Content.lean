/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Hausdorff
import AnalysisToolkit.Manifold.Minkowski.Pieces

/-!
# The Minkowski content of a smooth boundary

## Main results

* `AnalysisToolkit.RiemannianManifold.HasSmoothBoundary.eventually_riemannianVolume_thickening_le`:
  for an open set `A` with compact closure and smooth boundary and `r > ℋⁿ⁻¹(∂A)`, the
  `ε`-neighbourhood of the closure of `A` has volume at most `|A| + ε r` for all small `ε > 0`.

The boundary is cut into finitely many compact pieces, each in a chart that is almost isometric and
in which the set lies below the graph of a Lipschitz function with a small constant
(`AnalysisToolkit.RiemannianManifold.Minkowski.exists_pieces`).
Near each piece the points outside the set lie
in a thin slab above the graph
(`AnalysisToolkit.RiemannianManifold.Minkowski.GraphChart.eventually_volume_le`).
Only the upper bound of the
Minkowski content is proved.

**Provenance.** MR4929479, `Monotonicity/Geometry/Minkowski.lean`; the theorem is renamed
(`HasSmoothBoundary.eventually_thickening_le` in the source) and its proof divided.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

open Minkowski

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- For `x < r` there is a small `η > 0` with `(1 + η)ᵐ x < r`. -/
private lemma exists_one_add_pow_mul_lt {x r : ℝ≥0∞} (hx : x ≠ ⊤) (hr : x < r) (m : ℕ) :
    ∃ η : ℝ≥0, ((1 + η : ℝ≥0) : ℝ≥0∞) ^ m * x < r ∧ 0 < η ∧ η < 1 := by
  have hlim : Tendsto (fun η : ℝ≥0 ↦ ((1 + η : ℝ≥0) : ℝ≥0∞) ^ m * x) (𝓝 0) (𝓝 x) := by
    have h1 : Tendsto (fun η : ℝ≥0 ↦ ((1 + η : ℝ≥0) : ℝ≥0∞)) (𝓝 0) (𝓝 1) := by
      have := ENNReal.tendsto_coe.2 ((continuous_const_add (1 : ℝ≥0)).tendsto 0)
      rwa [add_zero, ENNReal.coe_one] at this
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := m) h1) (Or.inr hx)
    rwa [one_pow, one_mul] at h2
  exact (((hlim.eventually_lt_const hr).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ≥0))).exists

/-- The measure of the `L ε`-neighbourhoods of finitely many compact sets tends to their measure. -/
private lemma tendsto_sum_const_mul_measure_thickening {X ι : Type*} [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {t : Finset ι} {P : ι → Set X} (hP : ∀ i ∈ t, IsCompact (P i))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ ↦ ∑ i ∈ t, C * μ (Metric.thickening (L * ε) (P i))) (𝓝[>] 0)
      (𝓝 (∑ i ∈ t, C * μ (P i))) := by
  refine tendsto_finsetSum _ fun i hi ↦ ENNReal.Tendsto.const_mul ?_ (Or.inr hC)
  have h1 : Tendsto (fun ε : ℝ ↦ L * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_const_mul L).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [mul_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos hL hε
  exact (tendsto_measure_thickening_of_isClosed
    ⟨1, one_pos, (hP i hi).isBounded.thickening.measure_lt_top.ne⟩ (hP i hi).isClosed).comp h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T3Space M]
  [SecondCountableTopology M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- A manifold on which a set with smooth boundary has a boundary point has positive dimension. -/
private lemma nontrivial_of_hasSmoothBoundary {A : Set M} (hsm : HasSmoothBoundary I A) {p : M}
    (hp : p ∈ frontier A) : Nontrivial E := by
  obtain ⟨W, -, -, ρ, -, -, hρ, -⟩ := hsm p hp
  by_contra hE
  have : Subsingleton (TangentSpace I p) := not_nontrivial_iff_subsingleton.1 hE
  exact hρ (Subsingleton.elim _ _)

/-- The estimate of the sum of the measures of the projections `v i` of the pieces, of areas `w i`,
in dimension `n`. -/
private lemma sum_pow_mul_lt {ι : Type*} [Fintype ι] {c S r : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n)
    {v w : ι → ℝ≥0∞} (hv : ∀ i, v i ≤ c ^ (n - 1) * w i) (hw : ∑ i, w i ≤ S)
    (h : c ^ (2 * n + 1) * S < r) : ∑ i, c ^ (n + 2) * v i < r := by
  refine lt_of_le_of_lt ?_ h
  calc ∑ i, c ^ (n + 2) * v i ≤ ∑ i, c ^ (2 * n + 1) * w i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show 2 * n + 1 = (n + 2) + (n - 1) by omega, pow_add _ (n + 2), mul_assoc]
        exact mul_le_mul_right (hv i) _
    _ ≤ c ^ (2 * n + 1) * S := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right hw _

/-- **The upper Minkowski content of a smooth boundary is at most its area**:
`|A_ε| ≤ |A| + ε r` for small `ε > 0`, for every `r > |∂A|`. -/
theorem HasSmoothBoundary.eventually_riemannianVolume_thickening_le {A : Set M}
    (hA : IsOpen A) (hAc : IsCompact (closure A)) (hsm : HasSmoothBoundary I A) {r : ℝ≥0∞}
    (hr : hypersurfaceMeasure I M (frontier A) < r) :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    ∀ᶠ ε : ℝ in 𝓝[>] 0, riemannianVolume I M (Metric.thickening ε (closure A)) ≤
      riemannianVolume I M A + ENNReal.ofReal ε * r := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  rcases (frontier A).eq_empty_or_nonempty with hfr | ⟨p, hp⟩
  · -- without boundary the neighbourhoods of `A` are `A`
    refine Eventually.of_forall fun ε ↦ (measure_mono fun x hx ↦ ?_).trans le_self_add
    by_contra hxA
    obtain ⟨a, ha, hxa⟩ := (Metric.mem_thickening_iff_exists_edist_lt _ _).1 hx
    obtain ⟨q, hq, -⟩ := exists_mem_frontier_edist_lt (I := I) hA hxA ha hxa
    simp [hfr] at hq
  have : Nontrivial E := nontrivial_of_hasSmoothBoundary hsm hp
  set ℋ := hypersurfaceMeasure I M
  have htop : ℋ (frontier A) ≠ ⊤ := hr.ne_top
  set n := finrank ℝ E
  obtain ⟨η, hηr, hη0, hη1⟩ := exists_one_add_pow_mul_lt htop hr (2 * n + 1)
  -- the pieces
  obtain ⟨k, Φ, s, K, hs, hKsub, hKc, hKcover, hKsum⟩ :=
    exists_pieces hA hAc hsm hη0 hη1 ℋ htop
  -- the projections of the pieces
  set P : Fin k → Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    fun i ↦ (fun x ↦ ((Φ i).chart x).fst) '' K i
  have hPc : ∀ i, IsCompact (P i) := fun i ↦ (Φ i).isCompact_proj hη1 (hs i) (hKc i) (hKsub i)
  have hPvol : ∀ i, volume (P i) ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) ^ (n - 1) * ℋ (K i) :=
    fun i ↦ (Φ i).volume_proj_le hη1 (hs i) (hKsub i)
  -- the limit of the sum
  set V : ℝ → ℝ≥0∞ := fun ε ↦ ∑ i, ((1 + η : ℝ≥0) : ℝ≥0∞) ^ (n + 2) *
    volume (Metric.thickening ((1 + η) * ε) (P i))
  have hVlim : Tendsto V (𝓝[>] 0)
      (𝓝 (∑ i, ((1 + η : ℝ≥0) : ℝ≥0∞) ^ (n + 2) * volume (P i))) :=
    tendsto_sum_const_mul_measure_thickening volume (fun i _ ↦ hPc i)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top) (by positivity)
  have hVr : ∑ i, ((1 + η : ℝ≥0) : ℝ≥0∞) ^ (n + 2) * volume (P i) < r :=
    sum_pow_mul_lt finrank_pos hPvol hKsum hηr
  -- conclusion
  have hpiece := eventually_all.2 fun i ↦
    (Φ i).eventually_volume_le hη1 (hs i) (hKsub i)
  filter_upwards [hpiece, hVlim.eventually_lt_const hVr] with ε h1 h2
  have hsub : Metric.thickening ε (closure A)
      ⊆ A ∪ ⋃ i, {x | x ∉ A ∧ ∃ q ∈ K i, edist x q < ENNReal.ofReal ε} := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    obtain ⟨a, ha, hxa⟩ := (Metric.mem_thickening_iff_exists_edist_lt _ _).1 hx
    obtain ⟨q, hq, hxq⟩ := exists_mem_frontier_edist_lt (I := I) hA hxA ha hxa
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hKcover hq)
    exact Or.inr (mem_iUnion.2 ⟨i, hxA, q, hi, hxq⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_right h2.le _

end AnalysisToolkit.RiemannianManifold
