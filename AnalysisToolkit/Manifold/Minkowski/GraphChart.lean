/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Hausdorff
public import AnalysisToolkit.Manifold.Minkowski.Graph

/-!
# Graph charts of a smooth boundary

## Main definitions and results

* `AnalysisToolkit.RiemannianManifold.Minkowski.GraphChart I A η`: a chart
  with values in `ℝⁿ⁻¹ × ℝ`,
  `(1 + η)`-Lipschitz in both directions, in which `A` lies below the graph of an `η`-Lipschitz
  function inside a cylinder.
* `AnalysisToolkit.RiemannianManifold.Minkowski.exists_graphChart`: if `A` is
  open with smooth boundary, every
  boundary point is the centre of a graph chart, for every `0 < η < 1`.

**Provenance.** MR4929479, `Monotonicity/Geometry/Minkowski/GraphChart.lean`; long proof divided.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.RiemannianManifold.Minkowski

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A chart with values in `ℝⁿ⁻¹ × ℝ`, `(1 + η)`-Lipschitz in both directions, in which `A` lies,
inside a cylinder with centre `(y₀, z₀)`, below the graph of an `η`-Lipschitz function `g`. -/
structure GraphChart (A : Set M) (η : ℝ≥0) where
  /-- the chart -/
  chart : OpenPartialHomeomorph M (WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ))
  /-- the function whose graph is the boundary -/
  graph : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) → ℝ
  /-- the centre of the base of the cylinder -/
  base : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))
  /-- the radius and half height of the cylinder -/
  radius : ℝ
  radius_pos : 0 < radius
  lipschitz_graph : LipschitzWith η graph
  lipschitz : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    LipschitzOnWith (1 + η) chart chart.source
  lipschitz_symm : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    LipschitzOnWith (1 + η) chart.symm chart.target
  cylinder_subset : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) × ℝ),
    dist w.fst base < radius → dist w.snd (graph base) < radius → w ∈ chart.target
  mem_iff : ∀ x ∈ chart.source, dist (chart x).fst base < radius →
    dist (chart x).snd (graph base) < radius → (x ∈ A ↔ (chart x).snd < graph (chart x).fst)
  eq_graph : ∀ x ∈ chart.source, dist (chart x).fst base < radius →
    dist (chart x).snd (graph base) < radius → x ∈ frontier A →
      (chart x).snd = graph (chart x).fst

variable {I}

/-- On the boundary of `{ρ < 0}` the function `ρ` vanishes. -/
private theorem eq_zero_of_mem_frontier {X : Type*} [TopologicalSpace X] {A W : Set X} {ρ : X → ℝ}
    (hA : IsOpen A) (hW : IsOpen W) (hρ : ContinuousOn ρ W) (heq : A ∩ W = {x ∈ W | ρ x < 0})
    {x : X} (hxW : x ∈ W) (hx : x ∈ frontier A) : ρ x = 0 := by
  have hxA : x ∉ A := fun h ↦ hx.2 (hA.interior_eq.symm ▸ h)
  have h0 : 0 ≤ ρ x := not_lt.1 fun h ↦ hxA ((heq.symm ▸ ⟨hxW, h⟩ : x ∈ A ∩ W).1)
  refine le_antisymm ?_ h0
  have hcl : x ∈ closure (A ∩ W) := by
    rw [inter_comm]
    exact hW.inter_closure ⟨hxW, hx.1⟩
  have : (𝓝[A ∩ W] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have htend : Tendsto ρ (𝓝[A ∩ W] x) (𝓝 (ρ x)) :=
    ((hρ.continuousAt (hW.mem_nhds hxW)).tendsto).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [heq] at hy
  exact hy.2.le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T3Space M]
  [SecondCountableTopology M] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- If `dρ(p) ≠ 0`, then the derivative of `ρ` read in a chart around `p` does not vanish. -/
private theorem fderiv_comp_symm_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph M F) {p : M} (hp : p ∈ φ.source)
    (hφ : MDifferentiableAt I 𝓘(ℝ, F) φ p) {ρ : M → ℝ} (hρ : mfderiv I 𝓘(ℝ) ρ p ≠ 0)
    {L : F →L[ℝ] ℝ} (hL : HasFDerivAt (ρ ∘ φ.symm) L (φ p)) : L ≠ 0 := by
  intro h0
  apply hρ
  have hfm : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ) (ρ ∘ φ.symm) (φ p) 0 := by
    rw [hasMFDerivAt_iff_hasFDerivAt]
    exact h0 ▸ hL
  have h1 := hfm.comp p hφ.hasMFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h1
  refine (h1.congr_of_eventuallyEq ?_).mfderiv
  filter_upwards [φ.open_source.mem_nhds hp] with x hx
  simp [φ.left_inv hx]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T3Space M]
  [SecondCountableTopology M] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- A defining function `ρ` read in a smooth chart around `p` has at the image of `p` a strict
derivative that does not vanish. -/
private theorem hasStrictFDerivAt_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph M F) (hφ : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    (hφs : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target) {p : M} (hp : p ∈ φ.source) {W : Set M}
    (hW : IsOpen W) (hpW : p ∈ W) {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ W)
    (hdρ : mfderiv I 𝓘(ℝ) ρ p ≠ 0) :
    HasStrictFDerivAt (ρ ∘ φ.symm) (fderiv ℝ (ρ ∘ φ.symm) (φ p)) (φ p) ∧
      fderiv ℝ (ρ ∘ φ.symm) (φ p) ≠ 0 := by
  set V : Set F := φ.target ∩ φ.symm ⁻¹' W
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm hW
  have hpV : φ p ∈ V := ⟨φ.map_source hp, by rwa [mem_preimage, φ.left_inv hp]⟩
  have hf : ContDiffOn ℝ ∞ (ρ ∘ φ.symm) V := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hρ.comp (hφs.mono inter_subset_left) fun x hx ↦ hx.2
  have hfd : HasStrictFDerivAt (ρ ∘ φ.symm) (fderiv ℝ (ρ ∘ φ.symm) (φ p)) (φ p) :=
    (hf.contDiffAt (hVo.mem_nhds hpV)).hasStrictFDerivAt
      ((hf.contDiffAt (hVo.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt (by simp)
  exact ⟨hfd, fderiv_comp_symm_ne_zero φ hp
    ((hφ.contMDiffAt (φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)) hdρ hfd.hasFDerivAt⟩

omit [SecondCountableTopology M] in
/-- **Local graphs.** Every boundary point has a graph chart, for every `η > 0`. -/
theorem exists_graphChart {A : Set M} (hA : IsOpen A) (hsm : HasSmoothBoundary I A)
    {p : M} (hp : p ∈ frontier A) {η : ℝ≥0} (hη : 0 < η) :
    ∃ Φ : GraphChart I A η, p ∈ Φ.chart.source ∧ (Φ.chart p).fst = Φ.base ∧
      (Φ.chart p).snd = Φ.graph Φ.base := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  borelize M
  obtain ⟨W, hW, hpW, ρ, hρ, hρp, hdρ, heq⟩ := hsm p hp
  obtain ⟨φ, hpφ, hφ, hφs, hφL, hφsL, -⟩ :=
    exists_chart_lipschitzOnWith (I := I) p (r := 1 + η) (lt_add_of_pos_right 1 hη)
  set V : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := φ.target ∩ φ.symm ⁻¹' W
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm hW
  have hpV : φ p ∈ V := ⟨φ.map_source hpφ, by rwa [mem_preimage, φ.left_inv hpφ]⟩
  set f : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := ρ ∘ φ.symm with hfdef
  obtain ⟨hfd, hL0⟩ : HasStrictFDerivAt f (fderiv ℝ f (φ p)) (φ p) ∧ fderiv ℝ f (φ p) ≠ 0 :=
    hasStrictFDerivAt_comp_symm φ hφ hφs hpφ hW hpW hρ hdρ
  have h00 : f (φ p) = 0 := by simp [hfdef, φ.left_inv hpφ, hρp]
  obtain ⟨T, g, hg, hg0, a, ha, hgr⟩ :=
    exists_isometry_lipschitz_graph hfd hL0 h00 hη (hVo.mem_nhds hpV)
  set ψ := φ.transHomeomorph T.toHomeomorph
  have hval : ∀ x ∈ ψ.source, dist (ψ x).fst (T (φ p)).fst < a →
      dist (ψ x).snd (g (T (φ p)).fst) < a → x ∈ W ∧ (ρ x < 0 ↔ (ψ x).snd < g (ψ x).fst) ∧
        (ρ x = 0 ↔ (ψ x).snd = g (ψ x).fst) := by
    intro x hx h1 h2
    have hx' : x ∈ φ.source := hx
    have h3 := hgr (ψ x) h1 (by rw [← hg0]; exact h2.le)
    have h4 : T.symm (ψ x) = φ x := T.symm_apply_apply _
    have h5 : f (φ x) = ρ x := by simp [hfdef, φ.left_inv hx']
    rw [h4, h5] at h3
    exact ⟨by simpa [φ.left_inv hx'] using h3.1.2, h3.2⟩
  refine ⟨⟨ψ, g, (T (φ p)).fst, a, ha, hg, ?_, ?_, ?_, ?_, ?_⟩, hpφ, rfl, hg0.symm⟩
  · intro x hx y hy
    change edist (T (φ x)) (T (φ y)) ≤ _ -- `ψ = T ∘ φ`
    rw [T.edist_map]
    exact hφL hx hy
  · intro w hw w' hw'
    have h1 := hφsL (x := T.symm w) hw (y := T.symm w') hw'
    rwa [T.symm.edist_map] at h1
  · intro w h1 h2
    have h3 := hgr w h1 (by rw [← hg0]; exact h2.le)
    exact h3.1.1
  · intro x hx h1 h2
    obtain ⟨hxW, hneg, -⟩ := hval x hx h1 h2
    refine Iff.trans ?_ hneg
    constructor
    · intro hxA
      exact (heq ▸ ⟨hxA, hxW⟩ : x ∈ {x ∈ W | ρ x < 0}).2
    · intro h
      exact (heq.symm ▸ ⟨hxW, h⟩ : x ∈ A ∩ W).1
  · intro x hx h1 h2 hxf
    obtain ⟨hxW, -, hz⟩ := hval x hx h1 h2
    exact hz.1 (eq_zero_of_mem_frontier hA hW hρ.continuousOn heq hxW hxf)

end AnalysisToolkit.RiemannianManifold.Minkowski
