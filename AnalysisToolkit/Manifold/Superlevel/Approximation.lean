/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Levels
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
import AnalysisToolkit.Manifold.LaplacianContinuity
import AnalysisToolkit.Manifold.Superlevel.Green

/-!
# Approximation of an admissible function by smooth Morse functions

## Main result

* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.
  exists_hasNondegenerateCriticalPointsOn_near`: near a superlevel set, an admissible function is
  uniformly approximated by smooth Morse functions which are
  admissible with almost the same bound of the Laplacian.

The approximation is in the weak Whitney `C²` topology, which controls the Laplacian
(`AnalysisToolkit.RiemannianManifold.eventually_nhds_zero_abs_laplaceBeltrami_lt`); the Morse
functions are dense by Tau Ceti.

**Provenance.** MR4929479, `Monotonicity/Distribution.lean`; long proof divided.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold TauCeti.ManifoldWeakWhitney

namespace AnalysisToolkit.RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a compact set `L ⊆ U`, a function of class `C²` on `U` is approximated by a smooth Morse
function `g`, with `|g - u| < δ` and `Δg > Δu - δ` on `L`. -/
private lemma exists_isMorseOn_abs_sub_lt [T2Space M] [SigmaCompactSpace M] {L : Set M}
    (hL : IsCompact L) (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) (hLU : L ⊆ U) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsMorseOn I g L ∧
      ∀ x ∈ L, |g x - u x| < δ ∧ laplaceBeltrami I u x - δ < laplaceBeltrami I g x := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  -- a global function of class `C²` which is equal to `u` near `L`
  obtain ⟨v₀, hv₀, hvu⟩ := exists_contMDiff_eventuallyEq hUo hu hL hLU
  set v : C^2⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨v₀, hv₀⟩
  -- the neighbourhood of `v` given by the Laplacian, and a smooth Morse function in it
  set N : Set C^2⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    {g | ∀ x ∈ L, |(g - v) x| < δ ∧ |laplaceBeltrami I (g - v : C^2⟮I, M; 𝓘(ℝ), ℝ⟯) x| < δ}
  have hN : N ∈ 𝓝 v := by
    have hsub : Tendsto (fun g ↦ g - v) (𝓝 v) (𝓝 0) := by
      have : IsTopologicalAddGroup C^2⟮I, M; 𝓘(ℝ), ℝ⟯ :=
        ContMDiffMap.withSeminorms_manifoldWeakWhitney.isTopologicalAddGroup
      exact tendsto_sub_nhds_zero_iff.2 tendsto_id
    exact hsub.eventually (eventually_nhds_zero_abs_laplaceBeltrami_lt hL hδ)
  obtain ⟨w₁, hw₁N, hw₁⟩ := (ContMDiffMap.dense_setOf_contMDiff (I := I) (M := M) (F := ℝ)
    (N := 2)).inter_open_nonempty (interior N) isOpen_interior ⟨v, mem_interior_iff_mem_nhds.2 hN⟩
  set f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨w₁, hw₁⟩
  set ι : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ → C^2⟮I, M; 𝓘(ℝ), ℝ⟯ := fun g ↦ ⟨g, g.contMDiff.of_le h2⟩
  have hι : Continuous ι := ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney h2
  have h𝒰 : ι ⁻¹' interior N ∈ 𝓝 f :=
    hι.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hw₁N)
  have h0 : IsMorseOn I f ∅ := isMorseOn_iff_criticalPoints.2
    ⟨f.contMDiff.contMDiffOn, fun _ hx ↦ hx.elim⟩
  obtain ⟨g, hgN, hg, -⟩ := f.exists_isMorseOn_union_hasCompactSupport_sub hL isOpen_univ
    (subset_univ _) isCompact_empty h0 h𝒰
  rw [empty_union] at hg
  have hgN' : ι g ∈ N := interior_subset (s := N) hgN
  -- the estimates on `L`
  have hest : ∀ x ∈ L, |g x - u x| < δ ∧ laplaceBeltrami I u x - δ < laplaceBeltrami I g x := by
    intro x hx
    obtain ⟨h1, h3⟩ := hgN' x hx
    have hvx : v x = u x := (hvu x hx).self_of_nhds
    refine ⟨by rwa [← hvx], ?_⟩
    have h4 : laplaceBeltrami I (ι g - v : C^2⟮I, M; 𝓘(ℝ), ℝ⟯) x =
        laplaceBeltrami I g x - laplaceBeltrami I u x := by
      rw [← laplaceBeltrami_congr_of_eventuallyEq I (v.contMDiff x) (hvu x hx)]
      exact laplaceBeltrami_sub (I := I) (g.contMDiff.of_le h2) v.contMDiff x
    rw [h4] at h3
    linarith [(abs_lt.1 h3).1]
  exact ⟨g, hg, hest⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Approximation by smooth Morse functions.** If `u` is admissible above `τ` with the bound
`-c ≤ Δu`, then for `a > τ` and `δ > 0` there is a smooth Morse function `w` on an open set `W ⊆ U`
containing `{u ≥ a}`, with `|w - u| < δ` on `W`, which is admissible above `a + δ` with the bound
`-(c + δ) ≤ Δw`. -/
theorem IsSuperlevelAdmissible.exists_hasNondegenerateCriticalPointsOn_near
    (hu : IsSuperlevelAdmissible I u U τ c) {a : ℝ} (ha : τ < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : M → ℝ) (W : Set M), W ⊆ U ∧ {x ∈ U | a ≤ u x} ⊆ W ∧ ContMDiffOn I 𝓘(ℝ) ∞ w W ∧
      HasNondegenerateCriticalPointsOn I w W ∧ (∀ x ∈ W, |w x - u x| < δ) ∧
      IsSuperlevelAdmissible I w W ((a + δ : ℝ) : EReal) (c + δ) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  -- the sets `{a ≤ u} ⊆ interior L ⊆ L ⊆ U`
  have hK := hu.isCompact a ha
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hu.isOpen (sep_subset _ _)
  have hWU : interior L ⊆ U := interior_subset.trans hLU
  obtain ⟨g, hg, hest⟩ := exists_isMorseOn_abs_sub_lt (I := I) hL hu.isOpen hu.contMDiffOn hLU hδ
  have hmem : ∀ x ∈ L, a + δ < g x → a < u x := fun x hx h ↦ by
    linarith [(abs_lt.1 (hest x hx).1).2]
  refine ⟨g, interior L, hWU, hKL, g.contMDiff.contMDiffOn, fun x hx h ↦ ?_,
    fun x hx ↦ (hest x (interior_subset hx)).1,
    ⟨isOpen_interior, (g.contMDiff.of_le h2).contMDiffOn, fun t ht ↦ ?_, fun x hx ht ↦ ?_⟩⟩
  · exact (isMorseOn_iff_criticalPoints.1 hg).2 x (interior_subset hx)
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 h)
  · have ht' : a + δ < t := EReal.coe_lt_coe_iff.1 ht
    have e : {x ∈ interior L | t ≤ g x} = L ∩ {x | t ≤ g x} := by
      refine Subset.antisymm (fun x hx ↦ ⟨interior_subset hx.1, hx.2⟩) fun x hx ↦ ⟨?_, hx.2⟩
      have hax := hmem x hx.1 (ht'.trans_le hx.2)
      exact hKL ⟨hLU hx.1, hax.le⟩
    rw [e]
    exact hL.inter_right (isClosed_le continuous_const g.contMDiff.continuous)
  · have hxL := interior_subset hx
    have hax := hmem x hxL (EReal.coe_lt_coe_iff.1 ht)
    have := hu.le_laplacian x (hWU hx)
      (ha.trans (EReal.coe_lt_coe_iff.2 hax))
    linarith [(hest x hxL).2]

end AnalysisToolkit.RiemannianManifold
