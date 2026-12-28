/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.Hausdorff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Almost isometric charts, and the Riemannian volume as a Hausdorff measure

## Main results

* `AnalysisToolkit.RiemannianManifold.exists_chart_lipschitzOnWith`: for every `r > 1`, each point
  of a Riemannian manifold has a smooth chart with values in a Euclidean space which is
  `r`-Lipschitz in both directions and changes the length of gradients at most by the factor `r`.
* `AnalysisToolkit.RiemannianManifold.riemannianVolume_eq_euclideanHausdorffMeasure`: the Riemannian
  volume is the `n`-dimensional Hausdorff measure of the Riemannian distance, normalized as in
  Euclidean space.

The manifold is smooth, without boundary, `T₃` and (for the volume) second countable.

**Provenance.** MR4929479, `Monotonicity/Geometry/Hausdorff.lean`, with the chart lemma renamed
(`exists_frozenChart` in the source).
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The norm of the derivative of `g` read in the linear coordinates `ι ∘ B`, `ι` an isometry, is
the norm of the derivative of `g` composed with `B⁻¹`. -/
private lemma norm_fderiv_comp_trans_isometry_symm {X V W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (g : X → ℝ) (B : X ≃L[ℝ] V) (ι : V ≃ₗᵢ[ℝ] W) (z : X) :
    ‖fderiv ℝ (g ∘ (B.trans ι.toContinuousLinearEquiv).symm) (ι (B z))‖ =
      ‖(fderiv ℝ g z).comp (B.symm : V →L[ℝ] X)‖ := by
  set A := B.trans ι.toContinuousLinearEquiv
  have h2 : A.symm (ι (B z)) = z := A.symm_apply_apply z
  have h3 : fderiv ℝ (g ∘ A.symm) (ι (B z)) = ((fderiv ℝ g z).comp (B.symm : V →L[ℝ] X)).comp
      (ι.symm.toContinuousLinearEquiv : W →L[ℝ] V) := by
    rw [A.symm.comp_right_fderiv, h2]
    rfl
  rw [h3]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ ι.symm

omit [T3Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- Near `p`, in the chart at `p` followed by the orthonormal coordinates `ι` of the tangent space
at `p`, the gradients of the functions change at most by the factor `r > 1`. -/
private lemma exists_nhds_eNorm_mgradient_chart (p : M) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ι : TangentSpace I p ≃ₗᵢ[ℝ] V) {r : NNReal} (hr : 1 < r)
    (hp : p ∈ (trivializationAt E (fun x : M ↦ TangentSpace I x) p).baseSet) :
    letI A : E ≃L[ℝ] V := (((trivializationAt E (fun x : M ↦ TangentSpace I x) p
      ).continuousLinearEquivAt ℝ p hp).symm : E ≃L[ℝ] TangentSpace I p).trans
        ι.toContinuousLinearEquiv
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∀ (u : M → ℝ), ∀ x ∈ W, x ∈ (chartAt H p).source →
      MDifferentiableAt I 𝓘(ℝ) u x →
      ‖mgradient I u x‖ₑ ≤
          r * ‖fderiv ℝ (u ∘ (extChartAt I p).symm ∘ A.symm) (A (extChartAt I p x))‖ₑ ∧
        ‖fderiv ℝ (u ∘ (extChartAt I p).symm ∘ A.symm) (A (extChartAt I p x))‖ₑ ≤
          r * ‖mgradient I u x‖ₑ := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  set e := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  set B : E ≃L[ℝ] TangentSpace I p := (e.continuousLinearEquivAt ℝ p hp).symm
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1
    ((eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) p hr').and
      (eventually_norm_fderiv_comp_extChartAt_symm_comp_le_mul_norm_mgradient (I := I) p hr'))
  refine ⟨W, hWo, hpW, fun u x hxW hx hu ↦ ?_⟩
  have hxs : x ∈ (extChartAt I p).source := by rwa [extChartAt_source]
  have hd : DifferentiableAt ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x) := by
      have := mdifferentiableWithinAt_extChartAt_symm ((extChartAt I p).map_source hxs)
      rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at this
    rw [← (extChartAt I p).left_inv hxs] at hu
    exact (hu.comp _ h1).differentiableAt
  set ℓ := fderiv ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x)
  have hf : ‖fderiv ℝ (u ∘ (extChartAt I p).symm ∘ (B.trans ι.toContinuousLinearEquiv).symm)
        (ι (B (extChartAt I p x)))‖ =
      ‖(ℓ ∘L e.continuousLinearMapAt ℝ p : TangentSpace I p →L[ℝ] ℝ)‖ := by
    have h := norm_fderiv_comp_trans_isometry_symm (u ∘ (extChartAt I p).symm) B ι
      (extChartAt I p x)
    have hB : (B.symm : TangentSpace I p →L[ℝ] E) = e.continuousLinearMapAt ℝ p := by
      ext w
      rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp]
      rfl
    rw [hB] at h
    exact h
  have key : ∀ a b : ℝ, 0 ≤ b → a ≤ r * b →
      ENNReal.ofReal a ≤ r * ENNReal.ofReal b := fun a b _ h ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  simp only [← ofReal_norm]
  -- unfold the coordinates `A = ι ∘ B`
  change _ ≤ _ * ENNReal.ofReal ‖fderiv ℝ _ (ι (B (extChartAt I p x)))‖ ∧
    ENNReal.ofReal ‖fderiv ℝ _ (ι (B (extChartAt I p x)))‖ ≤ _
  rw [hf]
  exact ⟨key _ _ (ContinuousLinearMap.opNorm_nonneg _) ((hW x hxW).1 u hd),
    key _ _ (norm_nonneg _) ((hW x hxW).2 u)⟩

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- **Almost isometric charts.** For `r > 1`, every point `p` has a smooth chart `φ` with values in
the Euclidean space of the same dimension, such that `φ` and its inverse are `r`-Lipschitz for the
Riemannian distance and the gradients of the functions change at most by the factor `r`. -/
theorem exists_chart_lipschitzOnWith (p : M) {r : NNReal} (hr : 1 < r) :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))), p ∈ φ.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ φ.symm φ.target ∧
      LipschitzOnWith r φ φ.source ∧ LipschitzOnWith r φ.symm φ.target ∧
      ∀ (u : M → ℝ), ∀ x ∈ φ.source, MDifferentiableAt I 𝓘(ℝ) u x →
        ‖mgradient I u x‖ₑ ≤ r * ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ∧
        ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ≤ r * ‖mgradient I u x‖ₑ := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have : IsRiemannianManifold I M := ⟨fun x y ↦ rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  set e := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hdim : finrank ℝ (TangentSpace I p) = finrank ℝ E := rfl
  let ι : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim)).repr
  set B := (e.continuousLinearEquivAt ℝ p hp).symm
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := B.trans ι.toContinuousLinearEquiv
  have hAs : ∀ v : E, B v = e.symmL ℝ p v := fun v ↦ by
      rw [Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.symmL_apply]
      exact hp
  have hA : ∀ v : E, A v = ι (e.symmL ℝ p v) := fun v ↦ congrArg ι (hAs v)
  let φ₀ := ((chartAt H p).transHomeomorph I.toHomeomorph).transHomeomorph A.toHomeomorph
  obtain ⟨U, hU, hpU, -, hLip, g, hg, hgLip⟩ :=
    exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn (I := I) p hr
  obtain ⟨W, hWo, hpW, hW⟩ := exists_nhds_eNorm_mgradient_chart (I := I) p ι hr hp
  let φ := φ₀.restrOpen (U ∩ W) (hU.inter hWo)
  have hsrc : φ.source ⊆ (chartAt H p).source ∩ (U ∩ W) := fun x hx ↦ hx
  have hφ : ∀ x, φ x = ι (e.symmL ℝ p (extChartAt I p x)) := fun x ↦ hA _
  refine ⟨φ, ⟨mem_chart_source H p, hpU, hpW⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact A.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.mono fun x hx ↦ (hsrc hx).1)
  · refine (contMDiffOn_extChartAt_symm p).comp A.symm.contDiff.contMDiff.contMDiffOn
      fun z hz ↦ ?_
    rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
    exact hz.1
  · intro x hx y hy
    rw [hφ, hφ, ι.isometry.edist_eq]
    exact hLip (hsrc hx).2.1 (hsrc hy).2.1
  · intro z hz z' hz'
    have hx := φ.map_target hz
    have hy := φ.map_target hz'
    have h := hgLip (mem_image_of_mem _ (hsrc hx).2.1) (mem_image_of_mem _ (hsrc hy).2.1)
    rw [hg (hsrc hx).2.1, hg (hsrc hy).2.1] at h
    refine h.trans_eq ?_
    conv_rhs => rw [← φ.right_inv hz, ← φ.right_inv hz', hφ, hφ, ι.isometry.edist_eq]
  · exact fun u x hx hu ↦ hW u x (hsrc hx).2.2 (hsrc hx).1 hu

variable (I M) in
/-- The Riemannian volume is the normalized `n`-dimensional Hausdorff measure of the Riemannian
distance. -/
theorem riemannianVolume_eq_euclideanHausdorffMeasure :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    riemannianVolume I M = μHE[finrank ℝ E] := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have : IsRiemannianManifold I M := ⟨fun x y ↦ rfl⟩
  choose φ hp _ hs' _ hl' _ using fun p : M ↦
    exists_chart_lipschitzOnWith (I := I) p (r := 2) one_lt_two
  have key : ∀ p, (riemannianVolume I M).restrict (φ p).source =
      (μHE[finrank ℝ E]).restrict (φ p).source := by
    intro p
    let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
    have h1 := b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict_of_injOn
      (I := I) (φ p).open_target (fun x _ ↦ ⟨2, _, self_mem_nhdsWithin, hl' p⟩)
      (φ p).open_target.measurableSet.nullMeasurableSet subset_rfl (φ p).symm.injOn
    have h2 := b.toBasis.map_withDensity_riemannianJacobian_of_injOn (I := I) (by simp)
      (φ p).open_target.measurableSet (φ p).symm.injOn
      (fun x hx ↦
        ((hs' p).contMDiffAt ((φ p).open_target.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [b.addHaar_eq_volume] at h2
    rw [(φ p).symm_image_target_eq_source] at h1 h2
    rw [← h2, h1, finrank_euclideanSpace_fin]
  obtain ⟨t, ht, hc⟩ := TopologicalSpace.countable_cover_nhds
    (fun p ↦ (φ p).open_source.mem_nhds (hp p))
  exact Measure.ext_of_biUnion_eq_univ ht hc (fun p _ ↦ key p)

end AnalysisToolkit.RiemannianManifold
