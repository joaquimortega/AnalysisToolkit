/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Hausdorff
public import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Function.Coarea.Critical
import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# The coarea formula on a Riemannian manifold

## Main results

* `AnalysisToolkit.RiemannianManifold.lintegral_mul_enorm_mgradient_eq`: for `u` of class `C¹` on an
  open set `U` and `f ≥ 0` measurable, `∫_U f |∇u| dVol = ∫ (∫_{U ∩ {u = t}} f dℋⁿ⁻¹) dt`. The
  function `u` may have critical points.
* `ae_hypersurfaceMeasure_setOf_mgradient_eq_zero_inter_preimage_eq_zero`: the
  critical points are a null set of almost every level.
* `AnalysisToolkit.RiemannianManifold.lintegral_mul_enorm_mgradient_eq_lintegral_setOf_ne_zero`: the
  formula with the inner integral over the points of `{u = t}` with `∇u ≠ 0`.
* `AnalysisToolkit.RiemannianManifold.aemeasurable_lintegral_level`: the inner integral is an
  a.e.-measurable function of the level `t`.

The measure `ℋⁿ⁻¹` is `AnalysisToolkit.RiemannianManifold.hypersurfaceMeasure`.

## Relation to Tau Ceti

Tau Ceti has the coarea formula between Euclidean spaces
(`TauCeti.MeasureTheory.Function.Coarea.Integral`), in any codimension, for maps differentiable with
surjective derivative on a measurable set. Here it is transferred to a Riemannian manifold, for real
functions only: it is applied in almost isometric charts
(`AnalysisToolkit.RiemannianManifold.exists_chart_lipschitzOnWith`), on countably many disjoint
pieces the two sides are compared up to powers of the Lipschitz constant `r` of the charts, and `r`
tends to `1`.

The critical points are treated apart: `TauCeti.MeasureTheory.Function.Coarea.Critical` shows, from
Eilenberg's inequality, that almost every level meets the set where the derivative vanishes in a
null set, and Lipschitz charts carry this to the manifold.

**Provenance.** MR4929479, `Monotonicity/Geometry/Coarea.lean`; the Euclidean step in a chart is now
a lemma of its own.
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

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The length `|∇u|` of the gradient of a `C¹` function on an open set is continuous there. -/
lemma continuousOn_norm_mgradient {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) : ContinuousOn (fun x ↦ ‖mgradient I u x‖) U := by
  intro x hx
  have h1 : ContMDiffAt I 𝓘(ℝ) (0 + 1) u x := by
    rw [zero_add]; exact hu.contMDiffAt (hU.mem_nhds hx)
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have h := (contMDiffAt_mgradient (n := 0) h1).continuousAt
  have h' := (h.inner_bundle (F := E) h).sqrt
  refine (h'.congr (Eventually.of_forall fun y ↦ ?_)).continuousWithinAt
  change Real.sqrt (inner ℝ (mgradient I u y) (mgradient I u y)) = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The points of an open set where the gradient of a `C¹` function does not vanish form an open
set. -/
lemma isOpen_setOf_mgradient_ne_zero {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) : IsOpen {x ∈ U | mgradient I u x ≠ 0} := by
  have h : {x ∈ U | mgradient I u x ≠ 0} = U ∩ (fun x ↦ ‖mgradient I u x‖) ⁻¹' Ioi 0 := by
    ext x
    simp
  rw [h]
  exact (continuousOn_norm_mgradient hU hu).isOpen_inter_preimage hU isOpen_Ioi

/-- A set covered by the image of a set under a `K`-Lipschitz map `ψ` has integrals for `μHE[d]`
bounded by `K ^ d` times the integrals of the pull-back by `ψ`. -/
private lemma setLIntegral_le_mul_comp {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ψ : Y → X} {K : NNReal}
    {s : Set X} {t : Set Y} (hψ : LipschitzOnWith K ψ t) (ht : MeasurableSet t) (hs : s ⊆ ψ '' t)
    (h : X → ℝ≥0∞) (d : ℕ) :
    ∫⁻ x in s, h x ∂μHE[d] ≤ (K : ℝ≥0∞) ^ d * ∫⁻ y in t, h (ψ y) ∂μHE[d] := by
  have hm : AEMeasurable ψ (μHE[d].restrict t) := hψ.continuousOn.aemeasurable ht
  have hle : μHE[d].restrict s ≤ (K : ℝ≥0∞) ^ d • Measure.map ψ (μHE[d].restrict t) :=
    (Measure.restrict_mono hs le_rfl).trans
      (hψ.restrict_euclideanHausdorffMeasure_image_le_smul_map d ht.nullMeasurableSet)
  calc ∫⁻ x in s, h x ∂μHE[d]
      ≤ ∫⁻ x, h x ∂((K : ℝ≥0∞) ^ d • Measure.map ψ (μHE[d].restrict t)) :=
        lintegral_mono' hle le_rfl
    _ = (K : ℝ≥0∞) ^ d * ∫⁻ x, h x ∂Measure.map ψ (μHE[d].restrict t) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact lintegral_map_le h hm

/-- The part of a measurable set on a level of a function that is continuous on a larger open set
is measurable. -/
private lemma measurableSet_inter_level {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {w : X → ℝ} {B V : Set X} (hB : MeasurableSet B) (hV : IsOpen V)
    (hw : ContinuousOn w V) (hBV : B ⊆ V) (t : ℝ) : MeasurableSet (B ∩ w ⁻¹' {t}) := by
  have h : B ∩ w ⁻¹' {t} = B \ (V ∩ w ⁻¹' {t}ᶜ) := by
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, fun h ↦ h.2 hx.2⟩, fun hx ↦ ⟨hx.1, ?_⟩⟩
    by_contra h
    exact hx.2 ⟨hBV hx.1, h⟩
  rw [h]
  exact hB.diff (hw.isOpen_inter_preimage hV isOpen_compl_singleton).measurableSet

/-- The image of a measurable set under a chart is measurable. -/
private lemma measurableSet_chart_image {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : OpenPartialHomeomorph X Y) {B : Set X} (hB : MeasurableSet B) (hBφ : B ⊆ φ.source) :
    MeasurableSet (φ '' B) := by
  have h : φ '' B = Subtype.val '' (φ.target.domRestrict φ.symm ⁻¹' B) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨φ x, φ.map_source (hBφ hx)⟩, ?_, rfl⟩
      rw [mem_preimage, domRestrict_apply, φ.left_inv (hBφ hx)]
      exact hx
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ.symm z, hz, φ.right_inv z.property⟩
  rw [h]
  exact φ.open_target.measurableSet.subtype_image (φ.continuousOn_symm.domRestrict.measurable hB)

/-- Change of variables, up to constants, in the integrals of `f ‖∇u‖` under a chart which is
`r`-Lipschitz in both directions and changes the length of the gradient by at most `r`. -/
private lemma lintegral_chart_estimates {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {n : ℕ} (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {r : NNReal}
    {B : Set X} (hB : MeasurableSet B) (hBφ : B ⊆ φ.source) (hS : MeasurableSet (φ '' B))
    (hl : LipschitzOnWith r φ φ.source) (hl' : LipschitzOnWith r φ.symm φ.target) (f a : X → ℝ≥0∞)
    (b : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hab : ∀ y ∈ φ '' B, a (φ.symm y) ≤ r * b y ∧ b y ≤ r * a (φ.symm y)) :
    (∫⁻ x in B, f x * a x ∂μHE[n] ≤
        (r : ℝ≥0∞) ^ (n + 1) * ∫⁻ y in φ '' B, b y * f (φ.symm y)) ∧
      ∫⁻ y in φ '' B, b y * f (φ.symm y) ≤
        (r : ℝ≥0∞) ^ (n + 1) * ∫⁻ x in B, f x * a x ∂μHE[n] := by
  have hSt : φ '' B ⊆ φ.target := image_subset_iff.2 fun x hx ↦ φ.map_source (hBφ hx)
  have hback : φ.symm '' (φ '' B) = B := by
    rw [image_image]
    exact (image_congr fun x hx ↦ φ.left_inv (hBφ hx)).trans (image_id' B)
  have hvol : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, finrank_euclideanSpace_fin]
  constructor
  · have h := setLIntegral_le_mul_comp (s := B) (hl'.mono hSt) hS hback.ge
      (fun x ↦ f x * a x) n
    rw [hvol] at h
    rw [pow_succ, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine h.trans (mul_le_mul_right (setLIntegral_mono' hS fun y hy ↦ ?_) _)
    calc f (φ.symm y) * a (φ.symm y) ≤ f (φ.symm y) * (r * b y) :=
          mul_le_mul_right (hab y hy).1 _
      _ = r * (b y * f (φ.symm y)) := by ring
  · have h := setLIntegral_le_mul_comp (s := φ '' B) (hl.mono hBφ) hB subset_rfl
      (fun y ↦ f (φ.symm y) * a (φ.symm y)) n
    rw [hvol, setLIntegral_congr_fun (g := fun x ↦ f x * a x) hB fun x hx ↦
      show f (φ.symm (φ x)) * a (φ.symm (φ x)) = _ by rw [φ.left_inv (hBφ hx)]] at h
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_right h _)
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' hS fun y hy ↦ ?_
    calc b y * f (φ.symm y) ≤ r * a (φ.symm y) * f (φ.symm y) :=
          mul_le_mul_left (hab y hy).2 _
      _ = r * (f (φ.symm y) * a (φ.symm y)) := by ring

/-- Tau Ceti's Euclidean coarea formula for a real function `v` on a measurable set `S` of `ℝⁿ`
on which its derivative does not vanish, with the measurability of the integral on the levels. -/
private lemma euclidean_coarea_real {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvd : ∀ y ∈ S, DifferentiableAt ℝ v y) (h0 : ∀ y ∈ S, fderiv ℝ v y ≠ 0)
    {F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict S)) :
    AEMeasurable (fun t : ℝ ↦ ∫⁻ y in S ∩ v ⁻¹' {t}, F y ∂μHE[n - 1]) volume ∧
      ∫⁻ y in S, ‖fderiv ℝ v y‖ₑ * F y =
        ∫⁻ t : ℝ, ∫⁻ y in S ∩ v ⁻¹' {t}, F y ∂μHE[n - 1] := by
  have hsurj : ∀ y ∈ S, Function.Surjective (fderiv ℝ v y) := fun y hy ↦
    LinearMap.surjective (f := (fderiv ℝ v y).toLinearMap) fun h ↦
      h0 y hy (ContinuousLinearMap.coe_injective h)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) - finrank ℝ ℝ = n - 1 := by
    rw [finrank_euclideanSpace_fin, finrank_self]
  have hco := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hS.nullMeasurableSet hvd hsurj hF
  simp only [ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm, hdim] at hco
  have hm := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt volume hS.nullMeasurableSet
    (fun y hy ↦ (hvd y hy).hasFDerivAt.hasFDerivWithinAt) hF
  rw [hdim] at hm
  exact ⟨hm, hco⟩

/-- The integrals on a level of `u` and on the same level of `u ∘ φ.symm`, for a chart `φ` which is
`r`-Lipschitz in both directions, are comparable. -/
private lemma setLIntegral_level_chart_estimates {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : OpenPartialHomeomorph X Y) {r : NNReal} {B : Set X} (hBφ : B ⊆ φ.source)
    (hl : LipschitzOnWith r φ φ.source) (hl' : LipschitzOnWith r φ.symm φ.target) (u : X → ℝ)
    (f : X → ℝ≥0∞) {t : ℝ} (hm : MeasurableSet (B ∩ u ⁻¹' {t}))
    (hm' : MeasurableSet (φ '' B ∩ (u ∘ φ.symm) ⁻¹' {t})) (d : ℕ) :
    (∫⁻ x in B ∩ u ⁻¹' {t}, f x ∂μHE[d] ≤
        (r : ℝ≥0∞) ^ d * ∫⁻ y in φ '' B ∩ (u ∘ φ.symm) ⁻¹' {t}, f (φ.symm y) ∂μHE[d]) ∧
      ∫⁻ y in φ '' B ∩ (u ∘ φ.symm) ⁻¹' {t}, f (φ.symm y) ∂μHE[d] ≤
        (r : ℝ≥0∞) ^ d * ∫⁻ x in B ∩ u ⁻¹' {t}, f x ∂μHE[d] := by
  have hSt : φ '' B ⊆ φ.target := image_subset_iff.2 fun x hx ↦ φ.map_source (hBφ hx)
  constructor
  · refine setLIntegral_le_mul_comp (hl'.mono (inter_subset_left.trans hSt)) hm'
      (fun x hx ↦ ?_) f _
    refine ⟨φ x, ⟨mem_image_of_mem _ hx.1, ?_⟩, φ.left_inv (hBφ hx.1)⟩
    rw [mem_preimage, Function.comp_apply, φ.left_inv (hBφ hx.1)]
    exact hx.2
  · refine (setLIntegral_le_mul_comp (hl.mono (inter_subset_left.trans hBφ)) hm
      (fun y hy ↦ ?_) (fun y ↦ f (φ.symm y)) _).trans_eq ?_
    · obtain ⟨x, hx, rfl⟩ := hy.1
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have h : u (φ.symm (φ x)) = t := hy.2
      rwa [φ.left_inv (hBφ hx)] at h
    · congr 1
      exact setLIntegral_congr_fun hm fun x hx ↦ congrArg f (φ.left_inv (hBφ hx.1))

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A function without critical points, read in a chart which changes the length of the gradient
by at most `r`: it is differentiable, it has no critical points and its gradient is comparable to
the gradient on the manifold. -/
private lemma fderiv_comp_chart_symm {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {r : NNReal}
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (hsmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ φ.symm φ.target)
    (hgrad : ∀ x ∈ φ.source, MDifferentiableAt I 𝓘(ℝ) u x →
      ‖mgradient I u x‖ₑ ≤ r * ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ∧
      ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ≤ r * ‖mgradient I u x‖ₑ)
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hy : y ∈ φ.target) (hyU : φ.symm y ∈ U) :
    DifferentiableAt ℝ (u ∘ φ.symm) y ∧
      (‖mgradient I u (φ.symm y)‖ₑ ≤ r * ‖fderiv ℝ (u ∘ φ.symm) y‖ₑ ∧
        ‖fderiv ℝ (u ∘ φ.symm) y‖ₑ ≤ r * ‖mgradient I u (φ.symm y)‖ₑ) ∧
      fderiv ℝ (u ∘ φ.symm) y ≠ 0 := by
  have h1 := (hsmooth.contMDiffAt (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := (hu.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt one_ne_zero
  have hbound := hgrad (φ.symm y) (φ.map_target hy) h2
  rw [φ.right_inv hy] at hbound
  refine ⟨(h2.comp y h1).differentiableAt, hbound, fun h0 ↦ ?_⟩
  have h := hbound.1
  have h00 : ‖(0 : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] ℝ)‖ₑ = 0 := by
    rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  rw [h0, h00, mul_zero, nonpos_iff_eq_zero, ← ofReal_norm, ENNReal.ofReal_eq_zero,
    norm_le_zero_iff] at h
  exact hcrit _ hyU h

/-- The estimates on one piece of an almost isometric chart: the level integrals are compared with
an a.e.-measurable function `G` given by the Euclidean coarea formula in the chart. -/
private lemma exists_approx_piece {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {f : M → ℝ≥0∞}
    (hf : Measurable f) {r : NNReal} {B : Set M} (hB : MeasurableSet B) (hBU : B ⊆ U)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (hBφ : B ⊆ φ.source)
    (hsmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ φ.symm φ.target)
    (hlip : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      LipschitzOnWith r φ φ.source ∧ LipschitzOnWith r φ.symm φ.target)
    (hgrad : ∀ x ∈ φ.source, MDifferentiableAt I 𝓘(ℝ) u x →
      ‖mgradient I u x‖ₑ ≤ r * ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ∧
      ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ≤ r * ‖mgradient I u x‖ₑ) :
    ∃ G : ℝ → ℝ≥0∞, AEMeasurable G ∧
      (∀ t, ∫⁻ x in B ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M ≤
        (r : ℝ≥0∞) ^ (finrank ℝ E - 1) * G t) ∧
      (∀ t, G t ≤ (r : ℝ≥0∞) ^ (finrank ℝ E - 1) *
        ∫⁻ x in B ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M) ∧
      ∫⁻ x in B, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M ≤
        (r : ℝ≥0∞) ^ (finrank ℝ E + 1) * ∫⁻ t, G t ∧
      ∫⁻ t, G t ≤ (r : ℝ≥0∞) ^ (finrank ℝ E + 1) *
        ∫⁻ x in B, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hH : hypersurfaceMeasure I M = μHE[finrank ℝ E - 1] := rfl
  rw [riemannianVolume_eq_euclideanHausdorffMeasure I M, hH]
  obtain ⟨hl, hl'⟩ := hlip
  set S := φ '' B
  have hSt : S ⊆ φ.target := image_subset_iff.2 fun x hx ↦ φ.map_source (hBφ hx)
  have hS : MeasurableSet S := measurableSet_chart_image φ hB hBφ
  set v := u ∘ φ.symm
  set V := φ.target ∩ φ.symm ⁻¹' U
  have hV : IsOpen V := φ.isOpen_inter_preimage_symm hU
  have hSV : S ⊆ V := image_subset_iff.2 fun x hx ↦
    ⟨φ.map_source (hBφ hx), by rw [mem_preimage, φ.left_inv (hBφ hx)]; exact hBU hx⟩
  have hv (y) (hy : y ∈ V) := fderiv_comp_chart_symm hU hu hcrit φ hsmooth hgrad hy.1 hy.2
  have hvc : ContinuousOn v V := fun y hy ↦ (hv y hy).1.continuousAt.continuousWithinAt
  have hbound := fun y (hy : y ∈ S) ↦ (hv y (hSV hy)).2.1
  set F := fun y ↦ f (φ.symm y)
  have hF : AEMeasurable F (volume.restrict S) :=
    hf.comp_aemeasurable ((φ.continuousOn_symm.mono hSt).aemeasurable hS)
  obtain ⟨hGm, hco⟩ := euclidean_coarea_real hS (fun y hy ↦ (hv y (hSV hy)).1)
    (fun y hy ↦ (hv y (hSV hy)).2.2) hF
  have hlevel (t : ℝ) := setLIntegral_level_chart_estimates φ hBφ hl hl' u f
    (measurableSet_inter_level hB hU hu.continuousOn hBU t)
    (measurableSet_inter_level hS hV hvc hSV t) (finrank ℝ E - 1)
  refine ⟨fun t ↦ ∫⁻ y in S ∩ v ⁻¹' {t}, F y ∂μHE[finrank ℝ E - 1], hGm,
    fun t ↦ (hlevel t).1, fun t ↦ (hlevel t).2, ?_, ?_⟩
  all_goals
    have h := lintegral_chart_estimates φ hB hBφ hS hl hl' f (fun x ↦ ‖mgradient I u x‖ₑ)
      (fun y ↦ ‖fderiv ℝ v y‖ₑ) hbound
    rw [hco] at h
  exacts [h.1, h.2]

/-- The estimates on the whole of `U`: countably many almost isometric charts with constant `r` and
disjoint pieces. -/
private lemma exists_approx {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {f : M → ℝ≥0∞}
    (hf : Measurable f) {r : NNReal} (hr : 1 < r) :
    ∃ G : ℝ → ℝ≥0∞, AEMeasurable G ∧
      (∀ t, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M ≤
        (r : ℝ≥0∞) ^ (finrank ℝ E - 1) * G t) ∧
      (∀ t, G t ≤ (r : ℝ≥0∞) ^ (finrank ℝ E - 1) *
        ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M) ∧
      ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M ≤
        (r : ℝ≥0∞) ^ (finrank ℝ E + 1) * ∫⁻ t, G t ∧
      ∫⁻ t, G t ≤ (r : ℝ≥0∞) ^ (finrank ℝ E + 1) *
        ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, aemeasurable_const, by simp⟩
  choose φ hp _ hsmooth hl hl' hgrad using fun p : M ↦ exists_chart_lipschitzOnWith (I := I) p hr
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ (φ x).source ∩ U) fun x ↦ (φ x).open_source.inter hU
  have hcover : ⋃ x : U, (φ x).source ∩ U = U :=
    Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right)
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hp x, hx⟩
  rw [hcover] at hTU
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← hTU] at hx
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 hx
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := hT.exists_eq_range hTne
  set W := fun i : ℕ ↦ (φ (e i)).source ∩ U
  have hW : ⋃ i, W i = U := by
    rw [← hTU, he, biUnion_range]
  set B := disjointed W
  have hB : ∀ i, MeasurableSet (B i) := fun i ↦
    MeasurableSet.disjointed (fun j ↦ ((φ (e j)).open_source.inter hU).measurableSet) i
  have hBW : ∀ i, B i ⊆ W i := disjointed_subset W
  have hBU : ⋃ i, B i = U := iUnion_disjointed.trans hW
  have hdisj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed W
  choose G hGm h1 h2 h3 h4 using fun i ↦
    exists_approx_piece hU hu hcrit hf (hB i) ((hBW i).trans inter_subset_right) (φ (e i))
      ((hBW i).trans inter_subset_left) (hsmooth _) ⟨hl _, hl' _⟩ (hgrad _ u)
  have hlevel : ∀ t, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M =
      ∑' i, ∫⁻ x in B i ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M := fun t ↦ by
    rw [← hBU, iUnion_inter]
    exact lintegral_iUnion
      (fun i ↦ measurableSet_inter_level (hB i) hU hu.continuousOn
        ((hBW i).trans inter_subset_right) t)
      (fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left) _
  have hvol : ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      ∑' i, ∫⁻ x in B i, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M := by
    conv_lhs => rw [← hBU]
    exact lintegral_iUnion hB hdisj _
  refine ⟨fun t ↦ ∑' i, G i t, AEMeasurable.tsum hGm, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [hlevel, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ h1 i t
  · rw [hlevel, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ h2 i t
  · rw [hvol, lintegral_tsum hGm, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum h3
  · rw [hvol, lintegral_tsum hGm, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum h4

/-- The constants `1 + 1 / (k + 1)` used to pass to the limit. -/
private lemma tendsto_one_add_pow (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (((1 + (k + 1 : NNReal)⁻¹ : NNReal)) : ℝ≥0∞) ^ m) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ (1 + (k + 1 : NNReal)⁻¹ : NNReal)) atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  rw [add_zero] at h
  simpa using ENNReal.Tendsto.pow (n := m) (ENNReal.tendsto_coe.2 h)

/-- An inequality up to the factors `(1 + 1 / (k + 1)) ^ m` is an inequality. -/
private lemma le_of_forall_le_one_add_pow_mul {a b : ℝ≥0∞} (m : ℕ)
    (h : ∀ k : ℕ, a ≤ (((1 + (k + 1 : NNReal)⁻¹ : NNReal)) : ℝ≥0∞) ^ m * b) : a ≤ b := by
  have hlim := ENNReal.Tendsto.mul_const (b := b) (tendsto_one_add_pow m) (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  exact ge_of_tendsto' hlim h

/-- The inner integral is measurable if there are no critical points. -/
private lemma aemeasurable_lintegral_level_of_ne_zero {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    AEMeasurable (fun t : ℝ ↦ ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M) volume := by
  have hr : ∀ k : ℕ, 1 < (1 + (k + 1 : NNReal)⁻¹ : NNReal) := fun k ↦
    lt_add_of_pos_right _ (by positivity)
  choose G hGm h1 h2 _ _ using fun k ↦ exists_approx hU hu hcrit hf (hr k)
  refine aemeasurable_of_tendsto_metrizable_ae' hGm (ae_of_all _ fun t ↦ ?_)
  set J := ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M
  have hc := tendsto_one_add_pow (finrank ℝ E - 1)
  have hlow : Tendsto (fun k : ℕ ↦
      J / (((1 + (k + 1 : NNReal)⁻¹ : NNReal)) : ℝ≥0∞) ^ (finrank ℝ E - 1)) atTop (𝓝 J) := by
    simpa using ENNReal.Tendsto.const_div (a := J) hc (Or.inl ENNReal.one_ne_top)
  have hup := ENNReal.Tendsto.mul_const (b := J) hc (Or.inl one_ne_zero)
  rw [one_mul] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun k ↦ ENNReal.div_le_of_le_mul' (h1 k t)) fun k ↦ h2 k t

/-- The coarea formula on an open set without critical points. -/
private lemma lintegral_mul_enorm_mgradient_eq_of_ne_zero {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      ∫⁻ t : ℝ, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M := by
  set n := finrank ℝ E
  have hr : ∀ k : ℕ, 1 < (1 + (k + 1 : NNReal)⁻¹ : NNReal) := fun k ↦
    lt_add_of_pos_right _ (by positivity)
  choose G _ h1 h2 h3 h4 using fun k ↦ exists_approx hU hu hcrit hf (hr k)
  refine le_antisymm (le_of_forall_le_one_add_pow_mul ((n + 1) + (n - 1)) fun k ↦ ?_)
    (le_of_forall_le_one_add_pow_mul ((n - 1) + (n + 1)) fun k ↦ ?_)
  · rw [pow_add, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    exact (h3 k).trans (mul_le_mul_right (lintegral_mono (h2 k)) _)
  · rw [pow_add, mul_assoc]
    refine (lintegral_mono (h1 k)).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    exact mul_le_mul_right (h4 k) _

/-- The coarea formula over the regular points of the levels: for `u` of class `C¹` on the open set
`U` and `f ≥ 0` measurable, `∫_U f |∇u| dVol` is the integral in `t` of the integrals of `f` over
the points of `U ∩ {u = t}` with `∇u ≠ 0`. -/
theorem lintegral_mul_enorm_mgradient_eq_lintegral_setOf_ne_zero {u : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      ∫⁻ t : ℝ, ∫⁻ x in {x ∈ U | mgradient I u x ≠ 0} ∩ u ⁻¹' {t}, f x
        ∂hypersurfaceMeasure I M := by
  set V := {x ∈ U | mgradient I u x ≠ 0}
  have hV : IsOpen V := isOpen_setOf_mgradient_ne_zero hU hu
  rw [← lintegral_mul_enorm_mgradient_eq_of_ne_zero hV (hu.mono (sep_subset _ _))
      (fun x hx ↦ hx.2) hf,
    ← lintegral_indicator hU.measurableSet, ← lintegral_indicator hV.measurableSet]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : mgradient I u x = 0
  · simp [indicator, hx]
  · have h : x ∈ V ↔ x ∈ U := and_iff_left hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem (h.2 hxU)]
    · rw [indicator_of_notMem hxU, indicator_of_notMem (mt h.1 hxU)]

omit [I.Boundaryless] [SecondCountableTopology M] in
/-- The critical points in an almost isometric chart are a null set of almost every level. -/
private lemma ae_critical_inter_source {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) {r : NNReal}
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (hsmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ φ.symm φ.target)
    (hl' : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      LipschitzOnWith r φ.symm φ.target)
    (hgrad : ∀ x ∈ φ.source, MDifferentiableAt I 𝓘(ℝ) u x →
      ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ≤ r * ‖mgradient I u x‖ₑ) :
    ∀ᵐ t : ℝ, hypersurfaceMeasure I M
      ({x ∈ U | mgradient I u x = 0} ∩ φ.source ∩ u ⁻¹' {t}) = 0 := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
  · -- in dimension zero the chart has at most one point
    have hsub : φ.source.Subsingleton := fun x hx y hy ↦ φ.injOn hx hy <| by
      ext i
      exact (h0 ▸ i).elim0
    rcases φ.source.eq_empty_or_nonempty with he | ⟨p, hp⟩
    · simp [he]
    · filter_upwards [Measure.ae_ne volume (u p)] with t ht
      have : {x ∈ U | mgradient I u x = 0} ∩ φ.source ∩ u ⁻¹' {t} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ ht (hsub hp hx.1.2 ▸ hx.2).symm
      rw [this, measure_empty]
  · set S := φ.target ∩ φ.symm ⁻¹' {x ∈ U | mgradient I u x = 0}
    have hd : ∀ y ∈ S, HasFDerivWithinAt (u ∘ φ.symm) (0 : _ →L[ℝ] ℝ) S y := fun y hy ↦ by
      have h1 := (hsmooth.contMDiffAt (φ.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
      have h2 := (hu.contMDiffAt (hU.mem_nhds hy.2.1)).mdifferentiableAt one_ne_zero
      have h3 := hgrad (φ.symm y) (φ.map_target hy.1) h2
      rw [φ.right_inv hy.1, hy.2.2, eNorm_zero, mul_zero, nonpos_iff_eq_zero, ← ofReal_norm,
        ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h3
      exact h3 ▸ (h2.comp y h1).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    have hcrit :=
      Measure.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_hasFDerivWithinAt_zero
      (volume : Measure ℝ) hd (by rwa [finrank_self, finrank_euclideanSpace_fin])
    filter_upwards [hcrit] with t ht
    rw [finrank_euclideanSpace_fin, finrank_self] at ht
    have hsub : {x ∈ U | mgradient I u x = 0} ∩ φ.source ∩ u ⁻¹' {t} ⊆
        φ.symm '' (S ∩ (u ∘ φ.symm) ⁻¹' {t}) := fun x hx ↦
      ⟨φ x, ⟨⟨φ.map_source hx.1.2, mem_preimage.2 ((φ.left_inv hx.1.2).symm ▸ hx.1.1)⟩,
        mem_preimage.2 ((congrArg u (φ.left_inv hx.1.2)).trans hx.2)⟩, φ.left_inv hx.1.2⟩
    refine measure_mono_null hsub (le_antisymm ?_ zero_le)
    have hS' : S ∩ (u ∘ φ.symm) ⁻¹' {t} ⊆ φ.target := inter_subset_left.trans inter_subset_left
    refine ((hl'.mono hS').euclideanHausdorffMeasure_image_le _).trans ?_
    rw [ht, mul_zero]

/-- **Almost every level is regular up to a null set**: for `u` of class `C¹` on the open set `U`,
the critical points of `u` in `U` are a null set of the level `{u = t}` for the hypersurface
measure, for almost every `t`. -/
theorem ae_hypersurfaceMeasure_setOf_mgradient_eq_zero_inter_preimage_eq_zero {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) :
    ∀ᵐ t : ℝ, hypersurfaceMeasure I M ({x ∈ U | mgradient I u x = 0} ∩ u ⁻¹' {t}) = 0 := by
  choose φ hp _ hsmooth _ hl' hgrad using fun p : M ↦
    exists_chart_lipschitzOnWith (I := I) p (r := 2) one_lt_two
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.countable_cover_nhds
    fun p ↦ (φ p).open_source.mem_nhds (hp p)
  filter_upwards [(ae_ball_iff hT).2 fun p _ ↦ ae_critical_inter_source hU hu (φ p) (hsmooth p)
    (hl' p) fun x hx h ↦ (hgrad p u x hx h).2] with t ht
  refine measure_mono_null (fun x hx ↦ ?_) ((measure_biUnion_null_iff hT).2 ht)
  obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.1 (hTU.symm ▸ mem_univ x)
  exact mem_iUnion₂.2 ⟨p, hpT, ⟨hx.1, hxp⟩, hx.2⟩

/-- On almost every level the critical points do not contribute to the integrals. -/
theorem ae_setLIntegral_setOf_mgradient_ne_zero_inter_preimage {u : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (f : M → ℝ≥0∞) :
    ∀ᵐ t : ℝ, ∫⁻ x in {x ∈ U | mgradient I u x ≠ 0} ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M =
      ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M := by
  filter_upwards [ae_hypersurfaceMeasure_setOf_mgradient_eq_zero_inter_preimage_eq_zero hU hu]
    with t ht
  refine setLIntegral_congr (ae_eq_set.2 ⟨?_, measure_mono_null (fun x hx ↦ ?_) ht⟩)
  · rw [sdiff_eq_empty.2 (inter_subset_inter_left _ (sep_subset _ _)), measure_empty]
  · exact ⟨⟨hx.1.1, by_contra fun h ↦ hx.2 ⟨⟨hx.1.1, h⟩, hx.1.2⟩⟩, hx.1.2⟩

/-- **The coarea formula** on a Riemannian manifold: for `u` of class `C¹` on the open set `U` and
`f ≥ 0` measurable, `∫_U f |∇u| dVol = ∫ (∫_{U ∩ {u = t}} f dℋⁿ⁻¹) dt`. The function `u` may have
critical points: they are a null set of almost every level
(`ae_hypersurfaceMeasure_setOf_mgradient_eq_zero_inter_preimage_eq_zero`). -/
theorem lintegral_mul_enorm_mgradient_eq {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      ∫⁻ t : ℝ, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M :=
  (lintegral_mul_enorm_mgradient_eq_lintegral_setOf_ne_zero hU hu hf).trans
    (lintegral_congr_ae (ae_setLIntegral_setOf_mgradient_ne_zero_inter_preimage hU hu f))

/-- The inner integral in the coarea formula is an a.e.-measurable function of the level. -/
theorem aemeasurable_lintegral_level {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) {f : M → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun t : ℝ ↦ ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M) volume :=
  (aemeasurable_lintegral_level_of_ne_zero (isOpen_setOf_mgradient_ne_zero hU hu)
    (hu.mono fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) hf).congr
    (ae_setLIntegral_setOf_mgradient_ne_zero_inter_preimage hU hu f)

end AnalysisToolkit.RiemannianManifold
