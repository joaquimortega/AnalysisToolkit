/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.HeatError
public import AnalysisToolkit.Manifold.Spectral.HeatModel

/-!
# The cut-off Gaussian function in a chart

For a chart `φ` at `p`, a cut-off function `χ` and a point `y` of the chart, the estimates for
`chartGaussian I p y χ s = χ (φ · - y) Γ_s (φ · - y)`, where `Γ_s` is the Gaussian function with
the metric frozen at `y`, as an approximate solution of the heat equation on `M`. They are put
together in `AnalysisToolkit.Manifold.Spectral.ApproxHeatKernel`.

## Main results

* `integral_abs_chartHeatError_le`, `integral_sq_chartHeatError_le`: `L¹` and `L²` bounds of
  `(∂_s - Δ) chartGaussian`.
* `tendsto_integral_mul_chartGaussian`: `chartGaussian` is an approximate identity.
* `abs_integral_sq_chartGaussian_sub_le`: the `L²` norm of `chartGaussian`.

**Provenance.** Second part of `BeurlingLandau/Manifold/HeatTest.lean` of MR2956935 (same author,
Apache-2.0); auxiliary lemmas renamed and made public.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral.HeatParametrix

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable {p : M}

variable {r : ℝ} {χ : E → ℝ} {y : E}

/-- The cut-off Gaussian function read in the chart at `p`: `χ (φ z - y) Γ_s (φ z - y)` on the
domain of `φ`, and `0` elsewhere, where `Γ_s` is the Gaussian function with the metric frozen at
`y`. -/
noncomputable def chartGaussian (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) : M → ℝ :=
  chartLift I p y fun v ↦ χ v * gaussian (finBasis ℝ E) (chartGram I p y) s v

/-- The time derivative of `chartGaussian`. -/
noncomputable def chartGaussianDeriv (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) : M → ℝ :=
  chartLift I p y fun v ↦ χ v * gaussianDeriv (finBasis ℝ E) (chartGram I p y) s v

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartGaussian` is smooth in the space variable. -/
lemma contMDiff_chartGaussian (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) (s : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (chartGaussian I p y χ s) :=
  contMDiff_chartLift hballt (hχ.mul_eq_zero _) (hχ.contDiff.mul (contDiff_gaussian _ _))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartGaussian` and its time derivative are continuous in `(s, z)`. -/
lemma continuousOn_chartGaussian (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) :
    ContinuousOn (fun q : ℝ × M ↦ chartGaussian I p y χ q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun q : ℝ × M ↦ chartGaussianDeriv I p y χ q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hχj : ContinuousOn (fun q : ℝ × E ↦ χ q.2) (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (hχ.contDiff.continuous.comp continuous_snd).continuousOn
  have h := continuousOn_gaussian_family (e := finBasis ℝ E) (chartGram I p y)
  exact ⟨continuousOn_chartLift hballt (fun s ↦ hχ.mul_eq_zero _) (hχj.mul h.1),
    continuousOn_chartLift hballt (fun s ↦ hχ.mul_eq_zero _) (hχj.mul h.2)⟩

omit [T2Space M] [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartGaussianDeriv` is the time derivative of `chartGaussian`. -/
lemma hasDerivAt_chartGaussian {s : ℝ} (hs : 0 < s) (x : M) :
    HasDerivAt (fun s ↦ chartGaussian I p y χ s x) (chartGaussianDeriv I p y χ s x) s := by
  by_cases hx : x ∈ (extChartAt I p).source
  · simp only [chartGaussian, chartGaussianDeriv, chartLift, Set.indicator_of_mem hx]
    exact (hasDerivAt_gaussian _ hs _).const_mul _
  · simp only [chartGaussian, chartGaussianDeriv, chartLift, Set.indicator_of_notMem hx]
    exact hasDerivAt_const _ _

omit [T2Space M] [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartGaussian` is nonnegative. -/
lemma chartGaussian_nonneg (hχ : IsChartCutoff r χ) {s : ℝ} (hs : 0 < s) (x : M) :
    0 ≤ chartGaussian I p y χ s x := by
  by_cases hx : x ∈ (extChartAt I p).source
  · simp only [chartGaussian, chartLift, Set.indicator_of_mem hx]
    exact mul_nonneg (hχ.nonneg _) (gaussian_nonneg _ hs _)
  · simp only [chartGaussian, chartLift, Set.indicator_of_notMem hx, le_refl]

omit [T2Space M] [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The bound `chartGaussian ≤ C s^{-n/2}`. -/
lemma chartGaussian_le (hχ : IsChartCutoff r χ)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hΓ : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartGram I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {s : ℝ} (hs : 0 < s) (x : M) :
    chartGaussian I p y χ s x ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) := by
  have hΓ0 := gaussian_nonneg (e := finBasis ℝ E) (chartGram I p y) hs
  by_cases hx : x ∈ (extChartAt I p).source
  swap
  · simp only [chartGaussian, chartLift, Set.indicator_of_notMem hx]
    positivity
  simp only [chartGaussian, chartLift, Set.indicator_of_mem hx]
  refine (mul_le_of_le_one_left (hΓ0 _) (hχ.le_one _)).trans ((hΓ s hs _).trans ?_)
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_mul, neg_div]
  exact neg_nonpos.2 (by positivity)

omit [T2Space M] [I.Boundaryless] in
/-- The integral of `chartGaussian` is bounded uniformly in `s`. -/
lemma integral_chartGaussian_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    (hApos : (chartGram I p y).PosDef) {R m : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ U, chartDensity I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartDensity I p y) {s : ℝ} (hs : 0 < s) :
    ∫ x, chartGaussian I p y χ s x ∂riemannianVolume I M ≤ R / m := by
  set A := chartGram I p y
  have hΓ0 := gaussian_nonneg (e := finBasis ℝ E) A hs
  have hΓint := integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρA : chartDensity I p y = √A.det := chartVolumeDensity_def p _
  have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
    (hχ.mul_eq_zero (gaussian (finBasis ℝ E) A s)) (F := id) rfl (fun _ ↦ 1)
  simp only [one_mul, id] at h
  rw [chartGaussian, h]
  refine (setIntegral_le_of_le hUm (k := fun x ↦ R * gaussian (finBasis ℝ E) A s (x - y))
    (fun x ↦ mul_nonneg hR0 (hΓ0 _)) ((hΓint.1.comp_sub_right y).const_mul R)
    (fun x _ ↦ mul_nonneg (chartDensity_nonneg x) (mul_nonneg (hχ.nonneg _) (hΓ0 _)))
    fun x hx ↦ mul_le_mul (hρR x hx) (mul_le_of_le_one_left (hΓ0 _) (hχ.le_one _))
      (mul_nonneg (hχ.nonneg _) (hΓ0 _)) hR0).trans ?_
  rw [integral_const_mul, integral_sub_right_eq_self (gaussian (finBasis ℝ E) A s) y, hΓint.2,
    ← hρA, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hρy) hR0

/-- The error `(∂_s - Δ) chartGaussian` of `chartGaussian` in the heat equation. -/
noncomputable def chartHeatError (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) (z : M) : ℝ :=
  chartGaussianDeriv I p y χ s z - laplaceBeltrami I (chartGaussian I p y χ s) z

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The support of the error lies over the support of the cut-off function. -/
lemma mem_of_chartHeatError_ne_zero (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) {s : ℝ} {z : M}
    (hz : chartHeatError I p y χ s z ≠ 0) :
    z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ Metric.closedBall y (2 * r) := by
  by_cases hzS : z ∈ (extChartAt I p).symm '' Metric.closedBall y (2 * r)
  · obtain ⟨x, hx, rfl⟩ := hzS
    refine ⟨(extChartAt I p).map_target (hballt hx), ?_⟩
    rwa [(extChartAt I p).right_inv (hballt hx)]
  · have hS := isClosed_image_closedBall (I := I) (p := p) hballt
    have h1 : chartGaussian I p y χ s =ᶠ[𝓝 z] 0 :=
      chartLift_eventuallyEq_zero (hχ.mul_eq_zero _) hzS hS
    have h2 : chartGaussianDeriv I p y χ s =ᶠ[𝓝 z] 0 :=
      chartLift_eventuallyEq_zero (hχ.mul_eq_zero _) hzS hS
    have h3 : laplaceBeltrami I (chartGaussian I p y χ s) z = 0 :=
      laplaceBeltrami_eq_zero_of_notMem_tsupport I (notMem_tsupport_iff_eventuallyEq.2 h1)
    exact absurd (by simp only [chartHeatError, h3, h2.eq_of_nhds, Pi.zero_apply, sub_zero]) hz

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise bound of the error, from the chart formula for the Laplacian. -/
lemma abs_chartHeatError_le (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target)
    {b : E → Fin (finrank ℝ E) → ℝ}
    (hlap : ∀ x ∈ (extChartAt I p).target, ∀ f : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x) →
        laplaceBeltrami I f ((extChartAt I p).symm x) =
          ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) i j *
            fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) u (finBasis ℝ E j)) x
              (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ (f ∘ (extChartAt I p).symm) x (finBasis ℝ E j))
    {s : ℝ} {x : E} (hx : x ∈ (extChartAt I p).target) {B : ℝ}
    (hB : |χ (x - y) * gaussianDeriv (finBasis ℝ E) (chartGram I p y) s (x - y) -
        (∑ i, ∑ j, (chartGram I p x)⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ
              (fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartGram I p y) s (u - y)) z
              (finBasis ℝ E j)) x (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ
            (fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartGram I p y) s (u - y)) x
            (finBasis ℝ E j))| ≤ B) :
    |chartHeatError I p y χ s ((extChartAt I p).symm x)| ≤ B := by
  set F : E → ℝ := fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartGram I p y) s (u - y)
  have h1 : (chartGaussian I p y χ s ∘ (extChartAt I p).symm) =ᶠ[𝓝 x] F :=
    chartLift_comp_eventuallyEq hx
  have h2 : ∀ j, (fun u ↦ fderiv ℝ (chartGaussian I p y χ s ∘ (extChartAt I p).symm) u
      (finBasis ℝ E j)) =ᶠ[𝓝 x] fun u ↦ fderiv ℝ F u (finBasis ℝ E j) := fun j ↦ by
    filter_upwards [h1.eventuallyEq_nhds] with u hu
    rw [hu.fderiv_eq]
  have h3 := hlap x hx (chartGaussian I p y χ s)
    (((contMDiff_chartGaussian hχ hballt s).of_le
      (by exact WithTop.coe_le_coe.2 le_top)).contMDiffAt)
  have h4 : chartGaussianDeriv I p y χ s ((extChartAt I p).symm x) =
      χ (x - y) * gaussianDeriv (finBasis ℝ E) (chartGram I p y) s (x - y) :=
    chartLift_symm hx
  have h5 : Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) =
      (chartGram I p x)⁻¹ :=
    Riemannian.Tensor.chartInvGramMatrix_def (I := I) p ((extChartAt I p).symm x)
  have h6 : ∀ j, fderiv ℝ (fun u ↦ fderiv ℝ (chartGaussian I p y χ s ∘ (extChartAt I p).symm) u
      (finBasis ℝ E j)) x = fderiv ℝ (fun u ↦ fderiv ℝ F u (finBasis ℝ E j)) x :=
    fun j ↦ (h2 j).fderiv_eq
  simp only [chartHeatError, h3, h4, h5, h1.fderiv_eq, h6]
  exact hB

omit [I.Boundaryless] in
/-- The `L¹` norm of the error is `O(s^{-1/2})`. -/
lemma integral_abs_chartHeatError_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    {R cE CE : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartDensity I p x ≤ R) (hcE : 0 < cE)
    (hCE : 0 < CE)
    {s : ℝ} (hs : 0 < s)
    (herr : ∀ x ∈ U, |chartHeatError I p y χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - y‖ ^ 2 / s)) :
    ∫ z, |chartHeatError I p y χ s z| ∂riemannianVolume I M ≤
      R * CE * gaussianMass E cE * s ^ (-(1 : ℝ) / 2) := by
  have hballt := hball.trans hUt
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt fun z hz ↦
    ⟨(mem_of_chartHeatError_ne_zero hχ hballt (abs_ne_zero.1 hz)).1,
      hball (mem_of_chartHeatError_ne_zero hχ hballt (abs_ne_zero.1 hz)).2⟩]
  obtain ⟨hi, hv⟩ := integral_scaled_exp (E := E) hcE hs
  have hi' := (hi.comp_sub_right y).const_mul (R * CE * s ^ (-(1 : ℝ) / 2))
  refine (setIntegral_le_of_le hUm (fun x ↦ by positivity) hi' (fun x _ ↦
    mul_nonneg (chartDensity_nonneg x) (abs_nonneg _)) fun x hx ↦ ?_).trans_eq ?_
  · refine (mul_le_mul (hρR x hx) (herr x hx) (abs_nonneg _) hR0).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-cE * ‖v‖ ^ 2 / s)) y, hv]
    ring

omit [I.Boundaryless] in
/-- The square of the `L²` norm of the error is `O(s^{-1-n/2})`. -/
lemma integral_sq_chartHeatError_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    {R cE CE : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartDensity I p x ≤ R) (hcE : 0 < cE)
    {s : ℝ} (hs : 0 < s)
    (herr : ∀ x ∈ U, |chartHeatError I p y χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - y‖ ^ 2 / s)) :
    ∫ z, chartHeatError I p y χ s z ^ 2 ∂riemannianVolume I M ≤
      R * CE ^ 2 * gaussianMass E (2 * cE) * s ^ (-1 - (finrank ℝ E : ℝ) / 2) := by
  have hballt := hball.trans hUt
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt fun z hz ↦
    ⟨(mem_of_chartHeatError_ne_zero hχ hballt (ne_zero_pow two_ne_zero hz)).1,
      hball (mem_of_chartHeatError_ne_zero hχ hballt (ne_zero_pow two_ne_zero hz)).2⟩]
  obtain ⟨hi, hv⟩ := integral_scaled_exp (E := E) (show 0 < 2 * cE by positivity) hs
  have hi' := (hi.comp_sub_right y).const_mul (R * CE ^ 2 * s ^ (-1 - (finrank ℝ E : ℝ) / 2))
  refine (setIntegral_le_of_le hUm (fun x ↦ by positivity) hi' (fun x _ ↦
    mul_nonneg (chartDensity_nonneg x) (sq_nonneg _)) fun x hx ↦ ?_).trans_eq ?_
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) (herr x hx) 2
    rw [sq_abs] at h1
    refine (mul_le_mul (hρR x hx) h1 (sq_nonneg _) hR0).trans_eq ?_
    have h2 : (s ^ (-(1 : ℝ) / 2)) ^ 2 * s ^ (-(finrank ℝ E : ℝ) / 2) =
        s ^ (-1 - (finrank ℝ E : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (-cE * ‖x - y‖ ^ 2 / s) ^ 2 =
        Real.exp (-(2 * cE) * ‖x - y‖ ^ 2 / s) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← h2, ← h3]
    ring
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(2 * cE) * ‖v‖ ^ 2 / s)) y, hv]
    ring

omit [T2Space M] [I.Boundaryless] in
/-- The integral of `f` against `chartGaussian` is an integral against the Gaussian function. -/
lemma integral_mul_chartGaussian (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U) (f : M → ℝ)
    (s : ℝ) :
    ∫ z, f z * chartGaussian I p y χ s z ∂riemannianVolume I M =
      ∫ x, U.indicator (fun x ↦ chartDensity I p x * (χ (x - y) * f ((extChartAt I p).symm x))) x *
        gaussian (finBasis ℝ E) (chartGram I p y) s (x - y) ∂(finBasis ℝ E).addHaar := by
  have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
    (hχ.mul_eq_zero (gaussian (finBasis ℝ E) (chartGram I p y) s)) (F := id) rfl f
  simp only [id] at h
  rw [chartGaussian, h, ← integral_indicator hUm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ U
  · beta_reduce
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    ring
  · beta_reduce
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A bounded function that is continuous at `y` differs from its value at `y` by at most
`ε + L |x - y|`. -/
private lemma exists_abs_sub_le_add_mul_norm {Φ : E → ℝ} {M : ℝ} (hM : ∀ x, |Φ x| ≤ M) {y : E}
    (hc : ContinuousAt Φ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |Φ x - Φ y| ≤ ε + L * ‖x - y‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε hε
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  refine ⟨2 * M / δ, by positivity, fun x ↦ ?_⟩
  rcases lt_or_ge ‖x - y‖ δ with hx | hx
  · have h1 := h (x := x) (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at h1
    exact h1.le.trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 2 * M ≤ 2 * M / δ * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have h2 := (abs_sub _ _).trans (add_le_add (hM x) (hM y))
    linarith

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The weight `ρ χ f` of `integral_mul_chartGaussian` differs from its value `ρ(y) f(φ⁻¹ y)` at
`y` by at most `ε + B |x - y|`. -/
private lemma exists_abs_indicator_sub_le_add_mul_norm (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartDensity I p x ≤ R)
    {f : M → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      |(Metric.closedBall (extChartAt I p p) (4 * r)).indicator (fun x ↦
          chartDensity I p x * (χ (x - y) * f ((extChartAt I p).symm x))) x -
        chartDensity I p y * f ((extChartAt I p).symm y)| ≤ ε + B * ‖x - y‖ := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  have hρ0 := chartDensity_nonneg (I := I) (p := p)
  have hρs := contDiffOn_chartDensity (I := I) (p := p)
  have hχc := hχ.contDiff.continuous
  obtain ⟨Fb, hFb⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn hf.continuousOn
  have hFb' : ∀ z, |f z| ≤ Fb := fun z ↦ hFb z (Set.mem_univ z)
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb' p)
  set Φ : E → ℝ := U.indicator fun x ↦
    chartDensity I p x * (χ (x - y) * f ((extChartAt I p).symm x)) with hΦ
  have hyt := (isOpen_extChartAt_target (I := I) p).mem_nhds (hUt hyU)
  have hyU' : U ∈ 𝓝 y := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds y (show 0 < 2 * r by positivity)) ?_
    exact hball
  have hcont : ContinuousAt Φ y := by
    refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem hyU' fun x hx ↦
      (Set.indicator_of_mem hx _).symm)
    exact (hρs.continuousOn.continuousAt hyt).mul
      ((hχc.comp (continuous_id.sub continuous_const)).continuousAt.mul
        (hf.continuousAt.comp ((continuousOn_extChartAt_symm p).continuousAt hyt)))
  have hΦb : ∀ x, |Φ x| ≤ R * Fb := by
    intro x
    by_cases hx : x ∈ U
    · rw [hΦ, Set.indicator_of_mem hx, abs_mul, abs_mul, abs_of_nonneg (hρ0 x),
        abs_of_nonneg (hχ.nonneg _)]
      exact mul_le_mul (hρR x hx)
        ((mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one _)).trans (hFb' _))
        (mul_nonneg (hχ.nonneg _) (abs_nonneg _)) hR0
    · rw [hΦ, Set.indicator_of_notMem hx, abs_zero]
      positivity
  set a : ℝ := chartDensity I p y * f ((extChartAt I p).symm y)
  have hΦy : Φ y = a := by
    rw [hΦ, Set.indicator_of_mem hyU, sub_self, hχ.eq_one 0 (by rw [norm_zero]; exact hr.le),
      one_mul]
  obtain ⟨B, hB0, hpt⟩ := exists_abs_sub_le_add_mul_norm hΦb hcont hε
  rw [hΦy] at hpt
  exact ⟨B, hB0, hpt⟩

omit [T2Space M] [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The integral of the Gaussian function of the matrix of the metric at `y` is `1 / ρ(y)`. -/
private lemma integral_gaussian_chartGram (hy : y ∈ (extChartAt I p).target) {s : ℝ} (hs : 0 < s) :
    Integrable (gaussian (finBasis ℝ E) (chartGram I p y) s) (finBasis ℝ E).addHaar ∧
      ∫ v, gaussian (finBasis ℝ E) (chartGram I p y) s v ∂(finBasis ℝ E).addHaar =
        (chartDensity I p y)⁻¹ := by
  rw [show chartDensity I p y = √(chartGram I p y).det from chartVolumeDensity_def p _]
  exact integral_gaussian (e := finBasis ℝ E) (posDef_chartGram hy) hs

omit [T2Space M] in
/-- `chartGaussian` is an approximate identity at the point `φ⁻¹ y` as `s → 0`. -/
lemma tendsto_integral_mul_chartGaussian (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R m A1 c0 C0 : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartDensity I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartDensity I p y)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (hΓle : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartGram I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun s ↦ ∫ x, f x * chartGaussian I p y χ s x ∂riemannianVolume I M) (𝓝[>] 0)
      (𝓝 (f ((extChartAt I p).symm y))) := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  set A := chartGram I p y
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  have hΓ0 : ∀ s, 0 < s → ∀ v, 0 ≤ Γ s v := fun s hs v ↦ gaussian_nonneg A hs v
  have hΓint : ∀ s, 0 < s → Integrable (Γ s) (finBasis ℝ E).addHaar ∧
      ∫ v, Γ s v ∂(finBasis ℝ E).addHaar = (chartDensity I p y)⁻¹ := fun s hs ↦
    integral_gaussian_chartGram (hUt hyU) hs
  have hρyy : 0 < chartDensity I p y := hm0.trans_le hρy
  have hρc : ContinuousOn (chartDensity I p) U :=
    (contDiffOn_chartDensity (I := I) (p := p)).continuousOn.mono hUt
  have hχc := hχ.contDiff.continuous
  set Φ : E → ℝ := U.indicator fun x ↦
    chartDensity I p x * (χ (x - y) * f ((extChartAt I p).symm x))
  have hΦm : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar := by
    refine (aestronglyMeasurable_indicator_iff hUm).2
      (ContinuousOn.aestronglyMeasurable ?_ hUm)
    exact hρc.mul ((hχc.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hf.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hUt)))
  have hI : ∀ s, ∫ z, f z * chartGaussian I p y χ s z ∂riemannianVolume I M =
      ∫ x, Φ x * Γ s (x - y) ∂(finBasis ℝ E).addHaar := fun s ↦
    integral_mul_chartGaussian hχ hUm hUt hball f s
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε * m / 2 with hε'
  have : 0 < ε' := by positivity
  set a : ℝ := chartDensity I p y * f ((extChartAt I p).symm y) with ha
  obtain ⟨B, hB0, hpt⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |Φ x - a| ≤ ε' + B * ‖x - y‖ :=
    exists_abs_indicator_sub_le_add_mul_norm hχ hr hUt hy hball hR0 hρR hf this
  have htend : Tendsto (fun s : ℝ ↦ B * (A1 * √s)) (𝓝[>] 0) (𝓝 0) := by
    exact ((by fun_prop : Continuous fun s : ℝ ↦ B * (A1 * √s)).tendsto' 0 0 (by simp)
      ).mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with s h1 hs
  replace hs : 0 < s := hs
  obtain ⟨hmi, hmv⟩ := hmom s hs (Γ s) (contDiff_gaussian A s).continuous (hΓ0 s hs) (hΓle s hs)
  have h2 := abs_integral_mul_sub_le (hΓ0 s hs) (hΓint s hs).1 hmi hΦm (y := y) hpt
  have h3 : a * (chartDensity I p y)⁻¹ = f ((extChartAt I p).symm y) := by
    rw [ha]
    field_simp
  rw [(hΓint s hs).2, h3, ← hI] at h2
  refine (Real.dist_eq _ _).trans_lt (h2.trans_lt ?_)
  have h4 : ε' * (chartDensity I p y)⁻¹ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hρy) this.le).trans_eq ?_
    rw [hε']
    field_simp
  have h5 := mul_le_mul_of_nonneg_left hmv hB0
  linarith

omit [T2Space M] [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The density `ρ χ²` of the square of the cut-off Gaussian differs from `ρ (y)` by `O(|x - y|)`.
-/
private lemma abs_indicator_chartDensity_mul_sq_sub_le (hχ : IsChartCutoff r χ) (hr : 0 < r) {c : E}
    (hy : y ∈ Metric.closedBall c r) {R L : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall c (4 * r), chartDensity I p x ≤ R) (hL0 : 0 ≤ L)
    (hρL : ∀ x ∈ Metric.closedBall c (4 * r), ∀ z ∈ Metric.closedBall c (4 * r),
      |chartDensity I p x - chartDensity I p z| ≤ L * ‖x - z‖) (x : E) :
    |(Metric.closedBall c (4 * r)).indicator (fun x ↦ chartDensity I p x * χ (x - y) ^ 2) x -
      chartDensity I p y| ≤ (L + 2 * R / r) * ‖x - y‖ := by
  set U := Metric.closedBall c (4 * r) with hU
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  have hyc : ‖y - c‖ ≤ r := by rwa [← dist_eq_norm]
  have hρ0 := chartDensity_nonneg (I := I) (p := p)
  have hfar : r ≤ ‖x - y‖ → 2 * R ≤ (L + 2 * R / r) * ‖x - y‖ := fun h ↦ by
    have h1 : 2 * R ≤ 2 * R / r * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_add_of_nonneg_left hL0
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    rcases le_or_gt ‖x - y‖ r with h | h
    · rw [hχ.eq_one _ h, one_pow, mul_one]
      refine (hρL x hx y hyU).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact le_add_of_nonneg_right (by positivity)
    · refine le_trans ?_ (hfar h.le)
      have h1 : chartDensity I p x * χ (x - y) ^ 2 ≤ R :=
        (mul_le_of_le_one_right (hρ0 x) (pow_le_one₀ (hχ.nonneg _) (hχ.le_one _))).trans
          (hρR x hx)
      have h2 : 0 ≤ chartDensity I p x * χ (x - y) ^ 2 := mul_nonneg (hρ0 x) (sq_nonneg _)
      have h3 := hρR y hyU
      have := hρ0 y
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg (hρ0 _)]
    have h1 : r ≤ ‖x - y‖ := by
      rw [hU, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      have := norm_sub_le_norm_sub_add_norm_sub x y c
      linarith
    refine le_trans ?_ (hfar h1)
    have := hρR y hyU
    linarith

omit [T2Space M] [I.Boundaryless] in
/-- `(8πs)^{n/2} ∫ g²` for `g = chartGaussian` as an integral in the chart against the Gaussian
function of time `s / 2`. -/
private lemma integral_sq_chartGaussian (hχ : IsChartCutoff r χ)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {s : ℝ} (hs : 0 < s) :
    (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
      ∫ z, chartGaussian I p y χ s z ^ 2 ∂riemannianVolume I M =
      ∫ x, (Metric.closedBall (extChartAt I p p) (4 * r)).indicator
          (fun x ↦ chartDensity I p x * χ (x - y) ^ 2) x *
        gaussian (finBasis ℝ E) (chartGram I p y) (s / 2) (x - y) ∂(finBasis ℝ E).addHaar := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  set A := chartGram I p y
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  -- unfold `Γ`
  change _ = ∫ x, U.indicator (fun x ↦ chartDensity I p x * χ (x - y) ^ 2) x *
    Γ (s / 2) (x - y) ∂(finBasis ℝ E).addHaar
  set Φ : E → ℝ := U.indicator fun x ↦ chartDensity I p x * χ (x - y) ^ 2 with hΦ
  have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
    (hχ.mul_eq_zero (Γ s)) (F := fun t ↦ t ^ 2) (zero_pow two_ne_zero) (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [chartGaussian, h, ← integral_indicator hUm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ U
  swap
  · simp only [hΦ]
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, mul_zero]
  have h1 : Γ s (x - y) ^ 2 =
      (8 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) * Γ (s / 2) (x - y) := gaussian_sq A hs _
  have h2 : (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
      (8 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
  simp only [hΦ]
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_pow, h1]
  linear_combination (chartDensity I p x * χ (x - y) ^ 2 * Γ (s / 2) (x - y)) * h2

omit [T2Space M] [I.Boundaryless] in
/-- The square of the `L²` norm of `chartGaussian` is `(8πs)^{-n/2} (1 + O(√s))`. -/
lemma abs_integral_sq_chartGaussian_sub_le (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R L A1 c0 C0 : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartDensity I p x ≤ R)
    (hρy : 0 < chartDensity I p y) (hL0 : 0 ≤ L)
    (hρL : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      ∀ z ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        |chartDensity I p x - chartDensity I p z| ≤ L * ‖x - z‖)
    (hA10 : 0 ≤ A1)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (hΓle : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartGram I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {s : ℝ} (hs : 0 < s) :
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ x, chartGaussian I p y χ s x ^ 2 ∂riemannianVolume I M - 1| ≤
      (L + 2 * R / r) * A1 * √s := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  set A := chartGram I p y
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  have hΓ0 : ∀ s, 0 < s → ∀ v, 0 ≤ Γ s v := fun s hs v ↦ gaussian_nonneg A hs v
  have hΓc : ∀ s, Continuous (Γ s) := fun s ↦ (contDiff_gaussian A s).continuous
  have hΓint : ∀ s, 0 < s → Integrable (Γ s) (finBasis ℝ E).addHaar ∧
      ∫ v, Γ s v ∂(finBasis ℝ E).addHaar = (chartDensity I p y)⁻¹ := fun s hs ↦
    integral_gaussian_chartGram (hUt hyU) hs
  have hρc : ContinuousOn (chartDensity I p) U :=
    (contDiffOn_chartDensity (I := I) (p := p)).continuousOn.mono hUt
  have hχc := hχ.contDiff.continuous
  set Lsq : ℝ := L + 2 * R / r
  have hLsq0 : 0 ≤ Lsq := by positivity
  have hs2 : 0 < s / 2 := by positivity
  set Φ : E → ℝ := U.indicator fun x ↦ chartDensity I p x * χ (x - y) ^ 2
  have hΦm : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar := by
    refine (aestronglyMeasurable_indicator_iff hUm).2 (ContinuousOn.aestronglyMeasurable ?_ hUm)
    exact hρc.mul ((hχc.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
  have hI : (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
      ∫ z, chartGaussian I p y χ s z ^ 2 ∂riemannianVolume I M =
      ∫ x, Φ x * Γ (s / 2) (x - y) ∂(finBasis ℝ E).addHaar :=
    integral_sq_chartGaussian hχ hUt hball hs
  have hpt : ∀ x, |Φ x - chartDensity I p y| ≤ 0 + Lsq * ‖x - y‖ := fun x ↦ by
    rw [zero_add]
    exact abs_indicator_chartDensity_mul_sq_sub_le hχ hr hy hR0 hρR hL0 hρL x
  obtain ⟨hmi, hmv⟩ := hmom (s / 2) hs2 (Γ (s / 2)) (hΓc _) (hΓ0 _ hs2) (hΓle _ hs2)
  have h2 := abs_integral_mul_sub_le (hΓ0 _ hs2) (hΓint _ hs2).1 hmi hΦm (y := y) hpt
  rw [(hΓint _ hs2).2, mul_inv_cancel₀ hρy.ne', zero_mul, zero_add, ← hI] at h2
  have h3 : √(s / 2) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left h3 hA10)) hLsq0


end AnalysisToolkit.Spectral.HeatParametrix
