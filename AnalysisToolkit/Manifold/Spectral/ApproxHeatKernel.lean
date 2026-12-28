/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.ApproxHeatKernelChart

/-!
# Approximate heat kernels

On a compact Riemannian manifold there is for each `y` a family `g y s` of smooth functions that
solves the heat equation up to an error that is integrable in time, with bounds that do not depend
on `y`. This replaces the parametrix of the heat kernel.

## Main definitions and results

* `IsApproxHeatKernel I C s₀ g g'`: `g` is an approximate heat kernel; see its docstring for the
  list of properties.
* `exists_isApproxHeatKernel`: approximate heat kernels exist.

## Implementation notes

The functions are cut-off Gaussian functions `chartGaussian` in a chart chosen among finitely many,
and `s₀ = 1`. The estimates are in `AnalysisToolkit.Manifold.Spectral.ApproxHeatKernelChart`.

**Provenance.** `BeurlingLandau/Manifold/HeatTest.lean` of MR2956935 (same author, Apache-2.0);
divided in two files, long proof divided.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold HeatParametrix

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- `IsApproxHeatKernel I C s₀ g g'` says that `g y s`, for `y : M` and `0 < s < s₀ ≤ 1`, is an
*approximate* heat kernel with pole `y` at time `s`, with time derivative `g' y s` and with
constants that do not depend on `y`. With `m = finrank ℝ E`:

* `g y s` is smooth and nonnegative on `M`, and `g y`, `g' y` are continuous in `(s, x)`;
* `g y s ≤ C s^{-m/2}` and `∫ g y s ≤ C`;
* the error in the heat equation satisfies `∫ |g' y s - Δ (g y s)| ≤ C s^{-1/2}` and
  `∫ (g' y s - Δ (g y s))² ≤ C s^{-1-m/2}`;
* `∫ f (g y s) → f y` as `s → 0`, for continuous `f`;
* `(8πs)^{m/2} ∫ (g y s)² → 1` as `s → 0`, uniformly in `y`.

It is not the heat kernel: the heat equation is solved only up to the error above, and nothing is
said about the symmetry in `(x, y)` or the dependence on `y`. -/
structure IsApproxHeatKernel (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ) : Prop where
  C_pos : 0 < C
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  contMDiff : ∀ y s, 0 < s → s < s₀ → ContMDiff I 𝓘(ℝ) ∞ (g y s)
  continuousOn : ∀ y, ContinuousOn (fun p : ℝ × M ↦ g y p.1 p.2) (Set.Ioo 0 s₀ ×ˢ Set.univ)
  continuousOn' : ∀ y, ContinuousOn (fun p : ℝ × M ↦ g' y p.1 p.2) (Set.Ioo 0 s₀ ×ˢ Set.univ)
  hasDerivAt : ∀ y s, 0 < s → s < s₀ → ∀ x, HasDerivAt (fun s ↦ g y s x) (g' y s x) s
  nonneg : ∀ y s, 0 < s → s < s₀ → ∀ x, 0 ≤ g y s x
  le : ∀ y s, 0 < s → s < s₀ → ∀ x, g y s x ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2)
  integral_le : ∀ y s, 0 < s → s < s₀ → ∫ x, g y s x ∂riemannianVolume I M ≤ C
  integral_error : ∀ y s, 0 < s → s < s₀ →
    ∫ x, |g' y s x - laplaceBeltrami I (g y s) x| ∂riemannianVolume I M ≤ C * s ^ (-(1 : ℝ) / 2)
  integral_error_sq : ∀ y s, 0 < s → s < s₀ →
    ∫ x, (g' y s x - laplaceBeltrami I (g y s) x) ^ 2 ∂riemannianVolume I M ≤
      C * s ^ (-1 - (finrank ℝ E : ℝ) / 2)
  tendsto : ∀ y, ∀ f : M → ℝ, Continuous f →
    Tendsto (fun s ↦ ∫ x, f x * g y s x ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (f y))
  integral_sq : ∀ η : ℝ, 0 < η → ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s < s₁ → ∀ y,
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) * ∫ x, g y s x ^ 2 ∂riemannianVolume I M - 1| ≤ η

/-! ### The properties at one point -/

/-- The properties of an approximate heat kernel at one point `y`, for `0 < s < 1`. -/
private structure ApproxHeatAt (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C : ℝ) (y : M) (g g' : ℝ → M → ℝ) : Prop where
  contMDiff : ∀ s, 0 < s → s < 1 → ContMDiff I 𝓘(ℝ) ∞ (g s)
  continuousOn : ContinuousOn (fun p : ℝ × M ↦ g p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.univ)
  continuousOn' : ContinuousOn (fun p : ℝ × M ↦ g' p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.univ)
  hasDerivAt : ∀ s, 0 < s → s < 1 → ∀ x, HasDerivAt (fun s ↦ g s x) (g' s x) s
  nonneg : ∀ s, 0 < s → s < 1 → ∀ x, 0 ≤ g s x
  le : ∀ s, 0 < s → s < 1 → ∀ x, g s x ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2)
  integral_le : ∀ s, 0 < s → s < 1 → ∫ x, g s x ∂riemannianVolume I M ≤ C
  integral_error : ∀ s, 0 < s → s < 1 →
    ∫ x, |g' s x - laplaceBeltrami I (g s) x| ∂riemannianVolume I M ≤ C * s ^ (-(1 : ℝ) / 2)
  integral_error_sq : ∀ s, 0 < s → s < 1 →
    ∫ x, (g' s x - laplaceBeltrami I (g s) x) ^ 2 ∂riemannianVolume I M ≤
      C * s ^ (-1 - (finrank ℝ E : ℝ) / 2)
  tendsto : ∀ f : M → ℝ, Continuous f →
    Tendsto (fun s ↦ ∫ x, f x * g s x ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (f y))
  integral_sq : ∀ s : ℝ, 0 < s → s < 1 →
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) * ∫ x, g s x ^ 2 ∂riemannianVolume I M - 1| ≤
      C * √s


omit [I.Boundaryless] in
/-- The upper bounds of an approximate heat kernel for the cut-off Gaussian function in a chart,
from a pointwise bound of its error in the heat equation. -/
private lemma chartGaussian_upper_bounds {p : M} {y : E} {χ : E → ℝ} {r : ℝ}
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hyU : y ∈ Metric.closedBall (extChartAt I p p) (4 * r)) (hχ : IsChartCutoff r χ)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {c0 C0 cE CE R m C' : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hΓ : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartGram I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    (hcE : 0 < cE) (hCE : 0 < CE)
    (herr : ∀ s, 0 < s → s < 1 → ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      |chartHeatError I p y χ s ((extChartAt I p).symm x)| ≤
        CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
          Real.exp (-cE * ‖x - y‖ ^ 2 / s))
    (hR0 : 0 ≤ R) (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      chartDensity I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartDensity I p y) (h0 : C0 ≤ C') (h1 : R / m ≤ C')
    (h2 : R * CE * gaussianMass E cE ≤ C') (h3 : R * CE ^ 2 * gaussianMass E (2 * cE) ≤ C')
    {s : ℝ} (hs : 0 < s) :
    (∀ x, chartGaussian I p y χ s x ≤ C' * s ^ (-(finrank ℝ E : ℝ) / 2)) ∧
      ∫ x, chartGaussian I p y χ s x ∂riemannianVolume I M ≤ C' ∧
      (s < 1 → ∫ x, |chartGaussianDeriv I p y χ s x -
        laplaceBeltrami I (chartGaussian I p y χ s) x| ∂riemannianVolume I M ≤
          C' * s ^ (-(1 : ℝ) / 2)) ∧
      (s < 1 → ∫ x, (chartGaussianDeriv I p y χ s x -
        laplaceBeltrami I (chartGaussian I p y χ s) x) ^ 2 ∂riemannianVolume I M ≤
          C' * s ^ (-1 - (finrank ℝ E : ℝ) / 2)) := by
  have hUm : MeasurableSet (Metric.closedBall (extChartAt I p p) (4 * r)) :=
    measurableSet_closedBall
  refine ⟨fun x ↦ (chartGaussian_le hχ hc0 hC0 hΓ hs x).trans
      (mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg hs.le _)),
    (integral_chartGaussian_le hχ hUm hUt hball (posDef_chartGram (hUt hyU)) hR0 hρR hm0 hρy
      hs).trans h1, fun hs1 ↦ ?_, fun hs1 ↦ ?_⟩
  · exact (integral_abs_chartHeatError_le hχ hUm hUt hball hR0 hρR hcE hCE hs
      (herr s hs hs1)).trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hs.le _))
  · exact (integral_sq_chartHeatError_le hχ hUm hUt hball hR0 hρR hcE hs (herr s hs hs1)).trans
      (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hs.le _))

/-- The cut-off Gaussian function in a chart has the properties of an approximate heat kernel at
the point `φ⁻¹ y`, with an explicit bound for the constant. -/
private lemma approxHeatAt_chartGaussian {p : M} {y : E} {χ : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hyK : y ∈ Metric.closedBall (extChartAt I p p) r) (hχ : IsChartCutoff r χ)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hΓ : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartGram I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {cE CE : ℝ} (hcE : 0 < cE) (hCE : 0 < CE)
    (herr : ∀ s, 0 < s → s < 1 → ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      |chartHeatError I p y χ s ((extChartAt I p).symm x)| ≤
        CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
          Real.exp (-cE * ‖x - y‖ ^ 2 / s))
    {R m L A1 C' : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartDensity I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartDensity I p y) (hL0 : 0 ≤ L)
    (hρL : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      ∀ z ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        |chartDensity I p x - chartDensity I p z| ≤ L * ‖x - z‖)
    (hA10 : 0 ≤ A1)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (h0 : C0 ≤ C') (h1 : R / m ≤ C') (h2 : R * CE * gaussianMass E cE ≤ C')
    (h3 : R * CE ^ 2 * gaussianMass E (2 * cE) ≤ C') (h4 : (L + 2 * R / r) * A1 ≤ C') :
    ApproxHeatAt I C' ((extChartAt I p).symm y) (chartGaussian I p y χ)
      (chartGaussianDeriv I p y χ) := by
  have hKU : Metric.closedBall (extChartAt I p p) r ⊆
      Metric.closedBall (extChartAt I p p) (4 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hyc : ‖y - extChartAt I p p‖ ≤ r := by rwa [← dist_eq_norm]
  have hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r) :=
    Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  have hballt := hball.trans hUt
  have hbd := fun s (hs : 0 < s) ↦ chartGaussian_upper_bounds hUt (hKU hyK) hχ hball hc0 hC0 hΓ
    hcE hCE herr hR0 hρR hm0 hρy h0 h1 h2 h3 hs
  exact
    { contMDiff := fun s _ _ ↦ contMDiff_chartGaussian hχ hballt s
      continuousOn := (continuousOn_chartGaussian hχ hballt).1
      continuousOn' := (continuousOn_chartGaussian hχ hballt).2
      hasDerivAt := fun s hs _ x ↦ hasDerivAt_chartGaussian hs x
      nonneg := fun s hs _ x ↦ chartGaussian_nonneg hχ hs x
      le := fun s hs _ ↦ (hbd s hs).1
      integral_le := fun s hs _ ↦ (hbd s hs).2.1
      integral_error := fun s hs hs1 ↦ (hbd s hs).2.2.1 hs1
      integral_error_sq := fun s hs hs1 ↦ (hbd s hs).2.2.2 hs1
      tendsto := fun f hf ↦
        tendsto_integral_mul_chartGaussian hχ hr hUt hyK hball hR0 hρR hm0 hρy hmom hΓ hf
      integral_sq := fun s hs _ ↦ (abs_integral_sq_chartGaussian_sub_le hχ hr hUt hyK hball hR0 hρR
        (hm0.trans_le hρy) hL0 hρL hA10 hmom hΓ hs).trans
        (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)) }

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The error of the cut-off Gaussian functions in the heat equation has a Gaussian bound, uniformly
for the centres near the centre of one chart. -/
private lemma exists_abs_chartHeatError_le (p : M) {r : ℝ} (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    {χ : E → ℝ} (hχ : IsChartCutoff r χ) :
    ∃ cE CE : ℝ, 0 < cE ∧ 0 < CE ∧ ∀ y ∈ Metric.closedBall (extChartAt I p p) r,
      ∀ s : ℝ, 0 < s → s < 1 → ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        |chartHeatError I p y χ s ((extChartAt I p).symm x)| ≤
          CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
            Real.exp (-cE * ‖x - y‖ ^ 2 / s) := by
  set c := extChartAt I p p
  have hKU : Metric.closedBall c r ⊆ Metric.closedBall c (4 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨b, hbc, hlap⟩ := exists_laplaceBeltrami_chart (I := I) (M := M) p
  obtain ⟨cE, CE, hcE, hCE, hheat⟩ := exists_heat_error_le (e := finBasis ℝ E) (G := chartGram I p)
    (b := b) (isCompact_closedBall c r) hKU (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun y hy ↦ posDef_chartGram (hUt hy))
    (fun i j ↦ ⟨_, isOpen_extChartAt_target p, hUt, contDiffOn_chartGram i j⟩) (hbc.mono hUt)
    hχ.contDiff hχ.compactSupport
  refine ⟨cE, CE, hcE, hCE, fun y hy s hs hs1 x hx ↦ ?_⟩
  have hyc : ‖y - c‖ ≤ r := by rwa [← dist_eq_norm]
  have hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall c (4 * r) :=
    Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  exact abs_chartHeatError_le hχ (hball.trans hUt) hlap (hUt hx) (hheat y hy s hs hs1.le x hx)

/-- The approximate heat kernels at the points near the centre of one chart, with uniform constants.
-/
private lemma exists_approxHeatAt_chart (p : M) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧
    ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ Metric.closedBall (extChartAt I p p) r →
      ∀ C' : ℝ, C ≤ C' → ∃ g g' : ℝ → M → ℝ, ApproxHeatAt I C' y g g' := by
  set c := extChartAt I p p
  -- the radius
  obtain ⟨r, hr, hUt⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall c (4 * r) ⊆ (extChartAt I p).target := by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target (I := I) p))
    refine ⟨ε / 4, by positivity, ?_⟩
    rwa [mul_div_cancel₀ ε four_ne_zero]
  set K := Metric.closedBall c r
  set U := Metric.closedBall c (4 * r)
  have hKU : K ⊆ U := Metric.closedBall_subset_closedBall (by linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨χ, hχ⟩ := exists_isChartCutoff (E := E) hr
  -- uniform constants
  obtain ⟨c0, C0, hc0, hC0, hΓ⟩ := exists_gaussian_le (e := finBasis ℝ E) (G := chartGram I p) hKc
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (contDiffOn_chartGram i j).continuousOn.mono (hKU.trans hUt))
    fun y hy ↦ posDef_chartGram (hUt (hKU hy))
  obtain ⟨cE, CE, hcE, hCE, herr⟩ := exists_abs_chartHeatError_le p hr hUt hχ
  obtain ⟨R, m, L, hR0, hm0, hL0, hρR, hm, hρL⟩ := exists_chartDensity_bounds hr hUt
  obtain ⟨A1, hA10, hmom⟩ := exists_integral_norm_mul_le (E := E) hc0 hC0
  have hJ1 := gaussianMass_nonneg (E := E) cE
  have hJ2 := gaussianMass_nonneg (E := E) (2 * cE)
  set C1 : ℝ := R / m
  set C2 : ℝ := R * CE * gaussianMass E cE
  set C3 : ℝ := R * CE ^ 2 * gaussianMass E (2 * cE)
  set C4 : ℝ := (L + 2 * R / r) * A1
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  refine ⟨r, hr, C0 + C1 + C2 + C3 + C4, by linarith, fun y hy hyK C' hC' ↦ ?_⟩
  have h := approxHeatAt_chartGaussian (I := I) (p := p) (y := extChartAt I p y) (C' := C') hr hUt
    hyK hχ hc0 hC0 (hΓ _ hyK) hcE hCE (herr _ hyK) hR0 hρR hm0 (hm _ hyK) hL0 hρL hA10 hmom
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [(extChartAt I p).left_inv hy] at h
  exact ⟨_, _, h⟩

variable (I M) in
/-- A compact Riemannian manifold has approximate heat kernels. -/
theorem exists_isApproxHeatKernel :
    ∃ (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ), IsApproxHeatKernel I C s₀ g g' := by
  choose r hr C hC h using exists_approxHeatAt_chart (I := I) (M := M)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p : M ↦ (extChartAt I p).source ∩
      extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p)) fun p _ ↦
    (isOpen_extChartAt_preimage' p Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  set C' : ℝ := 1 + ∑ p ∈ t, C p
  have hC'0 : 0 < C' := by
    have := Finset.sum_nonneg (s := t) fun p _ ↦ (hC p).le
    linarith
  have hy : ∀ y : M, ∃ g g' : ℝ → M → ℝ, ApproxHeatAt I C' y g g' := fun y ↦ by
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
    refine h p y hyp.1 (Metric.ball_subset_closedBall hyp.2) C' ?_
    have := Finset.single_le_sum (f := C) (fun p _ ↦ (hC p).le) hp
    linarith
  choose g g' hg using hy
  refine ⟨C', 1, g, g',
    { C_pos := hC'0
      s₀_pos := one_pos
      s₀_le := le_rfl
      contMDiff := fun y ↦ (hg y).contMDiff
      continuousOn := fun y ↦ (hg y).continuousOn
      continuousOn' := fun y ↦ (hg y).continuousOn'
      hasDerivAt := fun y ↦ (hg y).hasDerivAt
      nonneg := fun y ↦ (hg y).nonneg
      le := fun y ↦ (hg y).le
      integral_le := fun y ↦ (hg y).integral_le
      integral_error := fun y ↦ (hg y).integral_error
      integral_error_sq := fun y ↦ (hg y).integral_error_sq
      tendsto := fun y ↦ (hg y).tendsto
      integral_sq := fun η hη ↦ ?_ }⟩
  refine ⟨min 1 ((η / C') ^ 2), lt_min one_pos (by positivity), fun s hs hs1 y ↦ ?_⟩
  refine ((hg y).integral_sq s hs (hs1.trans_le (min_le_left _ _))).trans ?_
  have h1 : √s ≤ η / C' := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (hs1.trans_le (min_le_right _ _)).le
  refine (mul_le_mul_of_nonneg_left h1 hC'0.le).trans_eq ?_
  rw [mul_div_cancel₀ η hC'0.ne']

end AnalysisToolkit.Spectral
