/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakLaplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Continuous subharmonic weights and their Riesz measures

Mathlib has no theory of Riesz measures of subharmonic functions, so a weight is a pair `(φ, μ)`:
`φ` is continuous on the open set `Ω` and `Δφ = μ` on `Ω` in the sense of distributions, for the
**standard** Laplacian `Δ = ∂²/∂x² + ∂²/∂y²` (so that `Δ log ‖z‖ = 2π δ₀`).  Such a `φ` is a
continuous subharmonic function with Riesz measure `μ`.

## Main definitions and results

* `AnalysisToolkit.IsSubharmonicWeight Ω φ μ`.
* `IsSubharmonicWeight.harmonicOnNhd_sub`: two weights with the same measure differ by a harmonic
  function; `IsSubharmonicWeight.measure_unique`: a weight has only one measure.
* `IsSubharmonicWeight.add_harmonicOnNhd`, `.add`, `.smul`, `.mono`, `.congr`.
* `IsSubharmonicWeight.integral_mul_laplacian_of_contDiff`: the equation holds for `C²` test
  functions.
* `isSubharmonicWeight_of_contDiffOn`: a `C²` function with `Δu ≥ 0`;
  `isSubharmonicWeight_of_harmonicOnNhd`, `isSubharmonicWeight_const`: the measure is `0`.
* `isSubharmonicWeight_four_smul_iff`: the normalization `∂∂̄φ = ¼ Δφ = μ` is
  `IsSubharmonicWeight Ω φ (4 • μ)`.

**Provenance.** `OrtegaCerdaMultipliers/{Defs,Potential/Weyl}.lean` of MR1949832 and
`BeurlingDensity/Defs.lean` of MR1655834 (same author, Apache-2.0).  Sums, multiples,
restriction, the uniqueness of the measure and the agreement lemma are new.
-/

@[expose] public section

open MeasureTheory Metric Set InnerProductSpace Filter
open scoped ENNReal NNReal Topology Laplacian

namespace AnalysisToolkit

/-- `φ` is a *continuous subharmonic weight on `Ω` with Riesz measure `μ`*: `φ` is continuous on
`Ω`, `μ` is a measure carried by `Ω` and finite on the compact subsets of `Ω`, and `Δφ = μ` on `Ω`
in the sense of distributions: `∫ φ Δχ dm = ∫ χ dμ` for every smooth real `χ` with compact support
in `Ω`.  Here `Δ` is the standard Laplacian `∂²/∂x² + ∂²/∂y²` (`Δ log ‖z‖ = 2π δ₀`); a weight with
`¼ Δφ = μ` is `IsSubharmonicWeight Ω φ (4 • μ)`. The set `Ω` is meant to be open. -/
structure IsSubharmonicWeight (Ω : Set ℂ) (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  continuousOn : ContinuousOn φ Ω
  measure_lt_top : ∀ K ⊆ Ω, IsCompact K → μ K < ∞
  measure_compl : μ Ωᶜ = 0
  integral_mul_laplacian : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    tsupport χ ⊆ Ω → ∫ z, φ z * Δ χ z = ∫ z, χ z ∂μ

variable {Ω : Set ℂ} {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ}

/-- A continuous function with compact support is integrable for a measure which is finite on its
support. -/
theorem _root_.Continuous.integrable_of_measure_tsupport_lt_top {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {ν : Measure X} {χ : X → E}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hν : ν (tsupport χ) < ∞) : Integrable χ ν := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hc
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport χ)).1
    (Measure.integrableOn_of_bounded hν.ne (hχ.stronglyMeasurable_of_hasCompactSupport
      hc).aestronglyMeasurable (Eventually.of_forall hC))

/-- A continuous function on the open set `Ω` times a continuous function with compact support in
`Ω` is integrable. -/
private theorem integrable_mul_test (hΩ : IsOpen Ω) {u f : ℂ → ℝ} (hu : ContinuousOn u Ω)
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    Integrable fun z ↦ u z * f z :=
  (ContinuousOn.continuous_of_tsupport_subset (hu.mul hf.continuousOn) hΩ
    ((tsupport_mul_subset_right (f := u)).trans hs)).integrable_of_hasCompactSupport
    (hc.mul_left (f := u))

private theorem integrable_mul_laplacian_test (hΩ : IsOpen Ω) {u χ : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : Integrable fun z ↦ u z * Δ χ z :=
  integrable_mul_test hΩ hu (hχ.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
    hc.laplacian ((TauCeti.tsupport_laplacian_subset χ).trans hs)

namespace IsSubharmonicWeight

/-- A test function on `Ω` is integrable for the Riesz measure of a weight on `Ω`. -/
theorem integrable_test (h : IsSubharmonicWeight Ω φ μ) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) : Integrable χ μ :=
  hχ.integrable_of_measure_tsupport_lt_top hc (h.measure_lt_top _ hs hc)

/-- The Riesz measure of a weight on an open set is σ-finite. -/
theorem sigmaFinite (hΩ : IsOpen Ω) (h : IsSubharmonicWeight Ω φ μ) : SigmaFinite μ := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  refine Measure.sigmaFinite_of_countable
    (S := insert Ωᶜ (range fun n ↦ ((↑) : Ω → ℂ) '' K n))
    ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · rw [h.measure_compl]; exact ENNReal.zero_lt_top
    · exact h.measure_lt_top _ (Subtype.coe_image_subset _ _)
        ((K.isCompact n).image continuous_subtypeVal)
  · rw [sUnion_insert, sUnion_range, ← image_iUnion, K.iUnion_eq, image_univ,
      Subtype.range_coe, compl_union_self]

/-- The Riesz measure of a weight on the whole plane is locally finite. -/
theorem isLocallyFiniteMeasure (h : IsSubharmonicWeight univ φ μ) : IsLocallyFiniteMeasure μ :=
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _ hK ↦ h.measure_lt_top _ (subset_univ _) hK⟩
  inferInstance

/-- A weight may be changed, on `Ω`, into any function equal to it there. -/
theorem congr (h : IsSubharmonicWeight Ω φ μ) (he : EqOn ψ φ Ω) :
    IsSubharmonicWeight Ω ψ μ := by
  refine ⟨h.continuousOn.congr he, h.measure_lt_top, h.measure_compl, fun χ hχ hc hs ↦ ?_⟩
  rw [← h.integral_mul_laplacian χ hχ hc hs]
  congr 1
  funext z
  by_cases hz : z ∈ Ω
  · rw [he hz]
  · simp [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hz (hs h')]

/-- Restriction of a weight to a smaller open set. -/
theorem mono {Ω' : Set ℂ} (h : IsSubharmonicWeight Ω φ μ) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsSubharmonicWeight Ω' φ (μ.restrict Ω') := by
  refine ⟨h.continuousOn.mono hsub, fun K hK hKc ↦ ?_, ?_, fun χ hχ hc hs ↦ ?_⟩
  · exact (Measure.restrict_apply_le _ _).trans_lt (h.measure_lt_top K (hK.trans hsub) hKc)
  · rw [Measure.restrict_apply' hΩ'.measurableSet, compl_inter_self, measure_empty]
  · rw [h.integral_mul_laplacian χ hχ hc (hs.trans hsub),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hs h')

/-- The sum of two weights. -/
theorem add (hΩ : IsOpen Ω) (h₁ : IsSubharmonicWeight Ω φ μ) (h₂ : IsSubharmonicWeight Ω ψ ν) :
    IsSubharmonicWeight Ω (fun z ↦ φ z + ψ z) (μ + ν) := by
  refine ⟨h₁.continuousOn.add h₂.continuousOn, fun K hK hKc ↦ ?_, ?_, fun χ hχ hc hs ↦ ?_⟩
  · rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨h₁.measure_lt_top K hK hKc, h₂.measure_lt_top K hK hKc⟩
  · rw [add_apply, h₁.measure_compl, h₂.measure_compl, add_zero]
  · simp only [add_mul]
    rw [integral_add (integrable_mul_laplacian_test hΩ h₁.continuousOn hχ hc hs)
      (integrable_mul_laplacian_test hΩ h₂.continuousOn hχ hc hs),
      h₁.integral_mul_laplacian χ hχ hc hs, h₂.integral_mul_laplacian χ hχ hc hs,
      integral_add_measure (h₁.integrable_test hχ.continuous hc hs)
        (h₂.integrable_test hχ.continuous hc hs)]

/-- A nonnegative multiple of a weight. -/
theorem smul (h : IsSubharmonicWeight Ω φ μ) (c : ℝ≥0) :
    IsSubharmonicWeight Ω (fun z ↦ c * φ z) (c • μ) := by
  refine ⟨continuousOn_const.mul h.continuousOn, fun K hK hKc ↦ ?_, ?_, fun χ hχ hc hs ↦ ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h.measure_lt_top K hK hKc)
  · rw [smul_apply, h.measure_compl, smul_zero]
  · simp_rw [mul_assoc]
    rw [integral_const_mul, h.integral_mul_laplacian χ hχ hc hs, integral_smul_nnreal_measure]
    rfl

/-- Adding a harmonic function does not change the Riesz measure. -/
theorem add_harmonicOnNhd (hΩ : IsOpen Ω) {H : ℂ → ℝ} (h : IsSubharmonicWeight Ω φ μ)
    (hH : HarmonicOnNhd H Ω) : IsSubharmonicWeight Ω (fun z ↦ φ z + H z) μ := by
  have hHc := hH.contDiffOn.continuousOn
  refine ⟨h.continuousOn.add hHc, h.measure_lt_top, h.measure_compl, fun χ hχ hc hs ↦ ?_⟩
  have h0 : ∫ z, H z * Δ χ z = 0 := by
    simpa only [smul_eq_mul, mul_comm (Δ χ _)] using
      integral_laplacian_smul_eq_zero_of_harmonicOnNhd (μ := volume) hΩ hH
        (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc hs
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_laplacian_test hΩ h.continuousOn hχ hc hs)
    (integrable_mul_laplacian_test hΩ hHc hχ hc hs), h.integral_mul_laplacian χ hχ hc hs, h0,
    add_zero]

/-- Two weights with the same Riesz measure differ by a harmonic function. -/
theorem harmonicOnNhd_sub (hΩ : IsOpen Ω) (h₁ : IsSubharmonicWeight Ω φ μ)
    (h₂ : IsSubharmonicWeight Ω ψ μ) : HarmonicOnNhd (fun z ↦ φ z - ψ z) Ω := by
  refine harmonicOnNhd_of_integral_laplacian_smul_eq_zero (μ := volume) hΩ
    (h₁.continuousOn.sub h₂.continuousOn) fun χ hχ hc hs ↦ ?_
  simp_rw [smul_eq_mul, mul_comm (Δ χ _), sub_mul]
  rw [integral_sub (integrable_mul_laplacian_test hΩ h₁.continuousOn hχ hc hs)
    (integrable_mul_laplacian_test hΩ h₂.continuousOn hχ hc hs),
      h₁.integral_mul_laplacian χ hχ hc hs,
    h₂.integral_mul_laplacian χ hχ hc hs, sub_self]

/-- Smooth functions `0 ≤ χ n ≤ 1`, supported near the compact set `K`, which tend to the
indicator of `K`. -/
private theorem exists_smooth_tendsto_indicator {K : Set ℂ} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧ (∀ n, tsupport (χ n) ⊆ cthickening δ K) ∧
      ∀ z, Tendsto (fun n ↦ χ n z) atTop (𝓝 (K.indicator 1 z)) := by
  -- smooth functions `0 ≤ χ n ≤ 1`, equal to `1` on `K`, decreasing to the indicator of `K`
  have hχ : ∀ n : ℕ, ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ K, χ z = 1) ∧ ∀ z ∉ thickening (δ / (n + 1)) K, χ z = 0 := by
    intro n
    have hr : 0 < δ / (n + 1) := by positivity
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
      (modelWithCornersSelf ℝ ℂ) (n := (⊤ : ℕ∞)) (s := (thickening (δ / (n + 1)) K)ᶜ) (t := K)
      isOpen_thickening.isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.2 (self_subset_thickening hr K))
    exact ⟨χ, h1.contDiff, fun z ↦ h2 (mem_range_self z), fun z hz ↦ (h4 z).1 hz,
      fun z hz ↦ (h3 z).1 hz⟩
  choose χ hχs hχ01 hχ1 hχ0 using hχ
  have hsupp : ∀ n, tsupport (χ n) ⊆ cthickening δ K := fun n ↦
    closure_minimal (fun z hz ↦ thickening_subset_cthickening_of_le
      (div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) K
      (by_contra fun h' ↦ hz (hχ0 n z h'))) isClosed_cthickening
  refine ⟨χ, hχs, hχ01, hsupp, fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · simp [indicator_of_mem hz, hχ1 _ z hz]
  rw [indicator_of_notMem hz]
  refine tendsto_const_nhds.congr' ?_
  have h0 : Tendsto (fun n : ℕ ↦ δ / (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun n ↦ (hχ0 n z (by simp)).symm
  have hpos : 0 < infDist z K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hz
  filter_upwards [h0.eventually (gt_mem_nhds hpos)] with n hn
  refine (hχ0 n z fun h' ↦ ?_).symm
  obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 h'
  exact (infDist_le_dist_of_mem hy).not_gt (hzy.trans hn)

/-- On a compact subset of `Ω` two Riesz measures of the same function agree. -/
private theorem measure_compact_le (hΩ : IsOpen Ω) (h₁ : IsSubharmonicWeight Ω φ μ)
    (h₂ : IsSubharmonicWeight Ω φ ν) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    μ K = ν K := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨χ, hχs, hχ01, hsupp, hlim⟩ := exists_smooth_tendsto_indicator hK hδ
  have hcpt : IsCompact (cthickening δ K) := hK.cthickening
  have hcs : ∀ n, HasCompactSupport (χ n) := fun n ↦
    hcpt.of_isClosed_subset (isClosed_tsupport _) (hsupp n)
  have key : ∀ (ρ : Measure ℂ), IsSubharmonicWeight Ω φ ρ →
      Tendsto (fun n ↦ ∫ z, χ n z ∂ρ) atTop (𝓝 (ρ.real K)) := by
    intro ρ hρ
    rw [← integral_indicator_one hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence ((cthickening δ K).indicator 1)
      (fun n ↦ (hχs n).continuous.aestronglyMeasurable) ?_ (fun n ↦ ?_)
      (Eventually.of_forall hlim)
    · exact (integrable_indicator_iff isClosed_cthickening.measurableSet).2
        (integrableOn_const (hρ.measure_lt_top _ hδΩ hcpt).ne)
    · refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (hχ01 n z).1]
      by_cases hz : z ∈ cthickening δ K
      · rw [indicator_of_mem hz]; exact (hχ01 n z).2
      · rw [indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hsupp n h')]
  have heq : (fun n ↦ ∫ z, χ n z ∂μ) = fun n ↦ ∫ z, χ n z ∂ν := by
    funext n
    rw [← h₁.integral_mul_laplacian _ (hχs n) (hcs n) ((hsupp n).trans hδΩ),
      ← h₂.integral_mul_laplacian _ (hχs n) (hcs n) ((hsupp n).trans hδΩ)]
  exact (measureReal_eq_measureReal_iff (h₁.measure_lt_top K hKΩ hK).ne
    (h₂.measure_lt_top K hKΩ hK).ne).1 (tendsto_nhds_unique (key μ h₁) (heq ▸ key ν h₂))

/-- **Uniqueness of the Riesz measure.** -/
theorem measure_unique (hΩ : IsOpen Ω) (h₁ : IsSubharmonicWeight Ω φ μ)
    (h₂ : IsSubharmonicWeight Ω φ ν) : μ = ν := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  set S : ℕ → Set ℂ := fun n ↦ Ωᶜ ∪ ((↑) : Ω → ℂ) '' K n
  have hS : ⋃ n, S n = univ := by
    rw [← union_iUnion, ← image_iUnion, K.iUnion_eq, image_univ, Subtype.range_coe,
      compl_union_self]
  refine (Measure.ext_iff_of_iUnion_eq_univ hS).2 fun n ↦ ?_
  have hKc : IsCompact (((↑) : Ω → ℂ) '' K n) := (K.isCompact n).image continuous_subtypeVal
  have hKΩ : ((↑) : Ω → ℂ) '' K n ⊆ Ω := Subtype.coe_image_subset _ _
  have hres : ∀ (ρ : Measure ℂ), IsSubharmonicWeight Ω φ ρ →
      ρ.restrict (S n) = ρ.restrict (((↑) : Ω → ℂ) '' K n) := by
    intro ρ hρ
    refine Measure.restrict_congr_set (union_ae_eq_right.2 ?_)
    exact measure_mono_null sdiff_subset hρ.measure_compl
  rw [hres μ h₁, hres ν h₂]
  have : IsFiniteMeasure (μ.restrict (((↑) : Ω → ℂ) '' K n)) :=
    isFiniteMeasure_restrict.2 (h₁.measure_lt_top _ hKΩ hKc).ne
  have hC : ∀ C : Set ℂ, IsClosed C → μ.restrict (((↑) : Ω → ℂ) '' K n) C =
      ν.restrict (((↑) : Ω → ℂ) '' K n) C := by
    intro C hC
    rw [Measure.restrict_apply hC.measurableSet, Measure.restrict_apply hC.measurableSet]
    exact measure_compact_le hΩ h₁ h₂ (hKc.inter_left hC) (inter_subset_right.trans hKΩ)
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed hC (hC univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := ℂ), borel_eq_generateFrom_isClosed]

/-- Mollifications of a `C²` function of compact support: smooth, supported in a neighbourhood of
its support, uniformly bounded together with their Laplacians, and converging pointwise. -/
private theorem exists_smooth_approx_contDiff {χ : ℂ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ (χn : ℕ → ℂ → ℝ) (M N : ℝ), (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χn n)) ∧
      (∀ n, tsupport (χn n) ⊆ cthickening δ (tsupport χ)) ∧ (∀ n x, ‖χn n x‖ ≤ M) ∧
      (∀ n x, ‖Δ (χn n) x‖ ≤ N) ∧ (∀ x, Tendsto (fun n ↦ χn n x) atTop (𝓝 (χ x))) ∧
      ∀ x, Tendsto (fun n ↦ Δ (χn n) x) atTop (𝓝 (Δ χ x)) := by
  -- mollify the test function
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨δ / (n + 2), δ / (n + 1), by positivity,
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)⟩
  set χn : ℕ → ℂ → ℝ := fun n ↦
    convolution ((ρ n).normed volume) χ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hr : ∀ n, (ρ n).rOut ≤ δ := fun n ↦
    div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hr0 : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hχ.continuous.locallyIntegrable
  have hsupp : ∀ n, tsupport (χn n) ⊆ cthickening δ (tsupport χ) := fun n ↦ by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
    rw [(ρ n).support_normed_eq, mem_ball_zero_iff] at ha
    refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (hr n)
  have hΔ : ∀ n, Δ (χn n) =
      convolution ((ρ n).normed volume) (Δ χ) (ContinuousLinearMap.lsmul ℝ ℝ) volume := fun n ↦
    hc.laplacian_convolution_right _ (ρ n).continuous_normed.locallyIntegrable hχ
  -- uniform bounds and pointwise limits
  have key : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → ∃ M : ℝ, 0 ≤ M ∧
      (∀ n x, ‖convolution ((ρ n).normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume x‖ ≤ M) ∧
      ∀ x, Tendsto (fun n ↦ convolution ((ρ n).normed volume) f
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x) atTop (𝓝 (f x)) := by
    intro f hf hfc
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine ⟨M, hM0, fun n x ↦ ?_, fun x ↦
      ContDiffBump.convolution_tendsto_right_of_continuous hr0 hf x⟩
    rw [← dist_zero_right]
    exact dist_convolution_le hM0 (ρ n).support_normed_eq.subset (ρ n).nonneg_normed
      (ρ n).integral_normed hf.aestronglyMeasurable
      fun y _ ↦ by rw [dist_zero_right]; exact hM y
  obtain ⟨M, -, hMb, hMl⟩ := key χ hχ.continuous hc
  obtain ⟨N, -, hNb, hNl⟩ := key (Δ χ) hχ.continuous_laplacian hc.laplacian
  refine ⟨χn, M, N, hsmooth, hsupp, hMb, fun n x ↦ ?_, hMl, fun x ↦ ?_⟩
  · rw [hΔ]
    exact hNb n x
  · simp_rw [hΔ]
    exact hNl x

/-- The distributional equation of a weight on an open set holds for every test function of class
`C²`, not only for the smooth ones. -/
theorem integral_mul_laplacian_of_contDiff (h : IsSubharmonicWeight Ω φ μ) (hΩ : IsOpen Ω)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ z, φ z * Δ χ z = ∫ z, χ z ∂μ := by
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  set C := cthickening δ (tsupport χ)
  have hC : IsCompact C := hc.isCompact.cthickening
  obtain ⟨χn, M, N, hsmooth, hsupp, hMb, hNb, hMl, hNl⟩ := exists_smooth_approx_contDiff hδ hχ hc
  have hcs : ∀ n, HasCompactSupport (χn n) := fun n ↦
    hC.of_isClosed_subset (isClosed_tsupport _) (hsupp n)
  have hzero : ∀ n z, z ∉ C → χn n z = 0 ∧ Δ (χn n) z = 0 := fun n z hz ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hsupp n h'),
      TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hz (hsupp n h')⟩
  have h1 : Tendsto (fun n ↦ ∫ z, φ z * Δ (χn n) z) atTop (𝓝 (∫ z, φ z * Δ χ z)) := by
    refine tendsto_integral_of_dominated_convergence (C.indicator fun z ↦ ‖φ z‖ * N)
      (fun n ↦ (integrable_mul_laplacian_test hΩ h.continuousOn (hsmooth n) (hcs n)
        ((hsupp n).trans hδΩ)).aestronglyMeasurable) ?_ (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · exact (integrable_indicator_iff isClosed_cthickening.measurableSet).2
        (((h.continuousOn.mono hδΩ).norm.mul continuousOn_const).integrableOn_compact hC)
    · by_cases hz : z ∈ C
      · rw [indicator_of_mem hz, norm_mul]
        exact mul_le_mul_of_nonneg_left (hNb n z) (norm_nonneg _)
      · rw [indicator_of_notMem hz, (hzero n z hz).2, mul_zero, norm_zero]
    · exact (hNl z).const_mul _
  have h2 : Tendsto (fun n ↦ ∫ z, χn n z ∂μ) atTop (𝓝 (∫ z, χ z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (C.indicator fun _ ↦ M)
      (fun n ↦ (hsmooth n).continuous.aestronglyMeasurable) ?_
      (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall hMl)
    · exact (integrable_indicator_iff isClosed_cthickening.measurableSet).2
        (integrableOn_const (h.measure_lt_top _ hδΩ hC).ne)
    · by_cases hz : z ∈ C
      · rw [indicator_of_mem hz]; exact hMb n z
      · rw [indicator_of_notMem hz, (hzero n z hz).1, norm_zero]
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  exact (h.integral_mul_laplacian _ (hsmooth n) (hcs n) ((hsupp n).trans hδΩ)).symm

end IsSubharmonicWeight

/-- A constant is a weight, with Riesz measure `0`. -/
theorem isSubharmonicWeight_const (Ω : Set ℂ) (c : ℝ) :
    IsSubharmonicWeight Ω (fun _ ↦ c) 0 := by
  refine ⟨continuousOn_const, fun K _ _ ↦ by simp, by simp, fun χ hχ hc _ ↦ ?_⟩
  rw [integral_const_mul, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc, mul_zero, integral_zero_measure]

/-- A harmonic function on the open set `Ω` is a weight on `Ω`, with Riesz measure `0`. -/
theorem isSubharmonicWeight_of_harmonicOnNhd (hΩ : IsOpen Ω) {H : ℂ → ℝ}
    (hH : HarmonicOnNhd H Ω) : IsSubharmonicWeight Ω H 0 := by
  simpa using (isSubharmonicWeight_const Ω 0).add_harmonicOnNhd hΩ hH

/-- A `C²` function with `Δu ≥ 0` on the open set `Ω` is a weight on `Ω`, with Riesz measure
`Δu dm`. -/
theorem isSubharmonicWeight_of_contDiffOn (hΩ : IsOpen Ω) {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hpos : ∀ z ∈ Ω, 0 ≤ Δ u z) :
    IsSubharmonicWeight Ω u ((volume.restrict Ω).withDensity fun z ↦ ENNReal.ofReal (Δ u z)) := by
  have hΔ := hu.continuousOn_laplacian hΩ
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (Δ u z)) (volume.restrict Ω) :=
    (hΔ.aemeasurable hΩ.measurableSet).ennreal_ofReal
  refine ⟨hu.continuousOn, fun K hKΩ hK ↦ ?_, ?_, fun χ hχ hc hs ↦ ?_⟩
  · rw [withDensity_apply _ hK.measurableSet,
      Measure.restrict_restrict_of_subset hKΩ]
    exact IntegrableOn.setLIntegral_lt_top ((hΔ.mono hKΩ).integrableOn_compact hK)
  · exact withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply' hΩ.measurableSet, compl_inter_self, measure_empty])
  · rw [integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) hΩ hu
      (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc hs,
      integral_withDensity_eq_integral_toReal_smul₀ hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero]]
    refine setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
    rw [ENNReal.toReal_ofReal (hpos z hz), smul_eq_mul]

/-- **The normalization `∂∂̄φ = μ`.** A continuous `φ` on `Ω`, with a measure `μ` carried by `Ω`
and finite on its compact subsets such that `∫ φ ∂∂̄χ dm = ∫ χ dμ` for all test functions
(`∂∂̄ = ¼ Δ`, `ddbar`), is the same as a weight with Riesz measure `4 μ` for the standard
Laplacian. -/
theorem isSubharmonicWeight_four_smul_iff :
    IsSubharmonicWeight Ω φ ((4 : ℝ≥0) • μ) ↔ ContinuousOn φ Ω ∧
      (∀ K ⊆ Ω, IsCompact K → μ K < ∞) ∧ μ Ωᶜ = 0 ∧
      ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
        ∫ z, φ z * ddbar χ z = ∫ z, χ z ∂μ := by
  have key : ∀ χ : ℂ → ℝ, (∫ z, φ z * ddbar χ z = ∫ z, χ z ∂μ) ↔
      ∫ z, φ z * Δ χ z = ∫ z, χ z ∂((4 : ℝ≥0) • μ) := by
    intro χ
    have h4 : ∫ z, φ z * ddbar χ z = (1 / 4) * ∫ z, φ z * Δ χ z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [ddbar]; ring)
    rw [h4, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    push_cast
    constructor <;> intro h <;> linarith
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  constructor
  · rintro ⟨h1, h2, h3, h4'⟩
    refine ⟨h1, fun K hK hKc ↦ ?_, ?_, fun χ a b c ↦ (key χ).2 (h4' χ a b c)⟩
    · have := h2 K hK hKc
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at this
      exact ENNReal.lt_top_of_mul_ne_top_right this.ne h4
    · rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left h4
  · rintro ⟨h1, h2, h3, h4'⟩
    refine ⟨h1, fun K hK hKc ↦ ?_, ?_, fun χ a b c ↦ (key χ).1 (h4' χ a b c)⟩
    · rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h2 K hK hKc)
    · rw [smul_apply, h3, smul_zero]

end AnalysisToolkit
