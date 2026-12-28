/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Defs
public import AnalysisToolkit.Manifold.Superlevel.ODE
public import AnalysisToolkit.Manifold.Hausdorff
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# The isoperimetric profile near the total volume of a compact manifold

## Main results

* `AnalysisToolkit.RiemannianManifold.IsoperimetricInequality.exists_le_mul_sub`: on a compact
  Riemannian manifold of dimension at least `2`, a function `h` for which the isoperimetric
  inequality holds satisfies `h x ≤ C (V - x)` for `x` near the total volume `V`.

The sets tested are the complements of small coordinate balls. With
`AnalysisToolkit.RiemannianManifold.IsRegularProfile.exists_le_integral_div` this shows that a
solution of `g' = -h(g) / (c g)` does not reach the value `V` in finite time.

**Provenance.** MR4929479, `Monotonicity/Profile.lean`; long proof divided.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

section Chart

/-! Balls of a chart `φ` with values in `ℝⁿ` which is `2`-Lipschitz in both directions, in a
metric space. -/

variable {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {y₀ : EuclideanSpace ℝ (Fin n)}

/-- `μHE[n]` of the preimage of a ball of radius `ρ` is comparable to `ρⁿ`. -/
private lemma measure_image_symm_closedBall_bounds [IsFiniteMeasure (μHE[n] : Measure M)]
    (hL : LipschitzOnWith 2 φ φ.source) (hLs : LipschitzOnWith 2 φ.symm φ.target) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsub : Metric.closedBall y₀ ρ ⊆ φ.target) :
    (μHE[n] (φ.symm '' Metric.closedBall y₀ ρ)).toReal ≤
        2 ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * ρ ^ n ∧
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * ρ ^ n ≤
        2 ^ n * (μHE[n] (φ.symm '' Metric.closedBall y₀ ρ)).toReal := by
  set w := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hball : μHE[n] (Metric.closedBall y₀ ρ) = ENNReal.ofReal (ρ ^ n) * w := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
      Measure.addHaar_closedBall _ _ hρ, finrank_euclideanSpace_fin]
  have h2n : ((2 : NNReal) : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) := by
    rw [ENNReal.ofReal_pow zero_le_two]
    simp
  have hwt : w ≠ ⊤ := measure_ball_lt_top.ne
  constructor
  · have h := (hLs.mono hsub).euclideanHausdorffMeasure_image_le n
    rw [h2n, hball] at h
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwt)) h).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  · have himg : φ '' (φ.symm '' Metric.closedBall y₀ ρ) = Metric.closedBall y₀ ρ :=
      φ.toPartialEquiv.image_symm_image_of_subset_target hsub
    have hBs : φ.symm '' Metric.closedBall y₀ ρ ⊆ φ.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact φ.map_target (hsub hz)
    have h := (hL.mono hBs).euclideanHausdorffMeasure_image_le n
    rw [himg, h2n, hball] at h
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), mul_comm (ρ ^ n)] at this

/-- `ρ ↦ μHE[n](φ⁻¹(B̄(y₀, ρ)))` is continuous. -/
private lemma continuousAt_measure_image_symm_closedBall [IsFiniteMeasure (μHE[n] : Measure M)]
    (hn : 0 < n) (hLs : LipschitzOnWith 2 φ.symm φ.target) {R : ℝ}
    (hsub : Metric.closedBall y₀ R ⊆ φ.target) {ρ₀ : ℝ} (hρ₀ : ρ₀ < R) :
    ContinuousAt (fun ρ ↦ (μHE[n] (φ.symm '' Metric.closedBall y₀ ρ)).toReal) ρ₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  have hsub' : ∀ ρ ≤ R, Metric.closedBall y₀ ρ ⊆ φ.target := fun ρ hρ ↦
    (Metric.closedBall_subset_closedBall hρ).trans hsub
  set B : ℝ → Set M := fun ρ ↦ φ.symm '' Metric.closedBall y₀ ρ
  have hBm : ∀ ρ ≤ R, MeasurableSet (B ρ) := fun ρ hρ ↦
    ((isCompact_closedBall y₀ ρ).image_of_continuousOn
      (φ.continuousOn_symm.mono (hsub' ρ hρ))).isClosed.measurableSet
  have hnull : μHE[n] (φ.symm '' Metric.sphere y₀ ρ₀) = 0 := by
    have h := (hLs.mono (Metric.sphere_subset_closedBall.trans
      (hsub' ρ₀ hρ₀.le))).euclideanHausdorffMeasure_image_le n
    have hs : μHE[n] (Metric.sphere y₀ ρ₀) = 0 := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n, Measure.addHaar_sphere]
    rw [hs, mul_zero] at h
    exact le_antisymm h bot_le
  have hlim : Tendsto (fun ρ ↦ μHE[n] (B (min ρ R))) (𝓝 ρ₀) (𝓝 (μHE[n] (B ρ₀))) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      (hBm ρ₀ hρ₀.le) (fun ρ ↦ hBm _ (min_le_right _ _)) ?_
    suffices ∀ᵐ x ∂(μHE[n] : Measure M), ∀ᶠ ρ in 𝓝 ρ₀, x ∈ B ρ ↔ x ∈ B ρ₀ by
      filter_upwards [this] with x hx
      filter_upwards [hx, Iio_mem_nhds hρ₀] with ρ h hρ
      rwa [min_eq_left (le_of_lt hρ)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    by_cases hxB : x ∈ B ρ₀
    · obtain ⟨z, hz, rfl⟩ := hxB
      have hlt : dist z y₀ < ρ₀ := lt_of_le_of_ne (Metric.mem_closedBall.1 hz)
        fun h ↦ hx ⟨z, h, rfl⟩
      filter_upwards [Ioi_mem_nhds hlt] with ρ hρ
      exact iff_of_true ⟨z, Metric.mem_closedBall.2 (le_of_lt hρ), rfl⟩ ⟨z, hz, rfl⟩
    · have : ∀ᶠ ρ in 𝓝 ρ₀, x ∉ B ρ := by
        obtain ⟨ρ₁, h1, h2⟩ : ∃ ρ₁ ∈ Ioo ρ₀ R, x ∉ B ρ₁ := by
          by_contra! hall
          obtain ⟨z, hz, rfl⟩ := hall ((ρ₀ + R) / 2) ⟨by linarith, by linarith⟩
          have hzt := hsub' ((ρ₀ + R) / 2) (by linarith) hz
          refine hxB ⟨z, Metric.mem_closedBall.2 (le_of_forall_gt_imp_ge_of_dense
            fun ρ hρ ↦ ?_), rfl⟩
          have hm : min ρ ((ρ₀ + R) / 2) ∈ Ioo ρ₀ R :=
            ⟨lt_min hρ (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
          obtain ⟨w, hw, hwz⟩ := hall _ hm
          rw [φ.symm.injOn (hsub' _ hm.2.le hw) hzt hwz] at hw
          exact (Metric.mem_closedBall.1 hw).trans (min_le_left _ _)
        filter_upwards [Iio_mem_nhds h1.1] with ρ hρ hmem
        exact h2 (image_mono (Metric.closedBall_subset_closedBall (le_of_lt hρ)) hmem)
      filter_upwards [this] with ρ hρ
      exact iff_of_false hρ hxB
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hlim.congr' ?_)
  filter_upwards [Iio_mem_nhds hρ₀] with ρ hρ
  rw [min_eq_left (le_of_lt hρ)]

/-- The area of the preimage of a sphere of radius `ρ` is at most `C ρⁿ⁻¹`. -/
private lemma measure_image_symm_sphere_le (hn : 0 < n)
    (hLs : LipschitzOnWith 2 φ.symm φ.target) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall y₀ ρ ⊆ φ.target) :
    μHE[n - 1] (φ.symm '' Metric.sphere y₀ ρ) ≤ ENNReal.ofReal (2 ^ (n - 1) *
      (n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) * ρ ^ (n - 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  refine ((hLs.mono (Metric.sphere_subset_closedBall.trans
    hsub)).euclideanHausdorffMeasure_image_le (n - 1)).trans_eq ?_
  have hs := euclideanHausdorffMeasure_sphere (E := EuclideanSpace ℝ (Fin n)) y₀ hρ
  rw [finrank_euclideanSpace_fin] at hs
  rw [hs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hρ.le, ENNReal.ofReal_pow zero_le_two]
  simp [mul_assoc]

end Chart

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T3Space M]
  [SecondCountableTopology M] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [MeasurableSpace M] [BorelSpace M] in
/-- The defining function `ρ² - |φ - y₀|²` of the complement of a coordinate ball has a nonzero
differential on the coordinate sphere. -/
private lemma mfderiv_sq_sub_norm_sq_comp_ne_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (φ : OpenPartialHomeomorph M F)
    (hφ : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    (hφs : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target) {y₀ z : F} {ρ : ℝ} (hρ : 0 < ρ)
    (hzt : z ∈ φ.target) (hzn : ‖z - y₀‖ = ρ) :
    mfderiv I 𝓘(ℝ) ((fun w ↦ ρ ^ 2 - ‖w - y₀‖ ^ 2) ∘ φ) (φ.symm z) ≠ 0 := by
  intro h0
  set g : F → ℝ := fun w ↦ ρ ^ 2 - ‖w - y₀‖ ^ 2
  have hgs : ContDiff ℝ ∞ g := contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hsm : ContMDiffOn I 𝓘(ℝ) ∞ (g ∘ φ) φ.source := hgs.contMDiff.comp_contMDiffOn hφ
  have h1 : MDifferentiableAt I 𝓘(ℝ) (g ∘ φ) (φ.symm z) :=
    (hsm.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hzt))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, F) I φ.symm z :=
    (hφs.contMDiffAt (φ.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp z h1 h2
  have h4 : (g ∘ φ) ∘ φ.symm =ᶠ[𝓝 z] g := by
    filter_upwards [φ.open_target.mem_nhds hzt] with w hw
    simp [φ.right_inv hw]
  rw [h4.mfderiv_eq, h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at h3
  have h5 : HasFDerivAt g (0 - 2 • (innerSL ℝ (z - y₀)).comp (ContinuousLinearMap.id ℝ F)) z :=
    (hasFDerivAt_const _ _).sub ((hasFDerivAt_id z).sub_const y₀).norm_sq
  rw [h5.fderiv] at h3
  have h6 := DFunLike.congr_fun h3 (z - y₀)
  change (0 : ℝ) - 2 • inner ℝ (z - y₀) (z - y₀) = 0 at h6 -- apply both sides to `z - y₀`
  rw [real_inner_self_eq_norm_sq, hzn] at h6
  simp [hρ.ne'] at h6

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T3Space M]
  [SecondCountableTopology M] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [MeasurableSpace M] [BorelSpace M] in
/-- The complement of a small coordinate ball has smooth boundary, contained in the coordinate
sphere. -/
private lemma hasSmoothBoundary_compl_ball [T2Space M] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (φ : OpenPartialHomeomorph M F)
    (hφ : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    (hφs : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target) [ProperSpace F] {y₀ : F} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : Metric.closedBall y₀ ρ ⊆ φ.target) :
    HasSmoothBoundary I (φ.symm '' Metric.closedBall y₀ ρ)ᶜ ∧
      frontier (φ.symm '' Metric.closedBall y₀ ρ)ᶜ ⊆ φ.symm '' Metric.sphere y₀ ρ := by
  set B := φ.symm '' Metric.closedBall y₀ ρ
  have hBc : IsClosed B := ((isCompact_closedBall y₀ ρ).image_of_continuousOn
    (φ.continuousOn_symm.mono hsub)).isClosed
  have hfr : frontier Bᶜ ⊆ φ.symm '' Metric.sphere y₀ ρ := by
    rw [frontier_compl, hBc.frontier_eq]
    rintro q ⟨⟨z, hz, rfl⟩, hq⟩
    refine ⟨z, le_antisymm (Metric.mem_closedBall.1 hz) (not_lt.1 fun h ↦ hq ?_), rfl⟩
    have hbt : Metric.ball y₀ ρ ⊆ φ.target := Metric.ball_subset_closedBall.trans hsub
    refine interior_maximal (image_mono Metric.ball_subset_closedBall)
      (φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hbt) ⟨z, h, rfl⟩
  refine ⟨fun q hq ↦ ?_, hfr⟩
  obtain ⟨z, hz, rfl⟩ := hfr hq
  have hzt : z ∈ φ.target := hsub (Metric.sphere_subset_closedBall hz)
  set g : F → ℝ := fun w ↦ ρ ^ 2 - ‖w - y₀‖ ^ 2 with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hsm : ContMDiffOn I 𝓘(ℝ) ∞ (g ∘ φ) φ.source := hgs.contMDiff.comp_contMDiffOn hφ
  have hzn : ‖z - y₀‖ = ρ := mem_sphere_iff_norm.1 hz
  refine ⟨φ.source, φ.open_source, φ.map_target hzt, g ∘ φ, hsm, ?_,
    mfderiv_sq_sub_norm_sq_comp_ne_zero φ hφ hφs hρ hzt hzn, ?_⟩
  · simp [hg, φ.right_inv hzt, hzn]
  · ext x
    constructor
    · rintro ⟨hx, hxs⟩
      refine ⟨hxs, ?_⟩
      have : ρ < ‖φ x - y₀‖ := not_le.1 fun h ↦ hx ⟨φ x, mem_closedBall_iff_norm.2 h,
        φ.left_inv hxs⟩
      simp only [hg, Function.comp_apply]
      nlinarith [norm_nonneg (φ x - y₀)]
    · rintro ⟨hxs, hx⟩
      refine ⟨?_, hxs⟩
      rintro ⟨w, hw, rfl⟩
      simp only [hg, Function.comp_apply, φ.right_inv (hsub hw)] at hx
      have := mem_closedBall_iff_norm.1 hw
      nlinarith [norm_nonneg (w - y₀)]

/-- A continuous function `f ≥ 0` on `[0, R)` with `f a ≤ C aⁿ`, `n ≠ 0`, takes every value
`t ∈ (0, f ρ₁)`, `ρ₁ < R`, at a point of `(0, ρ₁]`. -/
private lemma exists_pos_radius {f : ℝ → ℝ} {C R ρ₁ t : ℝ} {n : ℕ} (hn : n ≠ 0) (hρ₁ : 0 < ρ₁)
    (hρ₁R : ρ₁ < R) (hcont : ∀ ρ < R, ContinuousAt f ρ) (hf : ∀ a, 0 ≤ a → a ≤ R → f a ≤ C * a ^ n)
    (ht : t ∈ Ioo 0 (f ρ₁)) : ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ f ρ = t := by
  obtain ⟨a, ⟨haρ, haf⟩, ha0⟩ : ∃ a, (a < ρ₁ ∧ C * a ^ n < t) ∧ 0 < a := by
    have h1 : Tendsto (fun a : ℝ ↦ C * a ^ n) (𝓝 0) (𝓝 0) := by
      have : Continuous fun a : ℝ ↦ C * a ^ n := by fun_prop
      simpa [zero_pow hn] using this.tendsto 0
    have h0 : ∀ᶠ a in 𝓝 (0 : ℝ), a < ρ₁ := Iio_mem_nhds hρ₁
    have h2 := h0.and (h1.eventually_lt_const ht.1)
    exact ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨ρ, hρ, hfρ⟩ : t ∈ f '' Icc a ρ₁ := by
    refine intermediate_value_Icc haρ.le (fun ρ hρ ↦ (hcont ρ
      (hρ.2.trans_lt hρ₁R)).continuousWithinAt) ⟨?_, ht.2.le⟩
    exact (hf a ha0.le (haρ.le.trans hρ₁R.le)).trans haf.le
  exact ⟨ρ, ha0.trans_le hρ.1, hρ.2, hfρ⟩

/-- The area estimate of a small ball: if `a ≤ C ρⁿ⁻¹` and `w ρⁿ ≤ 2ⁿ t`, `ρ ≤ 1`, then
`a² ≤ (C² 2ⁿ / w) t`. -/
private lemma sq_mul_pow_le {C w ρ t : ℝ} {n : ℕ} (hn : 2 ≤ n) (hw : 0 < w) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (h : w * ρ ^ n ≤ 2 ^ n * t) :
    (C * ρ ^ (n - 1)) ^ 2 ≤ C ^ 2 * 2 ^ n / w * t := by
  have hpow : (ρ ^ (n - 1)) ^ 2 ≤ ρ ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ hρ1 (by omega)
  rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ hw]
  calc C ^ 2 * (ρ ^ (n - 1)) ^ 2 * w ≤ C ^ 2 * (w * ρ ^ n) := by
        rw [mul_assoc, mul_comm w]; gcongr
    _ ≤ C ^ 2 * (2 ^ n * t) := by gcongr
    _ = _ := by ring

omit [I.Boundaryless] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- A chart contains closed balls of all the small radii around the image of the point. -/
private lemma exists_closedBall_subset_target {F : Type*} [PseudoMetricSpace F]
    (φ : OpenPartialHomeomorph M F) {p : M} (hp : p ∈ φ.source) :
    ∃ R > (0 : ℝ), R ≤ 1 ∧ ∀ ρ ≤ R, Metric.closedBall (φ p) ρ ⊆ φ.target := by
  obtain ⟨R₀, hR₀, hR₀s⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hp))
  exact ⟨min R₀ 1, lt_min hR₀ one_pos, min_le_right _ _, fun ρ hρ ↦
    (Metric.closedBall_subset_closedBall (hρ.trans (min_le_left _ _))).trans hR₀s⟩

omit [I.Boundaryless] in
/-- The complement of a small ball of a chart which is `2`-Lipschitz in both directions: it has
smooth boundary, its volume is `|M|` minus that of the ball, and the area of its boundary is at most
a constant times `ρⁿ⁻¹`. -/
private lemma compl_image_symm_closedBall [CompactSpace M] {n : ℕ} (hn : 0 < n)
    (hn' : finrank ℝ E = n) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hφ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ φ.source)
    (hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ.symm φ.target)
    (hLs : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      LipschitzOnWith 2 φ.symm φ.target)
    {y₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall y₀ ρ ⊆ φ.target) :
    let B := φ.symm '' Metric.closedBall y₀ ρ
    IsOpen Bᶜ ∧ HasSmoothBoundary I Bᶜ ∧
      riemannianVolume I M Bᶜ = riemannianVolume I M univ -
        ENNReal.ofReal (riemannianVolume I M B).toReal ∧
      hypersurfaceMeasure I M (frontier Bᶜ) ≤ ENNReal.ofReal (2 ^ (n - 1) *
        (n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) * ρ ^ (n - 1)) := by
  intro B
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hBc : IsClosed B := ((isCompact_closedBall y₀ ρ).image_of_continuousOn
    (φ.continuousOn_symm.mono hsub)).isClosed
  obtain ⟨hsm, hfr⟩ := hasSmoothBoundary_compl_ball φ hφ hφs hρ hsub
  refine ⟨hBc.isOpen_compl, hsm, ?_, ?_⟩
  · rw [measure_compl hBc.measurableSet (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  subst hn'
  change μHE[finrank ℝ E - 1] (frontier Bᶜ) ≤ _ -- the area of a hypersurface
  exact (measure_mono hfr).trans (measure_image_symm_sphere_le φ hn hLs hρ hsub)

/-- On a compact manifold of dimension at least `2` there are open sets with smooth boundary whose
volume is `|M| - t`, for all small `t > 0`, and whose boundary has area at most `√(K t)`. -/
private lemma exists_small_balls [CompactSpace M] [Nonempty M] (hdim : 2 ≤ finrank ℝ E) :
    ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ Ioo 0 δ, ∃ A : Set M, IsOpen A ∧ HasSmoothBoundary I A ∧
      riemannianVolume I M A = riemannianVolume I M univ - ENNReal.ofReal t ∧
      hypersurfaceMeasure I M (frontier A) ^ 2 ≤ ENNReal.ofReal (K * t) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  set n := finrank ℝ E
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨φ, hp, hφ, hφs, hL, hLs, -⟩ := exists_chart_lipschitzOnWith (I := I) p (r := 2) one_lt_two
  set y₀ := φ p
  obtain ⟨R, hR, hR1, hsub⟩ := exists_closedBall_subset_target φ hp
  set B : ℝ → Set M := fun ρ ↦ φ.symm '' Metric.closedBall y₀ ρ
  set w := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hw0 : 0 < w.toReal := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have hvol : riemannianVolume I M = μHE[n] := riemannianVolume_eq_euclideanHausdorffMeasure I M
  have : IsFiniteMeasure (μHE[n] : Measure M) := hvol ▸ inferInstance
  have hbounds : ∀ ρ, 0 ≤ ρ → ρ ≤ R → (riemannianVolume I M (B ρ)).toReal ≤
      2 ^ n * w.toReal * ρ ^ n ∧ w.toReal * ρ ^ n ≤ 2 ^ n * (riemannianVolume I M (B ρ)).toReal :=
    fun ρ h0 hρ ↦ by
      rw [hvol]
      exact measure_image_symm_closedBall_bounds φ hL hLs h0 (hsub ρ hρ)
  set f : ℝ → ℝ := fun ρ ↦ (riemannianVolume I M (B ρ)).toReal
  have hcont : ∀ ρ₀ < R, ContinuousAt f ρ₀ := fun ρ₀ hρ₀ ↦ by
    simp only [f, hvol]
    exact continuousAt_measure_image_symm_closedBall (n := n) φ (by omega) hLs (hsub R le_rfl) hρ₀
  -- conclusion
  set C₁ : ℝ := 2 ^ (n - 1) * (n * w.toReal)
  have : 0 < C₁ := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  set ρ₁ := R / 2 with hρ₁
  have hfρ₁ : 0 < f ρ₁ := by
    have h := (hbounds ρ₁ (by positivity) (by linarith)).2
    have : 0 < w.toReal * ρ₁ ^ n := by positivity
    exact pos_of_mul_pos_right (this.trans_le h) (by positivity)
  refine ⟨C₁ ^ 2 * 2 ^ n / w.toReal, by positivity, f ρ₁, hfρ₁, fun t ht ↦ ?_⟩
  have hρ₁R : ρ₁ < R := by linarith
  obtain ⟨ρ, hρ0, hρρ₁, hfρ⟩ := exists_pos_radius (f := f) (C := 2 ^ n * w.toReal)
    (by omega : n ≠ 0) (by positivity : 0 < ρ₁) hρ₁R hcont
    (fun a ha haR ↦ (hbounds a ha haR).1) ht
  have hρR : ρ ≤ R := hρρ₁.trans hρ₁R.le
  obtain ⟨hopen, hsm, hvolc, harea⟩ := compl_image_symm_closedBall (I := I) (by omega : 0 < n)
    rfl φ hφ hφs hLs hρ0 (hsub ρ hρR)
  refine ⟨(B ρ)ᶜ, hopen, hsm, hfρ ▸ hvolc, ?_⟩
  refine (pow_le_pow_left harea 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  have h := (hbounds ρ hρ0.le hρR).2
  change w.toReal * ρ ^ n ≤ 2 ^ n * f ρ at h -- `f ρ` is the volume of the ball
  rw [hfρ] at h
  exact ENNReal.ofReal_le_ofReal (sq_mul_pow_le hdim hw0 hρ0.le (hρR.trans hR1) h)

/-- **The profile near the total volume.** On a compact manifold of dimension at least `2`, if the
isoperimetric inequality holds with `h`, then `h x ≤ C (|M| - x)` for `x ∈ (0, |M|)` near `|M|`. -/
theorem IsoperimetricInequality.exists_le_mul_sub [CompactSpace M]
    (hdim : 2 ≤ finrank ℝ E) {h : ℝ → ℝ}
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ massInterval (riemannianVolume I M univ),
      (riemannianVolume I M univ).toReal - δ < x →
      h x ≤ C * ((riemannianVolume I M univ).toReal - x) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨1, one_pos, 1, one_pos, fun x hx _ ↦ ?_⟩
    have h2 := hx.2
    rw [univ_eq_empty_iff.2 hM, measure_empty] at h2
    exact absurd h2 ENNReal.not_lt_zero
  obtain ⟨K, hK, δ, hδ, hA⟩ := exists_small_balls (I := I) (M := M) hdim
  refine ⟨K, hK, δ, hδ, fun x hx hxδ ↦ ?_⟩
  set V := riemannianVolume I M univ
  have hVt : V ≠ ⊤ := measure_ne_top _ _
  have hxV : x < V.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hx.1.le hVt).1 hx.2
  obtain ⟨A, hAo, hAs, hAv, hAa⟩ := hA (V.toReal - x) ⟨sub_pos.2 hxV, by linarith⟩
  have hAx : (riemannianVolume I M A).toReal = x := by
    rw [hAv, ENNReal.toReal_sub_of_le, ENNReal.toReal_ofReal (sub_nonneg.2 hxV.le)]
    · ring
    · exact (ENNReal.ofReal_le_iff_le_toReal hVt).2 (by linarith [hx.1])
    · exact hVt
  have h1 := hiso.le_sq hAo isClosed_closure.isCompact hAs (by rw [hAx]; exact hx)
  rw [hAx] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le (sub_nonneg.2 hxV.le))).1 (h1.trans hAa)

end AnalysisToolkit.RiemannianManifold
