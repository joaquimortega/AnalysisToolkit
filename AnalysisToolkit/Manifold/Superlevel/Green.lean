/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Levels
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# The integral of the gradient on the level sets

## Main definitions and results

* `AnalysisToolkit.RiemannianManifold.levelGrad I u U r`: `∫ |∇u| dℋⁿ⁻¹` on the regular part of the
  level set `{u = r}`.
* `AnalysisToolkit.RiemannianManifold.ae_levelGrad_le_of_lt`: if `-c ≤ Δu` above `τ`, then for every
  `r₀ > τ`, `levelGrad r ≤ c |{u ≥ r₀}|` for almost every `r > r₀`.

The estimate is not obtained from the Gauss–Green theorem on the superlevel sets: Green's identity
is tested with functions `φ(u)`.

**Provenance.** MR4895872, `Geometry/Morse.lean`; see `AnalysisToolkit.Manifold.Superlevel.Levels`.
The extension lemma `exists_contMDiff_eventuallyEq` is now stated for every class `Cⁿ`, `n ≤ ∞`.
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

variable {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ} {h : ℝ → ℝ}

variable (I) in
/-- `∫ |∇u| dℋⁿ⁻¹` on the set of regular points of `u` in `U` with `u = r`. -/
noncomputable def levelGrad (u : M → ℝ) (U : Set M) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in regularSet I u U ∩ u ⁻¹' {r}, ‖mgradient I u x‖ₑ ∂hypersurfaceMeasure I M

/-- `r ↦ ∫_{u = r} |∇u| dℋ` is a.e.-measurable. -/
private lemma aemeasurable_levelGrad (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) :
    AEMeasurable (levelGrad I u U) volume := by
  have hV := isOpen_regularSet (I := I) hUo hu
  have h := aemeasurable_lintegral_level (I := I) (u := u) hV
    (hu.mono regularSet_subset)
    (measurable_indicator_enorm_mgradient hUo hu)
  refine h.congr (Eventually.of_forall fun r ↦ setLIntegral_congr_fun ?_ fun x hx ↦ ?_)
  · exact measurableSet_regularSet_inter_preimage hUo hu (measurableSet_singleton r)
  · simp [indicator_of_mem hx.1]

/-- The coarea formula for `∫_U ψ(u) |∇u|²`: it is `∫ ψ(r) (∫_{u = r} |∇u| dℋⁿ⁻¹) dr`. -/
lemma lintegral_comp_mul_sq_enorm_mgradient (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫⁻ x in U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M =
      ∫⁻ r, ENNReal.ofReal (ψ r) * levelGrad I u U r := by
  have hV := isOpen_regularSet (I := I) hUo hu
  set V := regularSet I u U
  set N := V.indicator fun x ↦ ‖mgradient I u x‖ₑ with hN
  set G := V.indicator u with hG
  set f := fun x ↦ ENNReal.ofReal (ψ (G x)) * N x with hf
  have hfm : Measurable f :=
    (hψ.comp (measurable_indicator_self hUo hu)).ennreal_ofReal.mul
      (measurable_indicator_enorm_mgradient hUo hu)
  have hco := lintegral_mul_enorm_mgradient_eq (I := I) (u := u) hV
    (hu.mono regularSet_subset) hfm
  have hl : ∫⁻ x in V, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      ∫⁻ x in U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M := by
    have h1 : ∀ x ∈ U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 =
        V.indicator (fun x ↦ f x * ‖mgradient I u x‖ₑ) x := by
      intro x hx
      by_cases h : x ∈ V
      · rw [indicator_of_mem h, hf]
        simp only [hG, hN, indicator_of_mem h, pow_two, mul_assoc]
      · have h0 : mgradient I u x = 0 := not_not.1 fun h' ↦ h ⟨hx, h'⟩
        rw [indicator_of_notMem h, h0]
        simp
    rw [setLIntegral_congr_fun hUo.measurableSet h1, lintegral_indicator hV.measurableSet,
      Measure.restrict_restrict hV.measurableSet, inter_eq_left.2 regularSet_subset]
  have hr : ∀ r, ∫⁻ x in V ∩ u ⁻¹' {r}, f x ∂hypersurfaceMeasure I M =
      ENNReal.ofReal (ψ r) * levelGrad I u U r := by
    intro r
    have hmeas := measurableSet_regularSet_inter_preimage (I := I) hUo hu
      (measurableSet_singleton r)
    rw [levelGrad, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hmeas fun x hx ↦ ?_
    have hux : u x = r := hx.2
    simp only [hf, hG, hN, indicator_of_mem hx.1, hux]
  rw [hl] at hco
  simp_rw [hr] at hco
  exact hco

omit [I.Boundaryless] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] [MeasurableSpace M]
  [BorelSpace M] in
/-- A function of class `Cⁿ` on an open set `U` is, near a closed set `K ⊆ U`, equal to a function
of class `Cⁿ` on the whole manifold. -/
lemma exists_contMDiff_eventuallyEq {n : ℕ∞} (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) n u U)
    {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) n g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] u := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hUo hKU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := n)
    hK (hKV.trans (interior_maximal subset_closure hV))
  refine ⟨fun x ↦ χ x * u x, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ U
    · exact (χ.contMDiff x).mul (hu.contMDiffAt (hUo.mem_nhds hx))
    · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hx (hVU h)] with y hy
      rw [h0 y hy, zero_mul]
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_mul]

/-- The primitive `φ(s) = ∫_{r₀}^s ψ` of a test function `ψ ≥ 0` supported above `r₀`. -/
private lemma exists_primitive_test {r₀ : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ r, 0 ≤ ψ r) (hψs : tsupport ψ ⊆ Ioi r₀) :
    ∃ r₁, r₀ < r₁ ∧ (∀ r < r₁, ψ r = 0) ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (∀ s, HasDerivAt φ (ψ s) s) ∧ (∀ s < r₁, φ s = 0) ∧
      ∀ s, r₀ ≤ s → 0 ≤ φ s ∧ φ s ≤ ∫ r, ψ r := by
  obtain ⟨r₁, hr₁, hr₁s⟩ : ∃ r₁, r₀ < r₁ ∧ tsupport ψ ⊆ Ici r₁ := by
    rcases (tsupport ψ).eq_empty_or_nonempty with h | h
    · exact ⟨r₀ + 1, by simp, by simp [h]⟩
    · obtain ⟨m, hm, hmin⟩ := IsCompact.exists_isLeast hψc h
      exact ⟨m, hψs hm, fun x hx ↦ hmin hx⟩
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  set φ : ℝ → ℝ := fun s ↦ ∫ r in r₀..s, ψ r
  have hφd : ∀ s, HasDerivAt φ (ψ s) s := fun s ↦ hψ.continuous.integral_hasStrictDerivAt r₀ s
    |>.hasDerivAt
  have hφs : ContDiff ℝ 2 φ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hφd s).differentiableAt, by simp, ?_⟩
    rw [show deriv φ = ψ from funext fun s ↦ (hφd s).deriv]
    exact hψ.of_le (by exact_mod_cast le_top)
  have hψ0' : ∀ r < r₁, ψ r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ not_le.2 hr (hr₁s h)
  refine ⟨r₁, hr₁, hψ0', φ, hφs, hφd, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr ↦ hψ0' r ?_)
    exact hr.2.trans_lt (max_lt hr₁ hs)
  · refine ⟨intervalIntegral.integral_nonneg hs fun r _ ↦ hψ0 r, ?_⟩
    simp only [φ]
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_le_integral hψi (Eventually.of_forall hψ0)

omit [I.Boundaryless] [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsManifold I ∞ M] in
/-- The function `φ(u)`, extended by `0` outside `U`, is of class `C¹` with support in a compact
superlevel set, if `φ` vanishes below the level. -/
private lemma contMDiff_indicator_comp (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {r₁ : ℝ} (hK : IsCompact {x ∈ U | r₁ ≤ u x}) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s < r₁, φ s = 0) :
    ContMDiff I 𝓘(ℝ) 1 (U.indicator (φ ∘ u)) ∧
      tsupport (U.indicator (φ ∘ u)) ⊆ {x ∈ U | r₁ ≤ u x} := by
  have hFK : ∀ x ∉ {x ∈ U | r₁ ≤ u x}, U.indicator (φ ∘ u) x = 0 := by
    intro x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      exact hφ0 _ (not_le.1 fun h ↦ hx ⟨hxU, h⟩)
    · exact indicator_of_notMem hxU _
  refine ⟨fun x ↦ ?_,
    closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (hFK x h)) hK.isClosed⟩
  by_cases hx : x ∈ U
  · refine ContMDiffAt.congr_of_eventuallyEq (f := φ ∘ u) ?_ ?_
    · exact ((hφ.contMDiff.contMDiffAt).comp x
        (hu.contMDiffAt (hUo.mem_nhds hx))).of_le one_le_two
    · filter_upwards [hUo.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
  · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hx h.1] with y hy
    exact hFK y hy

omit [I.Boundaryless] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- `⟪∇(φ(u)), ∇g⟫ = ψ(u) |∇u|²`, where `φ' = ψ` and `g = u` near the support of `φ(u)`. -/
private lemma inner_mgradient_indicator_comp (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) {r₁ : ℝ} {φ ψ : ℝ → ℝ} {g : M → ℝ}
    (hφd : ∀ s, HasDerivAt φ (ψ s) s) (hψ0 : ∀ r < r₁, ψ r = 0)
    (hsupp : tsupport (U.indicator (φ ∘ u)) ⊆ {x ∈ U | r₁ ≤ u x})
    (hgu : ∀ x ∈ {x ∈ U | r₁ ≤ u x}, g =ᶠ[𝓝 x] u) (x : M) :
    inner ℝ (mgradient I (U.indicator (φ ∘ u)) x) (mgradient I g x) =
      U.indicator (fun x ↦ ψ (u x) * ‖mgradient I u x‖ ^ 2) x := by
  by_cases hx : x ∈ {x ∈ U | r₁ ≤ u x}
  · have hum : MDifferentiableAt I 𝓘(ℝ) u x :=
      (hu.contMDiffAt (hUo.mem_nhds hx.1)).mdifferentiableAt two_ne_zero
    have hF : U.indicator (φ ∘ u) =ᶠ[𝓝 x] φ ∘ u := by
      filter_upwards [hUo.mem_nhds hx.1] with y hy
      exact indicator_of_mem hy _
    have h1 : mgradient I (U.indicator (φ ∘ u)) x = ψ (u x) • mgradient I u x := by
      rw [← mgradient_comp_hasDerivAt (hφd (u x)) hum, mgradient_def, mgradient_def,
        hF.mvfderiv_eq]
    have h2 : mgradient I g x = mgradient I u x := by
      rw [mgradient_def, mgradient_def, (hgu x hx).mvfderiv_eq]
    rw [h1, h2, indicator_of_mem hx.1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · have h1 : mgradient I (U.indicator (φ ∘ u)) x = 0 :=
      mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    rw [h1, inner_zero_left]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, hψ0 _ (not_le.1 fun h ↦ hx ⟨hxU, h⟩), zero_mul]
    · rw [indicator_of_notMem hxU]

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The pointwise bound in Green's identity tested with `F = φ(u)`: `-F Δg ≤ c ∫ ψ` on
`{u ≥ r₀}`, and `F` vanishes outside. -/
private lemma neg_indicator_comp_mul_laplaceBeltrami_le
    (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 ≤ c) {r₀ r₁ C : ℝ} (hr₀ : τ < r₀)
    (hr₁ : r₀ < r₁) (hC : 0 ≤ C) {φ : ℝ → ℝ} {g : M → ℝ}
    (hφle : ∀ r, r₀ ≤ r → 0 ≤ φ r ∧ φ r ≤ C)
    (hsupp : tsupport (U.indicator (φ ∘ u)) ⊆ {x ∈ U | r₁ ≤ u x})
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hgu : ∀ x ∈ {x ∈ U | r₁ ≤ u x}, g =ᶠ[𝓝 x] u) (x : M) :
    -(U.indicator (φ ∘ u) x * laplaceBeltrami I g x) ≤
      {x ∈ U | r₀ ≤ u x}.indicator (fun _ ↦ c * C) x := by
  by_cases hx : x ∈ {x ∈ U | r₁ ≤ u x}
  · have hx₀ : x ∈ {x ∈ U | r₀ ≤ u x} := ⟨hx.1, hr₁.le.trans hx.2⟩
    have hΔ : laplaceBeltrami I g x = laplaceBeltrami I u x :=
      laplaceBeltrami_congr_of_eventuallyEq I (hg x) (hgu x hx)
    have hlow := hu.le_laplacian x hx.1
      (hr₀.trans_le (EReal.coe_le_coe_iff.2 hx₀.2))
    have hFx : U.indicator (φ ∘ u) x = φ (u x) := indicator_of_mem hx.1 _
    obtain ⟨h0, h1⟩ := hφle (u x) hx₀.2
    rw [indicator_of_mem hx₀, hΔ, hFx]
    nlinarith [mul_le_mul_of_nonneg_left hlow h0, mul_le_mul_of_nonneg_left h1 hc]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), zero_mul, neg_zero]
    exact indicator_nonneg (fun _ _ ↦ mul_nonneg hc hC) x

omit [I.Boundaryless] [T3Space M] in
/-- `∫_U ψ(u) |∇u|²` as a Bochner integral, for `ψ ≥ 0`. -/
private lemma setLIntegral_comp_mul_sq_eq_ofReal_integral (hUo : IsOpen U) {ψ : ℝ → ℝ}
    (hψ0 : ∀ r, 0 ≤ ψ r)
    (hQi : Integrable (U.indicator fun x ↦ ψ (u x) * ‖mgradient I u x‖ ^ 2)
      (riemannianVolume I M)) :
    ∫⁻ x in U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M =
      ENNReal.ofReal (∫ x, U.indicator (fun x ↦ ψ (u x) * ‖mgradient I u x‖ ^ 2) x
        ∂riemannianVolume I M) := by
  rw [ofReal_integral_eq_lintegral_ofReal hQi (Eventually.of_forall fun x ↦
      indicator_nonneg (fun y _ ↦ mul_nonneg (hψ0 _) (sq_nonneg _)) x),
    ← lintegral_indicator hUo.measurableSet]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_mul (hψ0 _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- Green's identity tested with `φ(u)`, where `φ' = ψ` is supported above the level `r₀`. -/
private lemma setLIntegral_comp_mul_sq_le (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 ≤ c)
    {r₀ : ℝ} (hr₀ : τ < r₀) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ r, 0 ≤ ψ r) (hψs : tsupport ψ ⊆ Ioi r₀) :
    ∫⁻ x in U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M ≤
      ENNReal.ofReal (c * ∫ r, ψ r) * riemannianVolume I M {x ∈ U | r₀ ≤ u x} := by
  obtain ⟨r₁, hr₁, hψ0', φ, hφs, hφd, hφ0, hφle⟩ := exists_primitive_test hψ hψc hψ0 hψs
  set K := {x ∈ U | r₁ ≤ u x}
  have hK : IsCompact K := hu.isCompact r₁ (hr₀.trans (EReal.coe_lt_coe_iff.2 hr₁))
  obtain ⟨hFs, hFsupp⟩ := contMDiff_indicator_comp hu.isOpen hu.contMDiffOn hK hφs hφ0
  set F := U.indicator (φ ∘ u)
  have hFc : HasCompactSupport F := hK.of_isClosed_subset (isClosed_tsupport _) hFsupp
  obtain ⟨g, hg, hgu⟩ := exists_contMDiff_eventuallyEq hu.isOpen hu.contMDiffOn hK.isClosed
    (fun x hx ↦ hx.1)
  set Q := U.indicator fun x ↦ ψ (u x) * ‖mgradient I u x‖ ^ 2
  have hinner : ∀ x, inner ℝ (mgradient I F x) (mgradient I g x) = Q x :=
    inner_mgradient_indicator_comp hu.isOpen hu.contMDiffOn hφd hψ0' hFsupp hgu
  set K₀ := {x ∈ U | r₀ ≤ u x}
  have hK₀ : IsCompact K₀ := hu.isCompact r₀ hr₀
  have hint : 0 ≤ c * ∫ r, ψ r := mul_nonneg hc (integral_nonneg hψ0)
  have hbound : ∀ x, -(F x * laplaceBeltrami I g x) ≤
      K₀.indicator (fun _ ↦ c * ∫ r, ψ r) x :=
    neg_indicator_comp_mul_laplaceBeltrami_le hu hc hr₀ hr₁ (integral_nonneg hψ0) hφle hFsupp
      hg hgu
  have hQi : Integrable Q (riemannianVolume I M) := by
    have hQc : Continuous Q := by
      rw [← funext hinner]
      exact continuous_inner_mgradient hFs (hg.of_le one_le_two)
    refine hQc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ by_contra fun h ↦ hx ?_) hK.isClosed))
    rw [← hinner, mgradient_eq_zero_of_notMem_tsupport fun h' ↦ h (hFsupp h'), inner_zero_left]
  have hmono : ∫ x, Q x ∂riemannianVolume I M ≤
      ∫ x, K₀.indicator (fun _ ↦ c * ∫ r, ψ r) x ∂riemannianVolume I M := by
    have hgreen := integral_mul_laplaceBeltrami (I := I) hFs hFc hg
    have : ∫ x, Q x ∂riemannianVolume I M =
        ∫ x, -(F x * laplaceBeltrami I g x) ∂riemannianVolume I M := by
      rw [integral_neg, hgreen, neg_neg]
      exact (integral_congr_ae (Eventually.of_forall hinner)).symm
    rw [this]
    exact integral_mono (hFs.continuous.mul (continuous_laplaceBeltrami hg)
      |>.integrable_of_hasCompactSupport hFc.mul_right).neg
      ((integrable_indicator_iff hK₀.measurableSet).2 (integrableOn_const hK₀.measure_lt_top.ne))
      hbound
  have hlhs : ∫⁻ x in U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M =
      ENNReal.ofReal (∫ x, Q x ∂riemannianVolume I M) :=
    setLIntegral_comp_mul_sq_eq_ofReal_integral hu.isOpen hψ0 hQi
  rw [hlhs, ← ofReal_measureReal hK₀.measure_lt_top.ne, ← ENNReal.ofReal_mul hint]
  refine ENNReal.ofReal_le_ofReal (hmono.trans_eq ?_)
  rw [integral_indicator_const _ hK₀.measurableSet, smul_eq_mul, mul_comm]

/-- The integral of `∫ |∇u| dℋ` on an interval of levels above `r₀`. -/
private lemma setLIntegral_levelGrad_le (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 ≤ c)
    {r₀ p q : ℝ} (hr₀ : τ < r₀) (hp : r₀ < p) (hpq : p < q) :
    ∫⁻ r in Icc p q, levelGrad I u U r ≤
      ENNReal.ofReal (c * (q - p)) * riemannianVolume I M {x ∈ U | r₀ ≤ u x} := by
  set W := riemannianVolume I M {x ∈ U | r₀ ≤ u x}
  have hWt : W ≠ ⊤ := (hu.isCompact r₀ hr₀).measure_lt_top.ne
  have key : ∀ δ, 0 < δ → δ < p - r₀ →
      ∫⁻ r in Icc p q, levelGrad I u U r ≤ ENNReal.ofReal (c * (q - p + 2 * δ)) * W := by
    intro δ hδ hδp
    let b : ContDiffBump ((p + q) / 2) :=
      ⟨(q - p) / 2, (q - p) / 2 + δ, by linarith, by linarith⟩
    have hbs : tsupport b ⊆ Ioi r₀ := by
      rw [b.tsupport_eq, Real.closedBall_eq_Icc]
      intro x hx
      have h1 : (p + q) / 2 - ((q - p) / 2 + δ) ≤ x := hx.1
      exact mem_Ioi.2 (by linarith)
    have h1 := setLIntegral_comp_mul_sq_le hu hc hr₀ b.contDiff b.hasCompactSupport
      (fun _ ↦ b.nonneg) hbs
    rw [lintegral_comp_mul_sq_enorm_mgradient hu.isOpen (hu.contMDiffOn.of_le one_le_two)
      b.continuous.measurable] at h1
    have h2 : ∫ r, b r ≤ q - p + 2 * δ := by
      have h3 : ∫ r, b r ≤ volume.real (Metric.closedBall ((p + q) / 2) b.rOut) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := Metric.closedBall ((p + q) / 2) b.rOut) fun x hx ↦ ?_]
        · refine (setIntegral_mono_on b.integrable.integrableOn
            (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
            (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ b.le_one).trans_eq ?_
          simp
        · exact b.zero_of_le_dist (le_of_not_ge fun h ↦ hx h)
      refine h3.trans_eq ?_
      rw [Real.volume_real_closedBall (by linarith [b.rIn_pos, b.rIn_lt_rOut])]
      ring
    calc ∫⁻ r in Icc p q, levelGrad I u U r
        = ∫⁻ r in Icc p q, ENNReal.ofReal (b r) * levelGrad I u U r := by
          refine setLIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
          have : b r = 1 := b.one_of_mem_closedBall (by
            rw [Real.closedBall_eq_Icc]
            -- `(p + q) / 2` is the centre of `b` and `(q - p) / 2` its inner radius
            change r ∈ Icc ((p + q) / 2 - (q - p) / 2) ((p + q) / 2 + (q - p) / 2)
            exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          simp [this]
      _ ≤ ∫⁻ r, ENNReal.ofReal (b r) * levelGrad I u U r := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (c * ∫ r, b r) * W := h1
      _ ≤ _ := by gcongr
  have ht : Tendsto (fun δ ↦ ENNReal.ofReal (c * (q - p + 2 * δ)) * W) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c * (q - p)) * W)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hWt)
    have : Continuous fun δ : ℝ ↦ c * (q - p + 2 * δ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hp)] with δ hδ
  exact key δ hδ.1 hδ.2

/-- **Differentiation of an integral bound**: if `∫_{[r, y]} g ≤ K (y - r)` for all
`a < r < y < b`, then `g ≤ K` almost everywhere on `(a, b)`. -/
private lemma ae_le_of_setLIntegral_Icc_le {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume)
    {a b K : ℝ} (hK : 0 ≤ K) (hab : a < b) (hfin : ∫⁻ r in Icc a b, g r ≠ ⊤)
    (h : ∀ r y, a < r → r < y → y < b → ∫⁻ t in Icc r y, g t ≤ ENNReal.ofReal (K * (y - r))) :
    ∀ᵐ r : ℝ, r ∈ Ioo a b → g r ≤ ENNReal.ofReal K := by
  have hm := hg.restrict (s := Icc a b)
  have htop := (ae_restrict_iff' measurableSet_Icc).1 (ae_lt_top' hm hfin)
  have hi : IntervalIntegrable (fun r ↦ (g r).toReal) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
      (integrable_toReal_of_lintegral_ne_top hm hfin)
  filter_upwards [hi.ae_hasDerivAt_integral, htop] with r hr hr' hmem
  have hmem' : r ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hmem
  have hd := hr hmem' a left_mem_uIcc
  have hslope : ∀ y ∈ Ioo r b,
      slope (fun x ↦ ∫ t in a..x, (g t).toReal) r y ≤ K := by
    intro y hy
    have hay : a < y := hmem.1.trans hy.1
    have hsub : ∫⁻ t in Icc r y, g t ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (lintegral_mono_set (Icc_subset_Icc hmem.1.le hy.2.le))
    have h1 : ∫ t in r..y, (g t).toReal ≤ K * (y - r) := by
      have hm' := hg.restrict (s := Icc r y)
      rw [intervalIntegral.integral_of_le hy.1.le, ← integral_Icc_eq_integral_Ioc,
        integral_toReal hm' (ae_lt_top' hm' hsub)]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h r y hmem.1 hy.1 hy.2)).trans_eq ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg hK (sub_nonneg.2 hy.1.le))]
    have hsub1 : uIcc a y ⊆ uIcc a b := by
      rw [uIcc_of_le hay.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hy.2.le
    have hsub2 : uIcc a r ⊆ uIcc a b := by
      rw [uIcc_of_le hmem.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hmem.2.le
    rw [slope_def_field, intervalIntegral.integral_interval_sub_left (hi.mono_set hsub1)
      (hi.mono_set hsub2), div_le_iff₀ (sub_pos.2 hy.1)]
    exact h1
  have hle : (g r).toReal ≤ K := by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd |>.mono_left
      (nhdsWithin_mono r fun y hy ↦ ne_of_gt hy : 𝓝[>] r ≤ 𝓝[≠] r)) ?_
    filter_upwards [Ioo_mem_nhdsGT hmem.2] with y hy
    exact hslope y hy
  rw [← ENNReal.ofReal_toReal (hr' (Ioo_subset_Icc_self hmem)).ne]
  exact ENNReal.ofReal_le_ofReal hle

/-- `∫_{u = r} |∇u| dℋ ≤ c μ(r₀)` for almost every level `r > r₀`. -/
lemma ae_levelGrad_le_of_lt (hu : IsSuperlevelAdmissible I u U τ c)
    {r₀ : ℝ} (hr₀ : τ < r₀) :
    ∀ᵐ r : ℝ, r₀ < r → levelGrad I u U r ≤
      ENNReal.ofReal c * riemannianVolume I M {x ∈ U | r₀ ≤ u x} := by
  wlog hc : 0 ≤ c generalizing c
  · have h := this (c := max c 0) ⟨hu.isOpen, hu.contMDiffOn, hu.isCompact, fun x hx hτ ↦
      (neg_le_neg (le_max_left c 0)).trans (hu.le_laplacian x hx hτ)⟩ (le_max_right _ _)
    rwa [max_eq_right (not_le.1 hc).le, ENNReal.ofReal_zero,
      ← ENNReal.ofReal_of_nonpos (not_le.1 hc).le] at h
  set W := riemannianVolume I M {x ∈ U | r₀ ≤ u x}
  have hWt : W ≠ ⊤ := (hu.isCompact r₀ hr₀).measure_lt_top.ne
  have key : ∀ q : ℚ × ℚ, ∀ᵐ r : ℝ, r₀ < (q.1 : ℝ) → r ∈ Ioo (q.1 : ℝ) q.2 →
      levelGrad I u U r ≤ ENNReal.ofReal c * W := by
    intro q
    by_cases hq : r₀ < (q.1 : ℝ) ∧ (q.1 : ℝ) < q.2
    swap
    · exact Eventually.of_forall fun r h1 h2 ↦ (hq ⟨h1, h2.1.trans h2.2⟩).elim
    obtain ⟨hp, hpq⟩ := hq
    set a : ℝ := (q.1 : ℝ)
    set b : ℝ := (q.2 : ℝ)
    have hfin : ∫⁻ r in Icc a b, levelGrad I u U r ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt)
        (setLIntegral_levelGrad_le hu hc hr₀ hp hpq)
    have h := ae_le_of_setLIntegral_Icc_le (aemeasurable_levelGrad (I := I) hu.isOpen
      (hu.contMDiffOn.of_le one_le_two)) (mul_nonneg hc ENNReal.toReal_nonneg) hpq hfin
      (K := c * W.toReal) fun r y har hry _ ↦ by
        refine (setLIntegral_levelGrad_le hu hc hr₀ (hp.trans har) hry).trans_eq ?_
        change _ * W = _ -- the volume `W` of the superlevel set
        rw [mul_right_comm, ENNReal.ofReal_mul (mul_nonneg hc (sub_nonneg.2 hry.le)),
          ENNReal.ofReal_toReal hWt]
    filter_upwards [h] with r hr _ hmem
    rw [← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_mul hc]
    exact hr hmem
  filter_upwards [ae_all_iff.2 key] with r hr h
  obtain ⟨a, ha, har⟩ := exists_rat_btwn h
  obtain ⟨b, hrb⟩ := exists_rat_gt r
  exact hr (a, b) ha ⟨har, hrb⟩

end AnalysisToolkit.RiemannianManifold
