/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Morse
public import AnalysisToolkit.Manifold.Superlevel.SmallBalls
import AnalysisToolkit.Manifold.Superlevel.Approximation

/-!
# Comparison theorems for the distribution function

Let `u` be admissible above `τ` (`-c ≤ Δu`, compact superlevel sets), let the isoperimetric
inequality hold with the regular profile `h`, and let `μ(t) = |{u ≥ t}|`.

## Main results

* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.superlevelVolume_anti`,
  `.superlevelVolume_pos`, `.superlevelVolume_mem_massInterval`: `μ` does not increase, and its
  values above `τ` are in `(0, |M|)` where they are positive and not the total volume.
* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.sub_div_le_integral`:
  `(t - s) / c ≤ ∫_{μ t}^{μ s} y / h y dy`.
* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.exists_isProfileSolution`: the
  solution of `g' = -h(g) / (c g)` on `[t₁, t₂]` with `g t₂ = μ t₂` exists and `g ≤ μ`.
* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.isProfileSolution_le`: every
  solution below `μ` at `t₂` is below `μ` at `t₁`.
* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.ae_deriv_le`: `μ' ≤ -h(μ) / (c μ)`
  almost everywhere, for every `u` of class `C²`.

The integral inequality is first proved for smooth Morse functions, from the differential
inequality, and passes to `u` by approximation. The differential inequality for `u` then follows
since `μ` is monotone, hence differentiable almost everywhere; `u` need not be a Morse function
(absolute continuity of `μ` is proved for Morse functions only, in
`AnalysisToolkit.Manifold.Superlevel.Levels`). On a compact manifold the existence of the solution
asks for dimension at least `2`.

**Provenance.** MR4929479, `Monotonicity/Distribution.lean`; the approximation is now in
`AnalysisToolkit.Manifold.Superlevel.Approximation`, the regularity of `h` is a hypothesis of its
own, and long proofs are divided.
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

/-! ### The integral of `y / h(y)` -/

/-- On a compact manifold of dimension at least `2`, the integral of `y / h(y)` from a value `a`
of `(0, |M|)` takes arbitrarily large values. -/
private theorem exists_le_integral_div_h [CompactSpace M]
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hdim : 2 ≤ finrank ℝ E) (hV : riemannianVolume I M univ ≠ ⊤) {a : ℝ}
    (ha : a ∈ massInterval (riemannianVolume I M univ)) (K : ℝ) :
    ∃ b ∈ massInterval (riemannianVolume I M univ), a ≤ b ∧ K ≤ ∫ y in a..b, y / h y := by
  obtain ⟨C, -, δ, hδ, hH⟩ := hiso.exists_le_mul_sub hdim
  exact hreg.exists_le_integral_div (ENNReal.ofReal_toReal hV).symm ha hδ hH K

/-! ### The distribution function -/

omit [I.Boundaryless] [T3Space M] in
/-- The superlevel sets above `τ` have finite volume. -/
theorem IsSuperlevelAdmissible.riemannianVolume_superlevel_lt_top
    (hu : IsSuperlevelAdmissible I u U τ c) {t : ℝ} (ht : τ < t) :
    riemannianVolume I M {x ∈ U | t ≤ u x} < ⊤ :=
  (hu.isCompact t ht).measure_lt_top

omit [I.Boundaryless] [T3Space M] in
/-- The distribution function `μ(t) = |{u ≥ t}|` does not increase above `τ`. -/
theorem IsSuperlevelAdmissible.superlevelVolume_anti (hu : IsSuperlevelAdmissible I u U τ c)
    {s t : ℝ} (hs : τ < s) (hst : s ≤ t) :
    superlevelVolume (riemannianVolume I M) u U t ≤
      superlevelVolume (riemannianVolume I M) u U s :=
  ENNReal.toReal_mono (hu.riemannianVolume_superlevel_lt_top hs).ne
    (measure_mono fun _ hx ↦ ⟨hx.1, hst.trans hx.2⟩)

omit [I.Boundaryless] [T3Space M] in
/-- `μ(t) > 0` if `u` takes values larger than `t`. -/
theorem IsSuperlevelAdmissible.superlevelVolume_pos (hu : IsSuperlevelAdmissible I u U τ c) {t : ℝ}
    (ht : τ < t) (hne : ∃ x ∈ U, t < u x) : 0 < superlevelVolume (riemannianVolume I M) u U t := by
  refine ENNReal.toReal_pos (ne_of_gt ?_) (hu.riemannianVolume_superlevel_lt_top ht).ne
  have ho : IsOpen (U ∩ u ⁻¹' Ioi t) :=
    hu.contMDiffOn.continuousOn.isOpen_inter_preimage hu.isOpen isOpen_Ioi
  exact (ho.measure_pos _ hne).trans_le
    (measure_mono fun x hx ↦ ⟨hx.1, le_of_lt (show t < u x from hx.2)⟩)

omit [I.Boundaryless] [T3Space M] in
/-- `μ(t)` is in `(0, |M|)` if it is positive and `{u ≥ t}` does not have full volume. -/
theorem IsSuperlevelAdmissible.superlevelVolume_mem_massInterval
    (hu : IsSuperlevelAdmissible I u U τ c) {t : ℝ} (ht : τ < t)
    (hpos : 0 < superlevelVolume (riemannianVolume I M) u U t)
    (hlt : riemannianVolume I M {x ∈ U | t ≤ u x} < riemannianVolume I M univ) :
    superlevelVolume (riemannianVolume I M) u U t ∈ massInterval (riemannianVolume I M univ) :=
  ⟨hpos, by
    rwa [superlevelVolume, ENNReal.ofReal_toReal (hu.riemannianVolume_superlevel_lt_top ht).ne]⟩

omit [I.Boundaryless] [T3Space M] in
/-- The distribution function of a `δ`-approximation `w` of `u` lies between `μ(r + δ)` and
`μ(r - δ)`. -/
private lemma superlevelVolume_approx_bounds (hu : IsSuperlevelAdmissible I u U τ c) {a δ c' : ℝ}
    (ha : τ < a) (hδ : 0 < δ) {w : M → ℝ} {W : Set M} (hWU : W ⊆ U)
    (hKW : {x ∈ U | a ≤ u x} ⊆ W) (hwu : ∀ x ∈ W, |w x - u x| < δ)
    (hw : IsSuperlevelAdmissible I w W ((a + δ : ℝ) : EReal) c') {r : ℝ} (hr : a + δ < r) :
    superlevelVolume (riemannianVolume I M) u U (r + δ) ≤
        superlevelVolume (riemannianVolume I M) w W r ∧
      superlevelVolume (riemannianVolume I M) w W r ≤
        superlevelVolume (riemannianVolume I M) u U (r - δ) := by
  have haτ : τ < ((r - δ : ℝ) : EReal) :=
    ha.trans (EReal.coe_lt_coe_iff.2 (by linarith))
  constructor
  · refine ENNReal.toReal_mono
      (hw.riemannianVolume_superlevel_lt_top (EReal.coe_lt_coe_iff.2 hr)).ne (measure_mono ?_)
    intro x hx
    have hxW : x ∈ W := hKW ⟨hx.1, by linarith [hx.2]⟩
    have := abs_lt.1 (hwu x hxW)
    exact ⟨hxW, by linarith [hx.2]⟩
  · refine ENNReal.toReal_mono (hu.riemannianVolume_superlevel_lt_top haτ).ne (measure_mono ?_)
    intro x hx
    have := abs_lt.1 (hwu x hx.1)
    exact ⟨hWU hx.1, by linarith [hx.2]⟩

/-- On an interval of `(0, |M|)`, the primitive `x ↦ ∫_a^x y / h(y)` is differentiable and
Lipschitz. -/
private lemma hasDerivAt_and_lipschitzOnWith_integral_div {v : ℝ≥0∞}
    (hreg : IsRegularProfile v h) {a b : ℝ} (ha : a ∈ massInterval v) (hb : b ∈ massInterval v) :
    (∀ x ∈ Icc a b, HasDerivAt (fun x ↦ ∫ y in a..x, y / h y) (x / h x) x) ∧
      ∃ C : NNReal, LipschitzOnWith C (fun x ↦ ∫ y in a..x, y / h y) (Icc a b) := by
  have hIcc : Icc a b ⊆ massInterval v := (ordConnected_massInterval _).out ha hb
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun x ↦ ∫ y in a..x, y / h y) (x / h x) x := fun x hx ↦
    hasDerivAt_integral_id_div hreg.continuousOn hreg.pos ha (hIcc hx)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_id_div hreg.continuousOn hreg.pos).mono hIcc)
  refine ⟨hd, C.toNNReal, (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ (hd x hx).hasDerivWithinAt) fun x hx ↦ ?_⟩
  exact NNReal.coe_le_coe.1 (by simpa using (hC x hx).trans (le_max_left C 0))

/-- The differential inequality of a smooth Morse function `w`, composed with a primitive `Φ` of
`y / h(y)`: `(Φ ∘ ν)' ≤ -1 / c` for its distribution function `ν`. -/
private lemma ae_deriv_primitive_comp_le [Nontrivial E] {w : M → ℝ} {W : Set M} {τ' : EReal}
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h) (hc : 0 < c)
    (hw : IsSuperlevelAdmissible I w W τ' c) (hws : ContMDiffOn I 𝓘(ℝ) ∞ w W)
    (hwm : HasNondegenerateCriticalPointsOn I w W) {Φ : ℝ → ℝ} {J : Set ℝ} {p q : ℝ}
    (hJ : J ⊆ massInterval (riemannianVolume I M univ))
    (hΦ : ∀ x ∈ J, HasDerivAt Φ (x / h x) x)
    (hrange : MapsTo (superlevelVolume (riemannianVolume I M) w W) (Ioo p q) J)
    (hτ : ∀ r ∈ Ioo p q, τ' < (r : EReal)) (hne : ∀ r ∈ Ioo p q, ∃ x ∈ W, r < w x) :
    ∀ᵐ r : ℝ, r ∈ Ioo p q →
      deriv (Φ ∘ superlevelVolume (riemannianVolume I M) w W) r ≤ -(1 / c) := by
  filter_upwards [hw.ae_deriv_le_of_contMDiffOn hiso hreg hc hws hwm] with r hr hrI
  obtain ⟨d, hd, hdle⟩ := hr (hτ r hrI) (hne r hrI)
  have hν_mem := hrange hrI
  have hmass := hJ hν_mem
  rw [((hΦ _ hν_mem).comp r hd).deriv]
  refine (mul_le_mul_of_nonneg_left hdle
    (div_pos hmass.1 (hreg.pos _ hmass)).le).trans_eq ?_
  have h1 := (hreg.pos _ hmass).ne'
  have h2 := hmass.1.ne'
  field_simp

/-- For the primitive `Φ` of `y / h(y)` from `a`, `Φ x - Φ y ≤ Φ b` if `a ≤ y` and `x ≤ b`. -/
private lemma integral_div_sub_le {v : ℝ≥0∞} (hreg : IsRegularProfile v h) {a b x y : ℝ}
    (ha : a ∈ massInterval v) (hb : b ∈ massInterval v) (hx : x ∈ massInterval v)
    (hy : y ∈ massInterval v) (hay : a ≤ y) (hxb : x ≤ b) :
    (∫ z in a..x, z / h z) - (∫ z in a..y, z / h z) ≤ ∫ z in a..b, z / h z := by
  have hsub := intervalIntegral.integral_interval_sub_left
    (hreg.intervalIntegrable_div ha hb) (hreg.intervalIntegrable_div ha hx)
  have h3 := hreg.integral_div_nonneg hx hb hxb
  have h4 := hreg.integral_div_nonneg ha hy hay
  linarith

omit [I.Boundaryless] [T3Space M] in
/-- A function `ν` with `μ(r + δ) ≤ ν r ≤ μ(r - δ)` maps `[s + δ, t - δ]` into `[μ t, μ s]`. -/
private lemma mapsTo_superlevelVolume_approx (hu : IsSuperlevelAdmissible I u U τ c)
    {a s t δ : ℝ} (haτ : ∀ r, a < r → τ < (r : EReal)) (has : a < s) (hδ : 0 < δ)
    (h2 : s + δ < t - δ) {ν : ℝ → ℝ} (h1 : a + δ < s)
    (low : ∀ r, a + δ < r → superlevelVolume (riemannianVolume I M) u U (r + δ) ≤ ν r)
    (upp : ∀ r, a + δ < r → ν r ≤ superlevelVolume (riemannianVolume I M) u U (r - δ)) :
    MapsTo ν (uIcc (s + δ) (t - δ)) (Icc (superlevelVolume (riemannianVolume I M) u U t)
      (superlevelVolume (riemannianVolume I M) u U s)) := by
  intro r hr
  rw [uIcc_of_le h2.le] at hr
  have har : a + δ < r := by linarith [hr.1]
  constructor
  · refine le_trans ?_ (low r har)
    exact hu.superlevelVolume_anti (haτ _ (by linarith)) (by linarith [hr.2])
  · exact (upp r har).trans
      (hu.superlevelVolume_anti (haτ _ has) (by linarith [hr.1]))

/-- `sub_div_le_integral` up to an error `δ`, from the approximation of `u` by a smooth
Morse function. -/
private theorem IsSuperlevelAdmissible.sub_sub_div_add_le_integral [Nontrivial E]
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) {a s t δ : ℝ} (ha : τ < a) (has : a < s)
    (hs : τ < s) (hst : s < t)
    (ht : 0 < superlevelVolume (riemannianVolume I M) u U t)
    (hV : superlevelVolume (riemannianVolume I M) u U s ∈ massInterval (riemannianVolume I M univ))
    (hδ : 0 < δ) (h1 : a + δ < s) (h2 : s + δ < t - δ) :
    (t - s - 2 * δ) / (c + δ) ≤
      ∫ y in (superlevelVolume (riemannianVolume I M) u U t)..
        (superlevelVolume (riemannianVolume I M) u U s), y / h y := by
  set μ := superlevelVolume (riemannianVolume I M) u U
  have hts : μ t ≤ μ s := hu.superlevelVolume_anti hs hst.le
  have hμt : μ t ∈ massInterval (riemannianVolume I M univ) :=
    ⟨ht, (ENNReal.ofReal_le_ofReal hts).trans_lt hV.2⟩
  set Φ : ℝ → ℝ := fun x ↦ ∫ y in (μ t)..x, y / h y
  have hIcc : Icc (μ t) (μ s) ⊆ massInterval (riemannianVolume I M univ) :=
    (ordConnected_massInterval _).out hμt hV
  obtain ⟨hΦd, C, hΦL⟩ := hasDerivAt_and_lipschitzOnWith_integral_div hreg hμt hV
  obtain ⟨w, W, hWU, hKW, hws, hwm, hwu, hw⟩ :=
    hu.exists_hasNondegenerateCriticalPointsOn_near ha hδ
  set ν := superlevelVolume (riemannianVolume I M) w W
  have haτ : ∀ r, a < r → τ < (r : EReal) := fun r hr ↦ ha.trans (EReal.coe_lt_coe_iff.2 hr)
  have low : ∀ r, a + δ < r → μ (r + δ) ≤ ν r := fun r hr ↦
    (superlevelVolume_approx_bounds hu ha hδ hWU hKW hwu hw hr).1
  have upp : ∀ r, a + δ < r → ν r ≤ μ (r - δ) := fun r hr ↦
    (superlevelVolume_approx_bounds hu ha hδ hWU hKW hwu hw hr).2
  have hs' : ((a + δ : ℝ) : EReal) < (s + δ : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
  have ht' : ((a + δ : ℝ) : EReal) < (t - δ : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
  have hrange : MapsTo ν (uIcc (s + δ) (t - δ)) (Icc (μ t) (μ s)) :=
    mapsTo_superlevelVolume_approx hu haτ has hδ h2 h1 low upp
  have hac : AbsolutelyContinuousOnInterval (Φ ∘ ν) (s + δ) (t - δ) :=
    hΦL.comp_absolutelyContinuousOnInterval hrange
      (hw.absolutelyContinuousOnInterval hwm hs' ht')
  have hne : ∀ r ∈ Ioo (s + δ) (t - δ), ∃ x ∈ W, r < w x := fun r hr ↦ by
    obtain ⟨x, hxU, hx⟩ := nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.1 ht).1.ne'
    have hxW : x ∈ W := hKW ⟨hxU, by linarith⟩
    have := abs_lt.1 (hwu x hxW)
    exact ⟨x, hxW, by linarith [hr.2]⟩
  have hae : ∀ᵐ r : ℝ, r ∈ Ioo (s + δ) (t - δ) → deriv (Φ ∘ ν) r ≤ -(1 / (c + δ)) :=
    ae_deriv_primitive_comp_le hiso hreg (add_pos hc hδ) hw hws hwm hIcc hΦd
      (fun r hr ↦ hrange (Ioo_subset_Icc_self.trans Icc_subset_uIcc hr))
      (fun r hr ↦ EReal.coe_lt_coe_iff.2 (by linarith [hr.1])) hne
  have hint : ∫ r in (s + δ)..(t - δ), deriv (Φ ∘ ν) r ≤
      ∫ _ in (s + δ)..(t - δ), -(1 / (c + δ)) := by
    refine intervalIntegral.integral_mono_ae_restrict h2.le hac.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc,
      ae_restrict_iff' measurableSet_Ioo]
    exact hae
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hsI := hrange left_mem_uIcc
  have htI := hrange right_mem_uIcc
  have h34 : Φ (ν (s + δ)) - Φ (ν (t - δ)) ≤ Φ (μ s) :=
    integral_div_sub_le hreg hμt hV (hIcc hsI) (hIcc htI) htI.1 hsI.2
  have h5 : (t - s - 2 * δ) / (c + δ) = (t - δ - (s + δ)) * (1 / (c + δ)) := by ring
  simp only [Function.comp_apply] at hint
  linarith

omit [I.Boundaryless] in
/-- In dimension `0` a manifold with an isoperimetric inequality with a regular profile is a
point: the points have no boundary. -/
private theorem subsingleton_of_isoperimetricInequality [Subsingleton E]
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h) : Subsingleton M := by
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  refine ⟨fun x y ↦ by_contra fun hxy ↦ ?_⟩
  have hx0 : 0 < riemannianVolume I M {x} := (isOpen_discrete _).measure_pos _ ⟨x, rfl⟩
  have hy0 : 0 < riemannianVolume I M {y} := (isOpen_discrete _).measure_pos _ ⟨y, rfl⟩
  have hxt : riemannianVolume I M {x} ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
  have hlt : riemannianVolume I M {x} < riemannianVolume I M univ :=
    (ENNReal.lt_add_right hxt hy0.ne').trans_le <|
      (measure_union (disjoint_singleton.2 hxy) (measurableSet_singleton y)).symm.trans_le
        (measure_mono (subset_univ _))
  have hfr : frontier ({x} : Set M) = ∅ := (isClopen_discrete _).frontier_eq
  have h1 := hiso {x} (isOpen_discrete _) (by simp) (by simp [HasSmoothBoundary]) hx0 hlt
  rw [hfr, measure_empty, zero_pow two_ne_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  exact h1.not_gt (hreg.pos _
    ⟨ENNReal.toReal_pos hx0.ne' hxt, by rwa [ENNReal.ofReal_toReal hxt]⟩)

/-- **The integral form of the comparison**: `∫ y / h(y) dy` between `μ(t)` and `μ(s)` is at least
`(t - s) / c`. For `c = 0` this is `0`, by the convention `x / 0 = 0`. -/
theorem IsSuperlevelAdmissible.sub_div_le_integral
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hu : IsSuperlevelAdmissible I u U τ c) {s t : ℝ} (hs : τ < s) (hst : s ≤ t)
    (ht : 0 < superlevelVolume (riemannianVolume I M) u U t)
    (hV : superlevelVolume (riemannianVolume I M) u U s ∈
      massInterval (riemannianVolume I M univ)) :
    (t - s) / c ≤ ∫ y in (superlevelVolume (riemannianVolume I M) u U t)..
      (superlevelVolume (riemannianVolume I M) u U s), y / h y := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  rcases le_or_gt c 0 with hc | hc
  · have hts := hu.superlevelVolume_anti hs hst.le
    exact (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hst.le) hc).trans
      (hreg.integral_div_nonneg ⟨ht, (ENNReal.ofReal_le_ofReal hts).trans_lt hV.2⟩ hV hts)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` the superlevel set is the whole space
    have := subsingleton_of_isoperimetricInequality hiso hreg
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.1 ht).1.ne'
    have huniv : {x ∈ U | s ≤ u x} = univ :=
      Subsingleton.eq_univ_of_nonempty ⟨x, hx.1, hst.le.trans hx.2⟩
    have h1 := hV.2
    rw [superlevelVolume, ENNReal.ofReal_toReal (hu.riemannianVolume_superlevel_lt_top hs).ne,
      huniv] at h1
    exact h1.false.elim
  obtain ⟨a, ha, has⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  replace has : a < s := EReal.coe_lt_coe_iff.1 has
  have hlim : Tendsto (fun δ : ℝ ↦ (t - s - 2 * δ) / (c + δ)) (𝓝[>] 0) (𝓝 ((t - s) / c)) := by
    have : ContinuousAt (fun δ : ℝ ↦ (t - s - 2 * δ) / (c + δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hc.ne')
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  have hδ0 : 0 < min (s - a) ((t - s) / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hδ0] with δ hδ
  have h1 := hδ.2.trans_le (min_le_left _ _)
  have h2 := hδ.2.trans_le (min_le_right _ _)
  exact hu.sub_sub_div_add_le_integral hiso hreg hc ha has hs hst ht hV hδ.1
    (by linarith) (by linarith)

/-- A solution of the equation on `[t₁, t₂]` with `g t₂ = μ t₂` is below `μ` at the levels where
`μ < |M|`. -/
private theorem IsSuperlevelAdmissible.solution_le_superlevelVolume
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ ≤ t₂)
    (h2pos : 0 < superlevelVolume (riemannianVolume I M) u U t₂) (g : ℝ → ℝ)
    (hg2 : g t₂ = superlevelVolume (riemannianVolume I M) u U t₂)
    (hg : IsProfileSolution h c g (Icc t₁ t₂))
    (hgV : ∀ r ∈ Icc t₁ t₂, g r ∈ massInterval (riemannianVolume I M univ)) (r : ℝ)
    (hr : r ∈ Icc t₁ t₂)
    (hμr : superlevelVolume (riemannianVolume I M) u U r ∈
      massInterval (riemannianVolume I M univ)) :
    g r ≤ superlevelVolume (riemannianVolume I M) u U r := by
  have hh := hreg.continuousOn
  have ht2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12
  have h3 := hg.integral_eq hh hreg.pos ordConnected_Icc hgV hr ht2
  have h4 := hu.sub_div_le_integral hiso hreg (h1.trans_le (EReal.coe_le_coe_iff.2 hr.1))
    hr.2 h2pos hμr
  rw [← h3, hg2] at h4
  exact hreg.le_of_integral_div_le (hg2 ▸ hgV t₂ ht2) (hgV r hr) hμr h4

/-- `exists_isProfileSolution` when `{u ≥ t₁}` has full measure; then `M` is compact. -/
private theorem IsSuperlevelAdmissible.exists_isProfileSolution_of_full
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hc : 0 < c) (hdim : CompactSpace M → 2 ≤ finrank ℝ E)
    (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ ≤ t₂)
    (h2pos : 0 < superlevelVolume (riemannianVolume I M) u U t₂)
    (hlt : riemannianVolume I M univ ≤ riemannianVolume I M {x ∈ U | t₁ ≤ u x})
    (comp : ∀ g : ℝ → ℝ, g t₂ = superlevelVolume (riemannianVolume I M) u U t₂ →
      IsProfileSolution h c g (Icc t₁ t₂) →
      (∀ r ∈ Icc t₁ t₂, g r ∈ massInterval (riemannianVolume I M univ)) →
      ∀ r ∈ Icc t₁ t₂, superlevelVolume (riemannianVolume I M) u U r ∈
        massInterval (riemannianVolume I M univ) →
      g r ≤ superlevelVolume (riemannianVolume I M) u U r) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume (riemannianVolume I M) u U t₂ ∧
      IsProfileSolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume (riemannianVolume I M) u U t := by
  have hh := hreg.continuousOn
  set V := riemannianVolume I M univ with hVdef
  set μ := superlevelVolume (riemannianVolume I M) u U with hμ
  have hτ : ∀ r, t₁ ≤ r → τ < (r : EReal) := fun r hr ↦
    h1.trans_le (EReal.coe_le_coe_iff.2 hr)
  have hanti : ∀ r ∈ Icc t₁ t₂, μ t₂ ≤ μ r ∧ μ r ≤ μ t₁ := fun r hr ↦
    ⟨hu.superlevelVolume_anti (hτ _ hr.1) hr.2, hu.superlevelVolume_anti h1 hr.1⟩
  have hK := hu.isCompact t₁ h1
  have hfin := hu.riemannianVolume_superlevel_lt_top h1
  have hKV : riemannianVolume I M {x ∈ U | t₁ ≤ u x} = V :=
    le_antisymm (measure_mono (subset_univ _)) hlt
  have hVtop : V ≠ ⊤ := (hKV ▸ hfin).ne
  have hKuniv : {x ∈ U | t₁ ≤ u x} = univ := by
    have h0 : riemannianVolume I M {x ∈ U | t₁ ≤ u x}ᶜ = 0 := by
      rw [measure_compl hK.measurableSet hfin.ne, ← hVdef, hKV, tsub_self]
    exact compl_empty_iff.1 ((hK.isClosed.isOpen_compl.measure_eq_zero_iff _).1 h0)
  have hcpt : CompactSpace M := ⟨hKuniv ▸ hK⟩
  have hμ1 : μ t₁ = V.toReal := by rw [hμ, superlevelVolume, hKV]
  have h2le : μ t₂ ≤ V.toReal := hμ1 ▸ (hanti t₁ (left_mem_Icc.2 h12)).1
  rcases h2le.eq_or_lt with h2eq | h2lt
  · have h0 : h V.toReal = 0 := hreg.eq_zero hVtop
    refine ⟨fun _ ↦ V.toReal, h2eq.symm, fun r _ ↦ ?_,
      fun r hr ↦ ⟨h2eq ▸ h2pos, h2eq ▸ (hanti r hr).1⟩⟩
    simpa [h0] using hasDerivWithinAt_const r (Icc t₁ t₂) V.toReal
  have h2mass : μ t₂ ∈ massInterval V :=
    ⟨h2pos, (ENNReal.ofReal_lt_iff_lt_toReal h2pos.le hVtop).2 h2lt⟩
  obtain ⟨b, hb, -, htime⟩ := exists_le_integral_div_h hiso hreg (hdim hcpt) hVtop h2mass
    ((t₂ - t₁) / c)
  obtain ⟨g, hg2, hg, hgb⟩ := RiemannianManifold.exists_isProfileSolution hc hh
    hreg.pos h2mass hb htime
  have hgV : ∀ r ∈ Icc t₁ t₂, g r ∈ massInterval V := fun r hr ↦
    ⟨h2pos.trans_le (hgb r hr).1, (ENNReal.ofReal_le_ofReal (hgb r hr).2).trans_lt hb.2⟩
  refine ⟨g, hg2, hg, fun r hr ↦ ⟨(hgV r hr).1, ?_⟩⟩
  have hμle : μ r ≤ V.toReal := hμ1 ▸ (hanti r hr).2
  rcases hμle.eq_or_lt with heq | hlt'
  · have := (ENNReal.ofReal_lt_iff_lt_toReal (hgV r hr).1.le hVtop).1 (hgV r hr).2
    rw [heq]
    exact this.le
  · have hpos : 0 < μ r := h2pos.trans_le (hanti r hr).1
    exact comp g hg2 hg hgV r hr
      ⟨hpos, (ENNReal.ofReal_lt_iff_lt_toReal hpos.le hVtop).2 hlt'⟩

/-- **The comparison theorem**: the solution of `g' = -h(g) / (c g)` on `[t₁, t₂]` with
`g(t₂) = μ(t₂)` exists, and `0 < g ≤ μ`. If `M` is compact, its dimension is assumed to be at least
`2`, so that the solution does not reach the value `|M|`. If `μ(t₂) = |M|` the solution given is the
constant `|M|`. -/
theorem IsSuperlevelAdmissible.exists_isProfileSolution
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hc : 0 < c) (hdim : CompactSpace M → 2 ≤ finrank ℝ E)
    (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ ≤ t₂)
    (h2 : ∃ x ∈ U, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume (riemannianVolume I M) u U t₂ ∧
      IsProfileSolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume (riemannianVolume I M) u U t := by
  have hh := hreg.continuousOn
  set V := riemannianVolume I M univ
  set μ := superlevelVolume (riemannianVolume I M) u U
  have hτ : ∀ r, t₁ ≤ r → τ < (r : EReal) := fun r hr ↦
    h1.trans_le (EReal.coe_le_coe_iff.2 hr)
  have h2pos : 0 < μ t₂ := hu.superlevelVolume_pos (hτ _ h12) h2
  have hanti : ∀ r ∈ Icc t₁ t₂, μ t₂ ≤ μ r ∧ μ r ≤ μ t₁ := fun r hr ↦
    ⟨hu.superlevelVolume_anti (hτ _ hr.1) hr.2, hu.superlevelVolume_anti h1 hr.1⟩
  have comp := hu.solution_le_superlevelVolume hiso hreg h1 h12 h2pos
  by_cases hlt : riemannianVolume I M {x ∈ U | t₁ ≤ u x} < V
  · have h1mass : μ t₁ ∈ massInterval V := hu.superlevelVolume_mem_massInterval h1
      (h2pos.trans_le (hanti t₁ (left_mem_Icc.2 h12)).1) hlt
    have h12' := (hanti t₁ (left_mem_Icc.2 h12)).1
    have h2mass : μ t₂ ∈ massInterval V :=
      ⟨h2pos, (ENNReal.ofReal_le_ofReal h12').trans_lt h1mass.2⟩
    obtain ⟨g, hg2, hg, hgb⟩ := RiemannianManifold.exists_isProfileSolution hc hh
      hreg.pos h2mass h1mass (hu.sub_div_le_integral hiso hreg h1 h12 h2pos h1mass)
    have hgV : ∀ r ∈ Icc t₁ t₂, g r ∈ massInterval V := fun r hr ↦
      ⟨h2pos.trans_le (hgb r hr).1, (ENNReal.ofReal_le_ofReal (hgb r hr).2).trans_lt h1mass.2⟩
    refine ⟨g, hg2, hg, fun r hr ↦ ⟨(hgV r hr).1, comp g hg2 hg hgV r hr ?_⟩⟩
    exact ⟨h2pos.trans_le (hanti r hr).1,
      (ENNReal.ofReal_le_ofReal (hanti r hr).2).trans_lt h1mass.2⟩
  · push Not at hlt
    exact hu.exists_isProfileSolution_of_full hiso hreg hc hdim h1 h12 h2pos hlt comp

/-- **Comparison with a given solution**, in any dimension: if `g` solves `g' = -h(g) / (c g)` on
`[t₁, t₂]` with values in `(0, |M|)` and `g(t₂) ≤ μ(t₂)`, then `g(t₁) ≤ μ(t₁)`. -/
theorem IsSuperlevelAdmissible.isProfileSolution_le
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ ≤ t₂)
    {g : ℝ → ℝ} (hg : IsProfileSolution h c g (Icc t₁ t₂))
    (hgV : ∀ t ∈ Icc t₁ t₂, g t ∈ massInterval (riemannianVolume I M univ))
    (h2 : g t₂ ≤ superlevelVolume (riemannianVolume I M) u U t₂) :
    g t₁ ≤ superlevelVolume (riemannianVolume I M) u U t₁ := by
  have ht1 : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 h12
  have ht2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12
  have h2pos : 0 < superlevelVolume (riemannianVolume I M) u U t₂ := (hgV t₂ ht2).1.trans_le h2
  have h21 := hu.superlevelVolume_anti h1 h12
  have hfin := hu.riemannianVolume_superlevel_lt_top h1
  by_cases hlt : riemannianVolume I M {x ∈ U | t₁ ≤ u x} < riemannianVolume I M univ
  · have h1mass := hu.superlevelVolume_mem_massInterval h1 (h2pos.trans_le h21) hlt
    have h2mass : superlevelVolume (riemannianVolume I M) u U t₂ ∈ massInterval
      (riemannianVolume I M univ) :=
      ⟨h2pos, (ENNReal.ofReal_le_ofReal h21).trans_lt h1mass.2⟩
    have h3 := hg.integral_eq hreg.continuousOn hreg.pos ordConnected_Icc hgV
      ht1 ht2
    have h4 := hu.sub_div_le_integral hiso hreg h1 h12 h2pos h1mass
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hreg.intervalIntegrable_div (hgV t₂ ht2) h2mass)
      (hreg.intervalIntegrable_div h2mass h1mass)
    have h5 := hreg.integral_div_nonneg (hgV t₂ ht2) h2mass h2
    exact hreg.le_of_integral_div_le (hgV t₂ ht2) (hgV t₁ ht1) h1mass (by linarith)
  · push Not at hlt
    have := ENNReal.toReal_mono hfin.ne hlt
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (hgV t₁ ht1).1.le
      (ne_top_of_le_ne_top hfin.ne hlt)).1 (hgV t₁ ht1).2).le.trans this

omit [I.Boundaryless] [T3Space M] in
/-- The integral inequality `(t - s) / c ≤ ∫_{μ(t)}^{μ(s)} y / h(y)`, differentiated at a level
`t` where `μ` is differentiable. -/
private theorem mul_deriv_superlevelVolume_le
    (hreg : IsRegularProfile (riemannianVolume I M univ) h) {μ : ℝ → ℝ} {t d c : ℝ}
    (htmass : μ t ∈ massInterval (riemannianVolume I M univ)) (hd : HasDerivAt μ d t)
    (hsub : ∀ᶠ s in 𝓝[<] t, μ s ∈ massInterval (riemannianVolume I M univ) →
      (t - s) / c ≤ ∫ y in (μ t)..(μ s), y / h y) :
    μ t / h (μ t) * d ≤ -(1 / c) := by
  set F : ℝ → ℝ := fun x ↦ ∫ y in (μ t)..x, y / h y with hF
  have hΦd : HasDerivAt (F ∘ μ) (μ t / h (μ t) * d) t :=
    (hasDerivAt_integral_id_div hreg.continuousOn hreg.pos htmass htmass).comp t hd
  refine le_of_tendsto (hΦd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)) ?_
  have hm : ∀ᶠ s in 𝓝[<] t, μ s ∈ massInterval (riemannianVolume I M univ) :=
    (hd.continuousAt.eventually_mem
      ((isOpen_massInterval _).mem_nhds htmass)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hm, hsub, self_mem_nhdsWithin] with s hsm hs hst
  have hst' : s < t := hst
  have h4 := hs hsm
  have h0 : (F ∘ μ) t = 0 := by simp [hF]
  have h5 : (t - s) / c ≤ (F ∘ μ) s := h4
  have h6 : (t - s) / c = -(1 / c) * (s - t) := by ring
  rw [slope_def_field, h0, sub_zero, div_le_iff_of_neg (sub_neg.2 hst')]
  linarith

/-- **The differential inequality**: `μ' ≤ -h(μ) / (c μ)` at almost every level `t > τ`, for every
admissible function, of class `C²`. At the levels above the supremum of `u` both sides are `0`, by
the convention `x / 0 = 0`; for `c = 0` the right side is `0` at every level. -/
theorem IsSuperlevelAdmissible.ae_deriv_le
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h)
    (hu : IsSuperlevelAdmissible I u U τ c) :
    ∀ᵐ t : ℝ, τ < t → ∃ d, HasDerivAt (superlevelVolume (riemannianVolume I M) u U) d t ∧
      d ≤ -(h (superlevelVolume (riemannianVolume I M) u U t) /
        (c * superlevelVolume (riemannianVolume I M) u U t)) := by
  set μ := superlevelVolume (riemannianVolume I M) u U with hμ
  set S : Set ℝ := {t | τ < (t : EReal)}
  have hS : IsOpen S := isOpen_Ioi.preimage continuous_coe_real_ereal
  have hanti : AntitoneOn μ S := fun a ha b _ hab ↦ hu.superlevelVolume_anti ha hab
  have hmono : MonotoneOn (-μ) S := fun a ha b hb hab ↦ neg_le_neg (hanti ha hb hab)
  filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with t hdiff ht
  have hd : DifferentiableAt ℝ μ t := by
    have := ((hdiff ht).differentiableAt (hS.mem_nhds ht)).neg
    rwa [neg_neg] at this
  refine ⟨deriv μ t, hd.hasDerivAt, ?_⟩
  have hd0 : deriv μ t ≤ 0 := by
    have h1 := hmono.derivWithin_nonneg (x := t)
    rw [derivWithin_of_isOpen hS ht, show deriv (-μ) t = -deriv μ t from deriv.neg] at h1
    linarith
  have hμnn : 0 ≤ μ t := ENNReal.toReal_nonneg
  rcases hμnn.eq_or_lt with hμ0 | hpos
  · rwa [← hμ0, mul_zero, div_zero, neg_zero]
  have hfin := hu.riemannianVolume_superlevel_lt_top ht
  by_cases hlt : riemannianVolume I M {x ∈ U | t ≤ u x} < riemannianVolume I M univ
  swap
  · push Not at hlt
    have hV : riemannianVolume I M {x ∈ U | t ≤ u x} = riemannianVolume I M univ :=
      le_antisymm (measure_mono (subset_univ _)) hlt
    have h0 : h (μ t) = 0 := by
      rw [hμ, superlevelVolume, hV]
      exact hreg.eq_zero (hV ▸ hfin).ne
    simpa [h0] using hd0
  have htmass := hu.superlevelVolume_mem_massInterval ht hpos hlt
  rcases le_or_gt c 0 with hc | hc
  · exact hd0.trans (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (hreg.pos _ htmass).le
      (mul_nonpos_of_nonpos_of_nonneg hc hpos.le)))
  have hslope : μ t / h (μ t) * deriv μ t ≤ -(1 / c) := by
    refine mul_deriv_superlevelVolume_le hreg htmass hd.hasDerivAt ?_
    have hsS : ∀ᶠ s in 𝓝[<] t, s ∈ S := mem_nhdsWithin_of_mem_nhds (hS.mem_nhds ht)
    filter_upwards [hsS, self_mem_nhdsWithin] with s hs hst hsm
    exact hu.sub_div_le_integral hiso hreg hs (le_of_lt hst) hpos hsm
  have hH := hreg.pos _ htmass
  have e : -(h (μ t) / (c * μ t)) = -(1 / c) / (μ t / h (μ t)) := by
    have := hH.ne'
    have := hpos.ne'
    have := hc.ne'
    field_simp
  rw [e, le_div_iff₀ (div_pos hpos hH), mul_comm]
  exact hslope

end AnalysisToolkit.RiemannianManifold
