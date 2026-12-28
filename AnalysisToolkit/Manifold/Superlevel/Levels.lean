/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Defs
public import AnalysisToolkit.Manifold.Coarea
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Level sets and the distribution function of a Morse function

## Main definitions

* `AnalysisToolkit.RiemannianManifold.regularSet I u U`: the points of `U` where `∇u ≠ 0`.
* `AnalysisToolkit.RiemannianManifold.levelInvGrad I u U r`: `∫ |∇u|⁻¹ dℋⁿ⁻¹` on the regular part
  of the level set `{u = r}`.

## Main results

* `AnalysisToolkit.RiemannianManifold.hasSmoothBoundary_superlevel`: superlevel sets at levels
  without critical points have smooth boundary.
* `AnalysisToolkit.RiemannianManifold.riemannianVolume_inter_preimage_Ico`: the volume of a slice
  `{s ≤ u < t}` of a Morse function is `∫_s^t levelInvGrad`.
* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.absolutelyContinuousOnInterval`: the
  distribution function `μ` of a Morse function is locally absolutely continuous above `τ`.
* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.ae_hasDerivAt_superlevelVolume`:
  `μ' = -levelInvGrad` almost everywhere above `τ`.

The critical points of a Morse function are isolated, so Sard's theorem is not used.

**Provenance.** MR4895872, `Geometry/Morse.lean` (the copy of MR4929479 with nine of these lemmas
public); divided into `Levels`, `Green` and `Morse`. Here `levelInvGrad` (`levelInv` in the source)
and the lemmas on the volume of slices and the derivative of `μ` are public.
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T3Space M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] [MeasurableSpace M]
  [BorelSpace M] in
/-- A Morse function has countably many critical points in `U`. -/
theorem HasNondegenerateCriticalPointsOn.countable_setOf_mfderiv_eq_zero
    (hu : HasNondegenerateCriticalPointsOn I u U) :
    {x ∈ U | mfderiv I 𝓘(ℝ) u x = 0}.Countable := by
  set S := {x ∈ U | mfderiv I 𝓘(ℝ) u x = 0}
  have hd : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    rw [inf_principal_eq_bot]
    filter_upwards [(hu x hx.1 hx.2).eventually_notMem_criticalPoints] with y hy hyS
    exact hy (mem_criticalPoints_iff_mfderiv_eq_zero.2 hyS.2)
  have := hd.to_subtype
  exact countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := S))

variable (I) in
/-- The points of `U` where the gradient of `u` does not vanish. -/
def regularSet (u : M → ℝ) (U : Set M) : Set M :=
  {x ∈ U | mgradient I u x ≠ 0}

variable (I) in
/-- `∫ |∇u|⁻¹ dℋⁿ⁻¹` on the set of regular points of `u` in `U` with `u = r`. -/
noncomputable def levelInvGrad (u : M → ℝ) (U : Set M) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in regularSet I u U ∩ u ⁻¹' {r}, (‖mgradient I u x‖ₑ)⁻¹ ∂hypersurfaceMeasure I M

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- The regular points of `u` in `U` are points of `U`. -/
lemma regularSet_subset : regularSet I u U ⊆ U := fun _ hx ↦ hx.1

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The length `|∇u|` of the gradient of a `C²` function is continuous on `U`. -/
lemma continuousOn_norm_mgradient (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    ContinuousOn (fun x ↦ ‖mgradient I u x‖) U := by
  intro x hx
  have h2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) u x := by
    rw [one_add_one_eq_two]; exact hu.contMDiffAt (hUo.mem_nhds hx)
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have h := (contMDiffAt_mgradient (n := 1) h2).continuousAt
  have h' := (h.inner_bundle (F := E) h).sqrt
  refine (h'.congr (Eventually.of_forall fun y ↦ ?_)).continuousWithinAt
  change Real.sqrt (inner ℝ (mgradient I u y) (mgradient I u y)) = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The set of points of `U` with `∇u ≠ 0` is open. -/
lemma isOpen_regularSet (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    IsOpen (regularSet I u U) := by
  have h : regularSet I u U = U ∩ (fun x ↦ ‖mgradient I u x‖) ⁻¹' Ioi 0 := by
    ext x; simp [regularSet]
  rw [h]
  exact (continuousOn_norm_mgradient hUo hu).isOpen_inter_preimage hUo isOpen_Ioi

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] in
/-- `|∇u|`, extended by `0` outside the regular set, is measurable. -/
lemma measurable_indicator_enorm_mgradient (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    Measurable ((regularSet I u U).indicator fun x ↦ ‖mgradient I u x‖ₑ) := by
  classical
  have hV := isOpen_regularSet hUo hu
  have h : ContinuousOn (fun x ↦ ‖mgradient I u x‖ₑ) (regularSet I u U) := by
    simp_rw [← ofReal_norm]
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_norm_mgradient hUo hu).mono regularSet_subset)
  exact h.measurable_piecewise continuousOn_const hV.measurableSet

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] in
/-- `u`, extended by `0` outside the regular set, is measurable. -/
lemma measurable_indicator_self (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    Measurable ((regularSet I u U).indicator u) := by
  classical
  exact (hu.continuousOn.mono regularSet_subset).measurable_piecewise continuousOn_const
    (isOpen_regularSet hUo hu).measurableSet

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] in
/-- The regular points where `u` takes values in a measurable set form a measurable set. -/
lemma measurableSet_regularSet_inter_preimage (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (regularSet I u U ∩ u ⁻¹' s) := by
  have : regularSet I u U ∩ u ⁻¹' s =
      regularSet I u U ∩ (regularSet I u U).indicator u ⁻¹' s := by
    ext x
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by simpa [indicator_of_mem hx] using h⟩
  rw [this]
  exact (isOpen_regularSet hUo hu).measurableSet.inter (measurable_indicator_self hUo hu hs)

omit [I.Boundaryless] [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] [MeasurableSpace M]
  [BorelSpace M] [T3Space M] in
/-- A superlevel set `{x ∈ U | r < u x}` of a smooth function, at a level `r` without critical
points and with `{x ∈ U | r ≤ u x}` compact, is open and relatively compact, has smooth boundary,
and its frontier lies on the level `r`. -/
lemma hasSmoothBoundary_superlevel [T2Space M] (hUo : IsOpen U)
    (hs : ContMDiffOn I 𝓘(ℝ) ∞ u U) {r : ℝ} (hcpt : IsCompact {x ∈ U | r ≤ u x})
    (hr : ∀ x ∈ U, u x = r → mfderiv I 𝓘(ℝ) u x ≠ 0) :
    IsOpen {x ∈ U | r < u x} ∧ IsCompact (closure {x ∈ U | r < u x}) ∧
      HasSmoothBoundary I {x ∈ U | r < u x} ∧
      frontier {x ∈ U | r < u x} ⊆ {x ∈ U | u x = r} := by
  have hA : IsOpen {x ∈ U | r < u x} := hs.continuousOn.isOpen_inter_preimage hUo isOpen_Ioi
  have hcl : closure {x ∈ U | r < u x} ⊆ {x ∈ U | r ≤ u x} :=
    closure_minimal (fun x hx ↦ ⟨hx.1, hx.2.le⟩) hcpt.isClosed
  have hfr : frontier {x ∈ U | r < u x} ⊆ {x ∈ U | u x = r} := by
    intro p hp
    rw [hA.frontier_eq] at hp
    have h := hcl hp.1
    exact ⟨h.1, le_antisymm (not_lt.1 fun h' ↦ hp.2 ⟨h.1, h'⟩) h.2⟩
  refine ⟨hA, hcpt.of_isClosed_subset isClosed_closure hcl, fun p hp ↦ ?_, hfr⟩
  obtain ⟨hpU, hpr⟩ := hfr hp
  refine ⟨U, hUo, hpU, fun x ↦ r - u x, contMDiffOn_const.sub hs, by simp [hpr], ?_, ?_⟩
  · intro h
    apply hr p hpU hpr
    have h1 : mgradient I (fun x ↦ r - u x) p = 0 := mgradient_eq_zero_iff.2 h
    rw [mgradient_const_sub, neg_eq_zero] at h1
    exact mgradient_eq_zero_iff.1 h1
  · ext x
    exact ⟨fun h ↦ ⟨h.2, sub_neg.2 h.1.2⟩, fun h ↦ ⟨⟨h.1, sub_neg.1 h.2⟩, h.1⟩⟩

/-- `r ↦ ∫_{u = r} |∇u|⁻¹ dℋ` is a.e.-measurable. -/
private lemma aemeasurable_levelInvGrad (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    AEMeasurable (levelInvGrad I u U) volume := by
  have hV := isOpen_regularSet hUo hu
  have h := aemeasurable_lintegral_level (I := I) (u := u) hV
    ((hu.mono regularSet_subset).of_le one_le_two) (fun x hx ↦ hx.2)
    (measurable_indicator_enorm_mgradient hUo hu).inv
  refine h.congr (Eventually.of_forall fun r ↦ setLIntegral_congr_fun ?_ fun x hx ↦ ?_)
  · exact measurableSet_regularSet_inter_preimage hUo hu (measurableSet_singleton r)
  · simp [indicator_of_mem hx.1]

omit [I.Boundaryless] [T3Space M] in
/-- The critical points of a Morse function have volume `0`. -/
private lemma volume_diff_regularSet [Nontrivial E] (hm : HasNondegenerateCriticalPointsOn I u U) :
    riemannianVolume I M (U \ regularSet I u U) = 0 := by
  have hc : (U \ regularSet I u U).Countable := by
    refine Set.Countable.mono (fun x hx ↦ ?_) hm.countable_setOf_mfderiv_eq_zero
    refine ⟨hx.1, ?_⟩
    have h : mgradient I u x = 0 := not_not.1 fun h ↦ hx.2 ⟨hx.1, h⟩
    exact mgradient_eq_zero_iff.1 h
  exact hc.measure_zero _

/-- **Volume of a slice.** For a Morse function, the volume of `{x ∈ U | s ≤ u x < t}` is the
integral over `[s, t)` of `∫_{u = r} |∇u|⁻¹ dℋⁿ⁻¹`. -/
theorem riemannianVolume_inter_preimage_Ico [Nontrivial E] (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    (hm : HasNondegenerateCriticalPointsOn I u U) (s t : ℝ) :
    riemannianVolume I M (U ∩ u ⁻¹' Ico s t) = ∫⁻ r in Ico s t, levelInvGrad I u U r := by
  have hV := isOpen_regularSet hUo hu
  set V := regularSet I u U
  set N := V.indicator fun x ↦ ‖mgradient I u x‖ₑ with hN
  set f := (V ∩ u ⁻¹' Ico s t).indicator fun x ↦ (N x)⁻¹ with hf
  have hfm : Measurable f := (measurable_indicator_enorm_mgradient hUo hu).inv.indicator
    (measurableSet_regularSet_inter_preimage hUo hu measurableSet_Ico)
  have hco := lintegral_mul_enorm_mgradient_eq (I := I) (u := u) hV
    ((hu.mono regularSet_subset).of_le one_le_two) (fun x hx ↦ hx.2) hfm
  have hl : ∫⁻ x in V, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      riemannianVolume I M (V ∩ u ⁻¹' Ico s t) := by
    have h1 : ∀ x ∈ V, f x * ‖mgradient I u x‖ₑ = (V ∩ u ⁻¹' Ico s t).indicator 1 x := by
      intro x hx
      by_cases h : x ∈ V ∩ u ⁻¹' Ico s t
      · rw [hf, indicator_of_mem h, indicator_of_mem h, hN, indicator_of_mem hx, Pi.one_apply,
          ENNReal.inv_mul_cancel (by simpa using hx.2) (by simp)]
      · rw [hf, indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [setLIntegral_congr_fun hV.measurableSet h1,
      lintegral_indicator_one (measurableSet_regularSet_inter_preimage hUo hu measurableSet_Ico),
      Measure.restrict_apply (measurableSet_regularSet_inter_preimage hUo hu measurableSet_Ico),
      inter_eq_left.2 inter_subset_left]
  have hr : ∀ r, ∫⁻ x in V ∩ u ⁻¹' {r}, f x ∂hypersurfaceMeasure I M =
      (Ico s t).indicator (levelInvGrad I u U) r := by
    intro r
    have hmeas := measurableSet_regularSet_inter_preimage (I := I) hUo hu
      (measurableSet_singleton r)
    by_cases h : r ∈ Ico s t
    · rw [indicator_of_mem h]
      refine setLIntegral_congr_fun hmeas fun x hx ↦ ?_
      have hx' : x ∈ V ∩ u ⁻¹' Ico s t := ⟨hx.1, by rw [mem_preimage, hx.2]; exact h⟩
      simp only [hf, indicator_of_mem hx', hN, indicator_of_mem hx.1]
    · rw [indicator_of_notMem h]
      refine setLIntegral_eq_zero hmeas fun x hx ↦ indicator_of_notMem (fun h' ↦ h ?_) _
      have := h'.2
      rwa [mem_preimage, hx.2] at this
  rw [hl] at hco
  simp_rw [hr] at hco
  rw [lintegral_indicator measurableSet_Ico] at hco
  rw [← hco]
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ fun x hx ↦ hx.1))
  calc riemannianVolume I M (U ∩ u ⁻¹' Ico s t)
      ≤ riemannianVolume I M (V ∩ u ⁻¹' Ico s t ∪ U \ V) := by
        refine measure_mono fun x hx ↦ ?_
        by_cases h : x ∈ V
        exacts [Or.inl ⟨h, hx.2⟩, Or.inr ⟨hx.1, h⟩]
    _ ≤ riemannianVolume I M (V ∩ u ⁻¹' Ico s t) + riemannianVolume I M (U \ V) :=
        measure_union_le _ _
    _ = _ := by rw [volume_diff_regularSet hm, add_zero]

/-- The distribution function as an integral: `μ(s) - μ(t) = ∫_s^t ∫ |∇u|⁻¹ dℋ`, and the
integrand is integrable. -/
private lemma superlevelVolume_eq_sub_integral [Nontrivial E]
    (hu : IsSuperlevelAdmissible I u U τ c)
    (hm : HasNondegenerateCriticalPointsOn I u U) {a b s : ℝ} (ha : τ < a) (hs : s ∈ Icc a b) :
    IntervalIntegrable (fun r ↦ (levelInvGrad I u U r).toReal) volume a b ∧
      superlevelVolume (riemannianVolume I M) u U s =
        superlevelVolume (riemannianVolume I M) u U a -
          ∫ r in a..s, (levelInvGrad I u U r).toReal := by
  have hcpt := hu.isCompact a ha
  have hfin : riemannianVolume I M {x ∈ U | a ≤ u x} ≠ ⊤ := hcpt.measure_lt_top.ne
  have hslice := riemannianVolume_inter_preimage_Ico hu.isOpen hu.contMDiffOn hm
  have hab : a ≤ b := hs.1.trans hs.2
  have hJ : AEMeasurable (levelInvGrad I u U) volume :=
    aemeasurable_levelInvGrad hu.isOpen hu.contMDiffOn
  have hfin' : ∀ t, ∫⁻ r in Ico a t, levelInvGrad I u U r ≠ ⊤ := fun t ↦ by
    rw [← hslice]
    exact ne_top_of_le_ne_top hfin (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1⟩)
  have hint : ∀ t, IntegrableOn (fun r ↦ (levelInvGrad I u U r).toReal) (Ico a t) volume :=
    fun t ↦ integrable_toReal_of_lintegral_ne_top hJ.restrict (hfin' t)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ico_of_le hab).2 (hint b), ?_⟩
  have hsplit : {x ∈ U | a ≤ u x} = U ∩ u ⁻¹' Ico a s ∪ {x ∈ U | s ≤ u x} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      rcases lt_or_ge (u x) s with h' | h'
      exacts [Or.inl ⟨hx, h, h'⟩, Or.inr ⟨hx, h'⟩]
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      exacts [⟨hx, h.1⟩, ⟨hx, hs.1.trans h⟩]
  have hmeas : MeasurableSet {x ∈ U | s ≤ u x} :=
    (hu.isCompact s (ha.trans_le (EReal.coe_le_coe_iff.2 hs.1))).measurableSet
  have hadd : riemannianVolume I M {x ∈ U | a ≤ u x} =
      riemannianVolume I M (U ∩ u ⁻¹' Ico a s) + riemannianVolume I M {x ∈ U | s ≤ u x} := by
    rw [hsplit, measure_union _ hmeas]
    exact disjoint_left.2 fun x hx hx' ↦ (not_le.2 hx.2.2) hx'.2
  have h1 : riemannianVolume I M (U ∩ u ⁻¹' Ico a s) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hadd ▸ le_self_add)
  have h2 : riemannianVolume I M {x ∈ U | s ≤ u x} ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hadd ▸ le_add_self)
  have h3 : ∫ r in a..s, (levelInvGrad I u U r).toReal =
      (riemannianVolume I M (U ∩ u ⁻¹' Ico a s)).toReal := by
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Ico_eq_integral_Ioc, hslice,
      integral_toReal hJ.restrict (ae_lt_top' hJ.restrict (hfin' s))]
  rw [superlevelVolume, superlevelVolume, h3, hadd, ENNReal.toReal_add h1 h2]
  ring

/-- The distribution function of a Morse function is locally absolutely continuous. -/
theorem IsSuperlevelAdmissible.absolutelyContinuousOnInterval [Nontrivial E]
    (hu : IsSuperlevelAdmissible I u U τ c) (hm : HasNondegenerateCriticalPointsOn I u U)
    {a b : ℝ} (ha : τ < a) (hb : τ < b) :
    AbsolutelyContinuousOnInterval (superlevelVolume (riemannianVolume I M) u U) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have h := fun s (hs : s ∈ Icc a b) ↦ superlevelVolume_eq_sub_integral hu hm ha hs
  have hi := (h a (left_mem_Icc.2 hab)).1
  have hF := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval
    (fun _ : ℝ ↦ superlevelVolume (riemannianVolume I M) u U a) a b :=
    (LipschitzWith.const (superlevelVolume (riemannianVolume I M) u U a)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  refine (hconst.sub hF).congr fun s hs ↦ ?_
  rw [uIcc_of_le hab] at hs
  exact (h s hs).2.symm

/-- **The derivative of the distribution function** of a Morse function:
`μ'(t) = -∫_{u = t} |∇u|⁻¹ dℋⁿ⁻¹`, finite, for almost every `t > τ`. -/
theorem IsSuperlevelAdmissible.ae_hasDerivAt_superlevelVolume [Nontrivial E]
    (hu : IsSuperlevelAdmissible I u U τ c) (hm : HasNondegenerateCriticalPointsOn I u U) :
    ∀ᵐ t : ℝ, τ < t → levelInvGrad I u U t ≠ ⊤ ∧
      HasDerivAt (superlevelVolume (riemannianVolume I M) u U) (-(levelInvGrad I u U t).toReal)
        t := by
  have key : ∀ q : ℚ × ℚ, ∀ᵐ t : ℝ, τ < (q.1 : ℝ) → t ∈ Ioo (q.1 : ℝ) q.2 →
      levelInvGrad I u U t ≠ ⊤ ∧
        HasDerivAt (superlevelVolume (riemannianVolume I M) u U) (-(levelInvGrad I u U t).toReal)
          t := by
    intro q
    by_cases hq : τ < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2
    swap
    · exact Eventually.of_forall fun t h1 h2 ↦ (hq ⟨h1, (h2.1.trans h2.2).le⟩).elim
    obtain ⟨hτ, hab⟩ := hq
    have h := fun s (hs : s ∈ Icc (q.1 : ℝ) q.2) ↦ superlevelVolume_eq_sub_integral hu hm hτ hs
    have hi := (h _ (left_mem_Icc.2 hab)).1
    have hfin : ∫⁻ r in Ico (q.1 : ℝ) q.2, levelInvGrad I u U r ≠ ⊤ := by
      rw [← riemannianVolume_inter_preimage_Ico hu.isOpen hu.contMDiffOn hm]
      exact ne_top_of_le_ne_top (hu.isCompact _ hτ).measure_lt_top.ne
        (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    have htop := (ae_restrict_iff' measurableSet_Ico).1
      (ae_lt_top' (aemeasurable_levelInvGrad hu.isOpen hu.contMDiffOn).restrict hfin)
    filter_upwards [hi.ae_hasDerivAt_integral, htop] with t ht ht' _ hmem
    have hmem' : t ∈ uIcc (q.1 : ℝ) q.2 := by
      rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hmem
    refine ⟨(ht' (Ioo_subset_Ico_self hmem)).ne, ?_⟩
    have hd := (ht hmem' _ left_mem_uIcc).const_sub
      (superlevelVolume (riemannianVolume I M) u U q.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with s hs
    exact (h s hs).2
  filter_upwards [ae_all_iff.2 key] with t ht hτ
  obtain ⟨a, haτ, hat⟩ := EReal.lt_iff_exists_rat_btwn.1 hτ
  obtain ⟨b, htb⟩ := exists_rat_gt t
  have hat' : (a : ℝ) < t := by exact_mod_cast hat
  exact ht (a, b) (by exact_mod_cast haτ) ⟨hat', htb⟩

end AnalysisToolkit.RiemannianManifold
