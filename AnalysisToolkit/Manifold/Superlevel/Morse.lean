/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.SmallBalls
public import AnalysisToolkit.Manifold.Coarea
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Theorem 1.1 for smooth Morse functions

The proof of Section 2 of the paper for smooth Morse functions: the coarea formula, the
Cauchy-Schwarz inequality on the level sets, Green's identity and the isoperimetric inequality.
The absolute continuity of the distribution function is proved for Morse functions of class `C²`.

Deviations from the paper. The critical points of a Morse function are isolated, so Sard's theorem
is not needed. The inequality `∫_{u = t} |∇u| dℋ ≤ c μ(t)` is not obtained from the Gauss-Green
theorem on the superlevel sets: Green's identity is tested with functions `φ(u)`.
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

variable [Nontrivial E] {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ} {h : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T3Space M] [RiemannianBundle
  fun x : M ↦ TangentSpace I x] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [MeasurableSpace M] [BorelSpace M] [Nontrivial E] in
/-- The critical points of a Morse function are a countable set. -/
theorem IsMorseC2On.countable_setOf_mfderiv_eq_zero (hu : IsMorseC2On I u U) :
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
/-- The integral of `|∇u|⁻¹` on a regular level set. -/
private noncomputable def levelInv (u : M → ℝ) (U : Set M) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in regularSet I u U ∩ u ⁻¹' {r}, (‖mgradient I u x‖ₑ)⁻¹ ∂hypersurfaceMeasure I M

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] [Nontrivial E]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- The regular points of `u` in `U` are points of `U`. -/
lemma regularSet_subset : regularSet I u U ⊆ U := fun _ hx ↦ hx.1

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] [Nontrivial E] in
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

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] [Nontrivial E] in
/-- The set of points of `U` with `∇u ≠ 0` is open. -/
lemma isOpen_regularSet (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    IsOpen (regularSet I u U) := by
  have h : regularSet I u U = U ∩ (fun x ↦ ‖mgradient I u x‖) ⁻¹' Ioi 0 := by
    ext x; simp [regularSet]
  rw [h]
  exact (continuousOn_norm_mgradient hUo hu).isOpen_inter_preimage hUo isOpen_Ioi

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [Nontrivial E] in
/-- `|∇u|`, extended by `0` outside the regular set, is measurable. -/
private lemma measurable_indicator_enorm_mgradient (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    Measurable ((regularSet I u U).indicator fun x ↦ ‖mgradient I u x‖ₑ) := by
  classical
  have hV := isOpen_regularSet hUo hu
  have h : ContinuousOn (fun x ↦ ‖mgradient I u x‖ₑ) (regularSet I u U) := by
    simp_rw [← ofReal_norm]
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_norm_mgradient hUo hu).mono regularSet_subset)
  exact h.measurable_piecewise continuousOn_const hV.measurableSet

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [Nontrivial E] in
/-- `u`, extended by `0` outside the regular set, is measurable. -/
private lemma measurable_indicator_self (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    Measurable ((regularSet I u U).indicator u) := by
  classical
  exact (hu.continuousOn.mono regularSet_subset).measurable_piecewise continuousOn_const
    (isOpen_regularSet hUo hu).measurableSet

omit [I.Boundaryless] [T3Space M] [SecondCountableTopology M] [Nontrivial E] in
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

omit [Nontrivial E] in
/-- `r ↦ ∫_{u = r} |∇u|⁻¹ dℋ` is a.e.-measurable. -/
private lemma aemeasurable_levelInv (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    AEMeasurable (levelInv I u U) volume := by
  have hV := isOpen_regularSet hUo hu
  have h := aemeasurable_lintegral_level (I := I) (u := u) hV
    ((hu.mono regularSet_subset).of_le one_le_two) (fun x hx ↦ hx.2)
    (measurable_indicator_enorm_mgradient hUo hu).inv
  refine h.congr (Eventually.of_forall fun r ↦ setLIntegral_congr_fun ?_ fun x hx ↦ ?_)
  · exact measurableSet_regularSet_inter_preimage hUo hu (measurableSet_singleton r)
  · simp [indicator_of_mem hx.1]

omit [I.Boundaryless] [T3Space M] in
/-- The critical points of a Morse function have volume `0`. -/
private lemma volume_diff_regularSet (hm : IsMorseC2On I u U) :
    riemannianVolume I M (U \ regularSet I u U) = 0 := by
  have hc : (U \ regularSet I u U).Countable := by
    refine Set.Countable.mono (fun x hx ↦ ?_) hm.countable_setOf_mfderiv_eq_zero
    refine ⟨hx.1, ?_⟩
    have h : mgradient I u x = 0 := not_not.1 fun h ↦ hx.2 ⟨hx.1, h⟩
    exact mgradient_eq_zero_iff.1 h
  exact hc.measure_zero _

/-- The volume of a slice `{s ≤ u < t}` is the integral of `∫ |∇u|⁻¹ dℋ` on `[s, t)`. -/
private lemma volume_slice (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    (hm : IsMorseC2On I u U) (s t : ℝ) :
    riemannianVolume I M (U ∩ u ⁻¹' Ico s t) = ∫⁻ r in Ico s t, levelInv I u U r := by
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
      (Ico s t).indicator (levelInv I u U) r := by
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
private lemma superlevelVolume_eq_sub_integral (hu : IsSuperlevelAdmissible I u U τ c)
    (hm : IsMorseC2On I u U) {a b s : ℝ} (ha : τ < a) (hs : s ∈ Icc a b) :
    IntervalIntegrable (fun r ↦ (levelInv I u U r).toReal) volume a b ∧
      superlevelVolume (riemannianVolume I M) u U s =
        superlevelVolume (riemannianVolume I M) u U a - ∫ r in a..s, (levelInv I u U r).toReal := by
  have hcpt := hu.isCompact a ha
  have hfin : riemannianVolume I M {x ∈ U | a ≤ u x} ≠ ⊤ := hcpt.measure_lt_top.ne
  have hslice := volume_slice hu.isOpen hu.contMDiffOn hm
  have hab : a ≤ b := hs.1.trans hs.2
  have hJ : AEMeasurable (levelInv I u U) volume :=
    aemeasurable_levelInv hu.isOpen hu.contMDiffOn
  have hfin' : ∀ t, ∫⁻ r in Ico a t, levelInv I u U r ≠ ⊤ := fun t ↦ by
    rw [← hslice]
    exact ne_top_of_le_ne_top hfin (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1⟩)
  have hint : ∀ t, IntegrableOn (fun r ↦ (levelInv I u U r).toReal) (Ico a t) volume :=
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
  have h3 : ∫ r in a..s, (levelInv I u U r).toReal =
      (riemannianVolume I M (U ∩ u ⁻¹' Ico a s)).toReal := by
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Ico_eq_integral_Ioc, hslice,
      integral_toReal hJ.restrict (ae_lt_top' hJ.restrict (hfin' s))]
  rw [superlevelVolume, superlevelVolume, h3, hadd, ENNReal.toReal_add h1 h2]
  ring

/-- The distribution function of a Morse function is locally absolutely continuous. -/
theorem IsSuperlevelAdmissible.absolutelyContinuousOnInterval
    (hu : IsSuperlevelAdmissible I u U τ c) (hm : IsMorseC2On I u U) {a b : ℝ} (ha : τ < a)
    (hb : τ < b) :
    AbsolutelyContinuousOnInterval (superlevelVolume (riemannianVolume I M) u U) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have h := fun s (hs : s ∈ Icc a b) ↦ superlevelVolume_eq_sub_integral hu hm ha hs
  have hi := (h a (left_mem_Icc.2 hab)).1
  have hF := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ superlevelVolume (riemannianVolume I M) u U a) a b :=
    (LipschitzWith.const (superlevelVolume (riemannianVolume I M) u U a)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  refine (hconst.sub hF).congr fun s hs ↦ ?_
  rw [uIcc_of_le hab] at hs
  exact (h s hs).2.symm

/-- `μ' = -∫ |∇u|⁻¹ dℋ` almost everywhere above the level `τ`. -/
private lemma ae_hasDerivAt_superlevelVolume (hu : IsSuperlevelAdmissible I u U τ c)
    (hm : IsMorseC2On I u U) :
    ∀ᵐ t : ℝ, τ < t → levelInv I u U t ≠ ⊤ ∧
      HasDerivAt (superlevelVolume (riemannianVolume I M) u U) (-(levelInv I u U t).toReal) t := by
  have key : ∀ q : ℚ × ℚ, ∀ᵐ t : ℝ, τ < (q.1 : ℝ) → t ∈ Ioo (q.1 : ℝ) q.2 →
      levelInv I u U t ≠ ⊤ ∧
        HasDerivAt (superlevelVolume (riemannianVolume I M) u U) (-(levelInv I u U t).toReal) t := by
    intro q
    by_cases hq : τ < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2
    swap
    · exact Eventually.of_forall fun t h1 h2 ↦ (hq ⟨h1, (h2.1.trans h2.2).le⟩).elim
    obtain ⟨hτ, hab⟩ := hq
    have h := fun s (hs : s ∈ Icc (q.1 : ℝ) q.2) ↦ superlevelVolume_eq_sub_integral hu hm hτ hs
    have hi := (h _ (left_mem_Icc.2 hab)).1
    have hfin : ∫⁻ r in Ico (q.1 : ℝ) q.2, levelInv I u U r ≠ ⊤ := by
      rw [← volume_slice hu.isOpen hu.contMDiffOn hm]
      exact ne_top_of_le_ne_top (hu.isCompact _ hτ).measure_lt_top.ne
        (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    have htop := (ae_restrict_iff' measurableSet_Ico).1
      (ae_lt_top' (aemeasurable_levelInv hu.isOpen hu.contMDiffOn).restrict hfin)
    filter_upwards [hi.ae_hasDerivAt_integral, htop] with t ht ht' _ hmem
    have hmem' : t ∈ uIcc (q.1 : ℝ) q.2 := by
      rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hmem
    refine ⟨(ht' (Ioo_subset_Ico_self hmem)).ne, ?_⟩
    have hd := (ht hmem' _ left_mem_uIcc).const_sub (superlevelVolume (riemannianVolume I M) u U q.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with s hs
    exact (h s hs).2
  filter_upwards [ae_all_iff.2 key] with t ht hτ
  obtain ⟨a, haτ, hat⟩ := EReal.lt_iff_exists_rat_btwn.1 hτ
  obtain ⟨b, htb⟩ := exists_rat_gt t
  have hat' : (a : ℝ) < t := by exact_mod_cast hat
  exact ht (a, b) (by exact_mod_cast haτ) ⟨hat', htb⟩

variable (I) in
/-- The integral of `|∇u|` on a regular level set. -/
noncomputable def levelGrad (u : M → ℝ) (U : Set M) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in regularSet I u U ∩ u ⁻¹' {r}, ‖mgradient I u x‖ₑ ∂hypersurfaceMeasure I M

omit [Nontrivial E] in
/-- `r ↦ ∫_{u = r} |∇u| dℋ` is a.e.-measurable. -/
private lemma aemeasurable_levelGrad (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    AEMeasurable (levelGrad I u U) volume := by
  have hV := isOpen_regularSet (I := I) hUo hu
  have h := aemeasurable_lintegral_level (I := I) (u := u) hV
    ((hu.mono regularSet_subset).of_le one_le_two) (fun x hx ↦ hx.2)
    (measurable_indicator_enorm_mgradient hUo hu)
  refine h.congr (Eventually.of_forall fun r ↦ setLIntegral_congr_fun ?_ fun x hx ↦ ?_)
  · exact measurableSet_regularSet_inter_preimage hUo hu (measurableSet_singleton r)
  · simp [indicator_of_mem hx.1]

omit [Nontrivial E] in
/-- The coarea formula for `∫_U ψ(u) |∇u|²`. -/
lemma lintegral_comp_mul_sq_enorm_mgradient (hUo : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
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
    ((hu.mono regularSet_subset).of_le one_le_two) (fun x hx ↦ hx.2) hfm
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
  [BorelSpace M] [Nontrivial E] in
/-- A function of class `C²` on `U` is, near a compact set `K ⊆ U`, equal to a function of class
`C²` on the whole manifold. -/
lemma exists_contMDiff_eventuallyEq (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) 2 g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] u := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hUo hKU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := 2)
    hK.isClosed hKL
  refine ⟨fun x ↦ χ x * u x, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ U
    · exact (χ.contMDiff x).mul (hu.contMDiffAt (hUo.mem_nhds hx))
    · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hLU h)] with y hy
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
    change ∫ r in r₀..s, ψ r ≤ _
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_le_integral hψi (Eventually.of_forall hψ0)

omit [I.Boundaryless] [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ E
  fun x : M ↦ TangentSpace I x] [MeasurableSpace M] [BorelSpace M] [Nontrivial E]
  [FiniteDimensional ℝ E]
  [RiemannianBundle fun x : M ↦ TangentSpace I x] [IsManifold I ∞ M] in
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

omit [I.Boundaryless] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [Nontrivial E] [T3Space M] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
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

omit [Nontrivial E] in
/-- Green's identity tested with `φ(u)`, where `φ' = ψ` is supported above the level `r₀`. -/
private lemma setLIntegral_comp_mul_sq_le (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 < c)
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
  obtain ⟨g, hg, hgu⟩ := exists_contMDiff_eventuallyEq hu.isOpen hu.contMDiffOn hK
    (fun x hx ↦ hx.1)
  set Q := U.indicator fun x ↦ ψ (u x) * ‖mgradient I u x‖ ^ 2 with hQ
  have hinner : ∀ x, inner ℝ (mgradient I F x) (mgradient I g x) = Q x :=
    inner_mgradient_indicator_comp hu.isOpen hu.contMDiffOn hφd hψ0' hFsupp hgu
  set K₀ := {x ∈ U | r₀ ≤ u x}
  have hK₀ : IsCompact K₀ := hu.isCompact r₀ hr₀
  have hint : 0 ≤ c * ∫ r, ψ r := mul_nonneg hc.le (integral_nonneg hψ0)
  have hbound : ∀ x, -(F x * laplaceBeltrami I g x) ≤
      K₀.indicator (fun _ ↦ c * ∫ r, ψ r) x := by
    intro x
    by_cases hx : x ∈ K
    · have hx₀ : x ∈ K₀ := ⟨hx.1, hr₁.le.trans hx.2⟩
      have hΔ : laplaceBeltrami I g x = laplaceBeltrami I u x :=
        laplaceBeltrami_congr_of_eventuallyEq I (hg x) (hgu x hx)
      have hlow := hu.le_laplacian x hx.1
        (hr₀.trans_le (EReal.coe_le_coe_iff.2 hx₀.2))
      have hFx : F x = φ (u x) := indicator_of_mem hx.1 _
      obtain ⟨h0, h1⟩ := hφle (u x) hx₀.2
      rw [indicator_of_mem hx₀, hΔ, hFx]
      nlinarith [mul_le_mul_of_nonneg_left hlow h0, mul_le_mul_of_nonneg_left h1 hc.le]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hFsupp h), zero_mul, neg_zero]
      exact indicator_nonneg (fun _ _ ↦ hint) x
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
  have hQ0 : ∀ x, 0 ≤ Q x := fun x ↦
    indicator_nonneg (fun y _ ↦ mul_nonneg (hψ0 _) (sq_nonneg _)) x
  have hlhs : ∫⁻ x in U, ENNReal.ofReal (ψ (u x)) * ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M =
      ENNReal.ofReal (∫ x, Q x ∂riemannianVolume I M) := by
    rw [ofReal_integral_eq_lintegral_ofReal hQi (Eventually.of_forall hQ0),
      ← lintegral_indicator hu.isOpen.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ U
    · rw [hQ, indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_mul (hψ0 _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · rw [hQ, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [hlhs, ← ofReal_measureReal hK₀.measure_lt_top.ne, ← ENNReal.ofReal_mul hint]
  refine ENNReal.ofReal_le_ofReal (hmono.trans_eq ?_)
  rw [integral_indicator_const _ hK₀.measurableSet, smul_eq_mul, mul_comm]

omit [Nontrivial E] in
/-- The integral of `∫ |∇u| dℋ` on an interval of levels above `r₀`. -/
private lemma setLIntegral_levelGrad_le (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 < c)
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
    rw [lintegral_comp_mul_sq_enorm_mgradient hu.isOpen hu.contMDiffOn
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
      change 2 * ((q - p) / 2 + δ) = _
      ring
    calc ∫⁻ r in Icc p q, levelGrad I u U r
        = ∫⁻ r in Icc p q, ENNReal.ofReal (b r) * levelGrad I u U r := by
          refine setLIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
          have : b r = 1 := b.one_of_mem_closedBall (by
            rw [Real.closedBall_eq_Icc]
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

omit [Nontrivial E] in
/-- `∫_{u = r} |∇u| dℋ ≤ c μ(r₀)` for almost every level `r > r₀`. -/
lemma ae_levelGrad_le_of_lt (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 < c)
    {r₀ : ℝ} (hr₀ : τ < r₀) :
    ∀ᵐ r : ℝ, r₀ < r → levelGrad I u U r ≤
      ENNReal.ofReal c * riemannianVolume I M {x ∈ U | r₀ ≤ u x} := by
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
    have hm := (aemeasurable_levelGrad (I := I) hu.isOpen hu.contMDiffOn).restrict
      (s := Icc a b)
    have htop := (ae_restrict_iff' measurableSet_Icc).1 (ae_lt_top' hm hfin)
    have hi : IntervalIntegrable (fun r ↦ (levelGrad I u U r).toReal) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpq.le).2
        (integrable_toReal_of_lintegral_ne_top hm hfin)
    filter_upwards [hi.ae_hasDerivAt_integral, htop] with r hr hr' _ hmem
    have hmem' : r ∈ uIcc a b := by rw [uIcc_of_le hpq.le]; exact Ioo_subset_Icc_self hmem
    have hd := hr hmem' a left_mem_uIcc
    have hslope : ∀ y ∈ Ioo r b,
        slope (fun x ↦ ∫ t in a..x, (levelGrad I u U t).toReal) r y ≤ c * W.toReal := by
      intro y hy
      have hay : a < y := hmem.1.trans hy.1
      have hsub : ∫⁻ t in Icc r y, levelGrad I u U t ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (lintegral_mono_set (Icc_subset_Icc hmem.1.le hy.2.le))
      have h1 : ∫ t in r..y, (levelGrad I u U t).toReal ≤ c * W.toReal * (y - r) := by
        have hm' := (aemeasurable_levelGrad (I := I) hu.isOpen hu.contMDiffOn).restrict
          (s := Icc r y)
        rw [intervalIntegral.integral_of_le hy.1.le, ← integral_Icc_eq_integral_Ioc,
          integral_toReal hm' (ae_lt_top' hm' hsub)]
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt)
          (setLIntegral_levelGrad_le hu hc hr₀ (hp.trans hmem.1) hy.1)).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hc.le (sub_nonneg.2 hy.1.le))]
        ring
      have hsub1 : uIcc a y ⊆ uIcc a b := by
        rw [uIcc_of_le hay.le, uIcc_of_le hpq.le]; exact Icc_subset_Icc_right hy.2.le
      have hsub2 : uIcc a r ⊆ uIcc a b := by
        rw [uIcc_of_le hmem.1.le, uIcc_of_le hpq.le]; exact Icc_subset_Icc_right hmem.2.le
      rw [slope_def_field, intervalIntegral.integral_interval_sub_left (hi.mono_set hsub1)
        (hi.mono_set hsub2), div_le_iff₀ (sub_pos.2 hy.1)]
      exact h1
    have hle : (levelGrad I u U r).toReal ≤ c * W.toReal := by
      refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd |>.mono_left
        (nhdsWithin_mono r fun y hy ↦ ne_of_gt hy : 𝓝[>] r ≤ 𝓝[≠] r)) ?_
      filter_upwards [Ioo_mem_nhdsGT hmem.2] with y hy
      exact hslope y hy
    rw [← ENNReal.ofReal_toReal (hr' (Ioo_subset_Icc_self hmem)).ne,
      ← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal hle
  filter_upwards [ae_all_iff.2 key] with r hr h
  obtain ⟨a, ha, har⟩ := exists_rat_btwn h
  obtain ⟨b, hrb⟩ := exists_rat_gt r
  exact hr (a, b) ha ⟨har, hrb⟩

/-- **Step (1), Green.** `∫_{u = t} |∇u| dℋ ≤ c μ(t)` for almost every `t > τ`. -/
private lemma ae_levelGrad_le (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 < c)
    (hm : IsMorseC2On I u U) :
    ∀ᵐ t : ℝ, τ < t → levelGrad I u U t ≤
      ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U t) := by
  have key : ∀ q : ℚ, ∀ᵐ r : ℝ, τ < (q : ℝ) → (q : ℝ) < r → levelGrad I u U r ≤
      ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U q) := by
    intro q
    by_cases hq : τ < (q : ℝ)
    swap
    · exact Eventually.of_forall fun r h ↦ (hq h).elim
    filter_upwards [ae_levelGrad_le_of_lt hu hc hq] with r hr _ h
    rw [ENNReal.ofReal_mul hc.le, superlevelVolume,
      ENNReal.ofReal_toReal (hu.isCompact _ hq).measure_lt_top.ne]
    exact hr h
  filter_upwards [ae_all_iff.2 key, ae_hasDerivAt_superlevelVolume hu hm] with t ht hd hτ
  obtain ⟨a, haτ, hat⟩ := EReal.lt_iff_exists_rat_btwn.1 hτ
  have hat' : (a : ℝ) < t := by exact_mod_cast hat
  have hcont := (hd hτ).2.continuousAt
  have htend : Tendsto (fun s ↦ ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U s)) (𝓝[<] t)
      (𝓝 (ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U t))) :=
    (ENNReal.tendsto_ofReal (hcont.tendsto.const_mul c)).mono_left nhdsWithin_le_nhds
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have h1 := (htend.eventually_lt_const hy).and (Ioo_mem_nhdsLT hat')
  obtain ⟨s, hs, hsI⟩ := h1.exists
  obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hsI.2
  have hqτ : τ < (q : ℝ) := by
    have h2 : (a : ℝ) < q := hsI.1.trans hsq
    have h3 : τ < ((a : ℝ) : EReal) := by exact_mod_cast haτ
    exact h3.trans (EReal.coe_lt_coe_iff.2 h2)
  refine (ht q hqτ hqt).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hs.le)
  have hsτ : τ < (s : EReal) := by
    have h3 : τ < ((a : ℝ) : EReal) := by exact_mod_cast haτ
    exact h3.trans (EReal.coe_lt_coe_iff.2 hsI.1)
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hu.isCompact s hsτ).measure_lt_top.ne
    (measure_mono fun x hx ↦ ⟨hx.1, hsq.le.trans hx.2⟩)) hc.le

omit [I.Boundaryless] [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ E
  fun x : M ↦ TangentSpace I x] [MeasurableSpace M] [BorelSpace M] [Nontrivial E]
  [T3Space M] in
/-- A superlevel set `{x ∈ U | r < u(x)}` at a level without critical points has smooth
boundary. -/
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

omit [I.Boundaryless] [SecondCountableTopology M] [Nontrivial E] in
/-- **Step (3), Cauchy-Schwarz**: `ℋ({u = t})² ≤ (∫ |∇u| dℋ) (∫ |∇u|⁻¹ dℋ)` on a level set
without critical points. -/
private lemma sq_measure_level_le (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) {r : ℝ}
    (hr : ∀ x ∈ U, u x = r → mgradient I u x ≠ 0) :
    hypersurfaceMeasure I M {x ∈ U | u x = r} ^ 2 ≤
      levelGrad I u U r * levelInv I u U r := by
  set V := regularSet I u U
  set N := V.indicator fun x ↦ ‖mgradient I u x‖ₑ with hN
  have hNm : Measurable N := measurable_indicator_enorm_mgradient hUo hu
  have hset : {x ∈ U | u x = r} = V ∩ u ⁻¹' {r} := by
    ext x
    exact ⟨fun h ↦ ⟨⟨h.1, hr x h.1 h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hmeas : MeasurableSet (V ∩ u ⁻¹' {r}) :=
    measurableSet_regularSet_inter_preimage hUo hu (measurableSet_singleton r)
  set ν := (hypersurfaceMeasure I M).restrict (V ∩ u ⁻¹' {r})
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h2 (f := fun x ↦ N x ^ (2⁻¹ : ℝ))
    (g := fun x ↦ (N x)⁻¹ ^ (2⁻¹ : ℝ)) (hNm.pow_const _).aemeasurable
    (hNm.inv.pow_const _).aemeasurable
  have hsq : ∀ a : ℝ≥0∞, (a ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have h1 : ∫⁻ x, ((fun x ↦ N x ^ (2⁻¹ : ℝ)) * fun x ↦ (N x)⁻¹ ^ (2⁻¹ : ℝ)) x ∂ν =
      hypersurfaceMeasure I M {x ∈ U | u x = r} := by
    rw [hset, ← setLIntegral_one]
    refine setLIntegral_congr_fun hmeas fun x hx ↦ ?_
    have h0 : N x ≠ 0 := by
      rw [hN, indicator_of_mem hx.1]; simpa using hx.1.2
    have ht : N x ≠ ⊤ := by
      rw [hN, indicator_of_mem hx.1]; simp
    change N x ^ (2⁻¹ : ℝ) * (N x)⁻¹ ^ (2⁻¹ : ℝ) = 1
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel h0 ht,
      ENNReal.one_rpow]
  have hD : ∫⁻ x, N x ∂ν = levelGrad I u U r :=
    setLIntegral_congr_fun hmeas fun x hx ↦ by simp [hN, indicator_of_mem hx.1]
  have hJ : ∫⁻ x, (N x)⁻¹ ∂ν = levelInv I u U r :=
    setLIntegral_congr_fun hmeas fun x hx ↦ by simp [hN, indicator_of_mem hx.1]
  simp_rw [hsq] at h
  rw [h1, hD, hJ] at h
  refine (pow_le_pow_left h 2).trans_eq ?_
  have hsq' : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [mul_pow, hsq', hsq']

omit [Nontrivial E] in
/-- **Steps (2) and (3)** at a level `t` without critical points, where `μ` is continuous and
`∫ |∇u| dℋ ≤ c μ(t)`: the isoperimetric inequality gives `H(μ) ≤ c μ ∫ |∇u|⁻¹ dℋ`. -/
private lemma le_mul_levelInv (hiso : IsoperimetricInequality I (riemannianVolume I M) h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) (hs : ContMDiffOn I 𝓘(ℝ) ∞ u U) {t : ℝ}
    (hτ : τ < t) (hcrit : ∀ x ∈ U, u x = t → mfderiv I 𝓘(ℝ) u x ≠ 0)
    (hcont : ContinuousAt (superlevelVolume (riemannianVolume I M) u U) t) (hfin : levelInv I u U t ≠ ⊤)
    (hD : levelGrad I u U t ≤ ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U t))
    (hmass : superlevelVolume (riemannianVolume I M) u U t ∈ massInterval (riemannianVolume I M univ)) :
    h (superlevelVolume (riemannianVolume I M) u U t) ≤
      c * superlevelVolume (riemannianVolume I M) u U t * (levelInv I u U t).toReal := by
  have hcpt := hu.isCompact t hτ
  obtain ⟨hA, hAc, hAs, hAf⟩ := hasSmoothBoundary_superlevel hu.isOpen hs hcpt hcrit
  set A := {x ∈ U | t < u x}
  set μ := superlevelVolume (riemannianVolume I M) u U
  have hAle : riemannianVolume I M A ≤ riemannianVolume I M {x ∈ U | t ≤ u x} :=
    measure_mono fun x hx ↦ ⟨hx.1, hx.2.le⟩
  have hAt : riemannianVolume I M A ≠ ⊤ := ne_top_of_le_ne_top hcpt.measure_lt_top.ne hAle
  -- continuity of `μ` shows that the level set has no volume
  have hvol : (riemannianVolume I M A).toReal = μ t := by
    refine le_antisymm (ENNReal.toReal_mono hcpt.measure_lt_top.ne hAle) ?_
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact ENNReal.toReal_mono hAt (measure_mono fun x hx ↦
      ⟨hx.1, lt_of_lt_of_le (mem_Ioi.1 hs') hx.2⟩)
  have h1 := hiso.le_sq A hA hAc hAs (by rw [hvol]; exact hmass)
  rw [hvol] at h1
  have h2 : ENNReal.ofReal (h (μ t)) ≤
      ENNReal.ofReal (c * μ t) * levelInv I u U t := by
    refine h1.trans ((pow_le_pow_left (measure_mono hAf) 2).trans
      ((sq_measure_level_le hu.isOpen hu.contMDiffOn fun x hx hxt h0 ↦
        hcrit x hx hxt (mgradient_eq_zero_iff.1 h0)).trans ?_))
    gcongr
  have hμ0 : 0 ≤ c * μ t := mul_nonneg hc.le ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hμ0] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hμ0 ENNReal.toReal_nonneg)).1 h2

/-- **Theorem 1.1 for smooth functions**: `μ' ≤ -H(μ) / (c μ)` almost everywhere. -/
theorem IsSuperlevelAdmissible.ae_deriv_le_of_contMDiffOn
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) (hs : ContMDiffOn I 𝓘(ℝ) ∞ u U)
    (hm : IsMorseC2On I u U) :
    ∀ᵐ t : ℝ, τ < t → (∃ x ∈ U, t < u x) → ∃ d, HasDerivAt (superlevelVolume (riemannianVolume I M) u U) d t ∧
      d ≤ -(h (superlevelVolume (riemannianVolume I M) u U t) / (c * superlevelVolume (riemannianVolume I M) u U t)) := by
  have hcrit : ∀ᵐ t : ℝ, t ∉ u '' {x ∈ U | mfderiv I 𝓘(ℝ) u x = 0} :=
    (hm.countable_setOf_mfderiv_eq_zero.image u).ae_notMem volume
  filter_upwards [ae_hasDerivAt_superlevelVolume hu hm, ae_levelGrad_le hu hc hm, hcrit]
    with t hd hD ht hτ hne
  obtain ⟨hfin, hd⟩ := hd hτ
  have hcpt := hu.isCompact t hτ
  refine ⟨_, hd, ?_⟩
  set μ := superlevelVolume (riemannianVolume I M) u U t
  have hμpos : 0 < μ := by
    obtain ⟨x, hx, hxt⟩ := hne
    have hA : IsOpen {x ∈ U | t < u x} :=
      hs.continuousOn.isOpen_inter_preimage hu.isOpen isOpen_Ioi
    have h0 := hA.measure_pos (riemannianVolume I M) ⟨x, hx, hxt⟩
    exact ENNReal.toReal_pos (h0.trans_le (measure_mono
      (t := {x ∈ U | t ≤ u x}) fun y hy ↦ ⟨hy.1, hy.2.le⟩)).ne' hcpt.measure_lt_top.ne
  have hofReal : ENNReal.ofReal μ = riemannianVolume I M {x ∈ U | t ≤ u x} :=
    ENNReal.ofReal_toReal hcpt.measure_lt_top.ne
  have hle : ENNReal.ofReal μ ≤ riemannianVolume I M univ :=
    hofReal ▸ measure_mono (subset_univ _)
  rcases hle.lt_or_eq with hlt | heq
  · have h1 := le_mul_levelInv hiso hc hu hs hτ (fun x hx hxt h0 ↦ ht ⟨x, ⟨hx, h0⟩, hxt⟩)
      hd.continuousAt hfin (hD hτ) ⟨hμpos, hlt⟩
    rw [neg_le_neg_iff, div_le_iff₀ (mul_pos hc hμpos), mul_comm]
    exact h1
  · have htop : riemannianVolume I M univ ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
    have h0 : h μ = 0 := by
      have := hreg.eq_zero htop
      rwa [← heq, ENNReal.toReal_ofReal hμpos.le] at this
    rw [h0, zero_div, neg_zero, neg_nonpos]
    exact ENNReal.toReal_nonneg

end AnalysisToolkit.RiemannianManifold
