/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Dbar.Several.BasicEstimate
import AnalysisToolkit.Dbar.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import all AnalysisToolkit.Dbar.Several.Defs
import all AnalysisToolkit.Dbar.Several.BasicEstimate
import all AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import all AnalysisToolkit.Dbar.Several.Mollify
import all AnalysisToolkit.Dbar.Several.Estimate

/-!
# The weak solution of `∂̄u = g` in `L²(e^{-φ})`, by duality

## Main results

* `AnalysisToolkit.exists_integral_mul_conj_dbarAdj_eq_of_const_le_leviForm`: the weak
  solution with the bound `c⁻¹`, for a `C²` weight whose Levi form is at least `c ‖v‖²` and
  weakly closed data in `L²(e^{-φ})`.
* `AnalysisToolkit.IsDbarClosed.integral_mul_conjWirtingerDeriv_sub_eq_zero`: a closed form of
  class `C¹` is weakly closed.

The space of weakly closed forms is an orthogonal complement in `L²(e^{-φ}; ℂⁿ)`, so that no
separate closedness argument is needed. The Riesz representation step is
`AnalysisToolkit.exists_inner_eq_of_norm_le`.

The private lemmas of `Defs`, `BasicEstimate`, `WeaklyHolomorphic`, `Mollify` and `Estimate` are
read with `import all`.

**Provenance.** MR2217685, `Hormander/Duality.lean` (same author, Apache-2.0).
-/

public noncomputable section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate Convolution

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

/-- The squared norm in `L²(e^{-φ} dV)` as a weighted integral. -/
private theorem norm_sq_toLp_wMeas {E : Type*} [NormedAddCommGroup E] {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : Continuous φ) {f : EuclideanSpace ℂ ι → E} (hf : MemLp f 2 (wMeas φ)) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 * Real.exp (-φ z) := by
  rw [MemLp.norm_toLp_sq, integral_wMeas hφ]
  simp only [smul_eq_mul, mul_comm]

/-- The inner product in `L²(e^{-φ} dV)` as a weighted integral. -/
private theorem inner_toLp_wMeas {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {a b : EuclideanSpace ℂ ι → ℂ} (ha : MemLp a 2 (wMeas φ)) (hb : MemLp b 2 (wMeas φ)) :
    inner ℂ (ha.toLp a) (hb.toLp b) = ∫ z, b z * conj (a z) * Real.exp (-φ z) := by
  have h : ∫ z, b z * conj (a z) ∂wMeas φ = ∫ z, b z * conj (a z) * Real.exp (-φ z) := by
    rw [integral_wMeas hφ]
    simp only [Complex.real_smul, mul_comm]
  rw [L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-- A form with coefficients `f j`, as a function with values in `ℂⁿ`. -/
private def formFun (f : ι → EuclideanSpace ℂ ι → ℂ) (z : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j ↦ f j z

/-- A form with coefficients in `L²(e^{-φ} dV)` is in `L²(e^{-φ} dV; ℂⁿ)`. -/
private theorem memLp_formFun {φ : EuclideanSpace ℂ ι → ℝ} {f : ι → EuclideanSpace ℂ ι → ℂ}
    (hf : ∀ j, MemLp (f j) 2 (wMeas φ)) : MemLp (formFun f) 2 (wMeas φ) :=
  MemLp.of_eval_piLp fun j ↦ hf j

/-- The inner product of two forms in `L²(e^{-φ} dV; ℂⁿ)` as a weighted integral. -/
private theorem inner_formFun {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {f g : ι → EuclideanSpace ℂ ι → ℂ} (hf : MemLp (formFun f) 2 (wMeas φ))
    (hg : MemLp (formFun g) 2 (wMeas φ)) :
    inner ℂ (hf.toLp _) (hg.toLp _) =
      ∫ z, (∑ j, g j z * conj (f j z)) * Real.exp (-φ z) := by
  have h : ∫ z, ∑ j, g j z * conj (f j z) ∂wMeas φ =
      ∫ z, (∑ j, g j z * conj (f j z)) * Real.exp (-φ z) := by
    rw [integral_wMeas hφ]
    simp only [Complex.real_smul, mul_comm]
  rw [L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2, PiLp.inner_apply]
  simp only [formFun, RCLike.inner_apply]

/-- The test forms. -/
private def testForms (ι : Type*) [Fintype ι] : Submodule ℂ (ι → EuclideanSpace ℂ ι → ℂ) where
  carrier := {α | (∀ j, ContDiff ℝ 2 (α j)) ∧ ∀ j, HasCompactSupport (α j)}
  add_mem' h h' := ⟨fun j ↦ (h.1 j).add (h'.1 j), fun j ↦ (h.2 j).add (h'.2 j)⟩
  zero_mem' := ⟨fun _ ↦ contDiff_const, fun _ ↦ HasCompactSupport.zero⟩
  smul_mem' a _ h := ⟨fun j ↦ (h.1 j).const_smul a, fun j ↦
    (h.2 j).comp_left (g := fun x : ℂ ↦ a • x) (smul_zero a)⟩

variable [DecidableEq ι]

/-- The test form `h` with `⟨h, β⟩ = ∫ (βⱼ ∂̄ᵢχ - βᵢ ∂̄ⱼχ) dV`. -/
private def curlTest (φ : EuclideanSpace ℂ ι → ℝ) (i j : ι) (χ : EuclideanSpace ℂ ι → ℂ)
    (l : ι) (z : EuclideanSpace ℂ ι) : ℂ :=
  Real.exp (φ z) *
    ((Pi.single j (conj (conjWirtingerDeriv χ z (EuclideanSpace.single i 1))) : ι → ℂ) l -
      (Pi.single i (conj (conjWirtingerDeriv χ z (EuclideanSpace.single j 1))) : ι → ℂ) l)

/-- The coefficients of `curlTest` belong to `L²(e^{-φ} dV)`. -/
private theorem memLp_curlTest {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) (i j : ι)
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (l : ι) :
    MemLp (curlTest φ i j χ l) 2 (wMeas φ) := by
  have := isLocallyFiniteMeasure_wMeas hφ
  have hc : ∀ i : ι,
      Continuous fun z ↦ conj (conjWirtingerDeriv χ z (EuclideanSpace.single i 1)) := fun i ↦
    continuous_conj.comp ((hχ.of_le one_le_two).continuous_conjWirtingerDeriv_apply _)
  have h0 : ∀ z ∉ tsupport χ, ∀ i : ι,
      conj (conjWirtingerDeriv χ z (EuclideanSpace.single i 1)) = 0 :=
    fun z hz i ↦ by simp [conjWirtingerDeriv_of_notMem_tsupport hz]
  have hs : ∀ (a b : ι), Continuous fun z ↦
      (Pi.single a (conj (conjWirtingerDeriv χ z (EuclideanSpace.single b 1))) : ι → ℂ) l :=
    fun a b ↦ (continuous_apply l).comp ((continuous_single a).comp (hc b))
  refine Continuous.memLp_of_hasCompactSupport ?_
    (HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun z hz ↦ ?_)
  · exact (continuous_ofReal.comp hφ.rexp).mul ((hs j i).sub (hs i j))
  · by_contra h
    exact hz (by simp [curlTest, h0 z h])

/-- Pairing with `curlTest` gives the weak form of `∂̄ᵢfⱼ - ∂̄ⱼfᵢ`. -/
private theorem inner_curlTest {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) (i j : ι)
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    {f : ι → EuclideanSpace ℂ ι → ℂ} (hf : MemLp (formFun f) 2 (wMeas φ)) :
    inner ℂ ((memLp_formFun (memLp_curlTest hφ i j hχ hχc)).toLp _) (hf.toLp _) =
      ∫ z, (f j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        f i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) := by
  rw [inner_formFun hφ]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h1 := ofReal_exp_mul_exp_neg (φ z)
  have h2 : ∑ l, f l z * conj (curlTest φ i j χ l z) = Real.exp (φ z) *
      (f j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        f i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) := by
    simp only [curlTest, map_mul, conj_ofReal, map_sub, Pi.single_apply, apply_ite conj,
      map_zero, conj_conj, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  dsimp only
  rw [h2]
  linear_combination (f j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
    f i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) * h1

/-- The closed subspace of the weakly closed forms. -/
private def closedForms (φ : EuclideanSpace ℂ ι → ℝ) :
    Submodule ℂ (Lp (EuclideanSpace ℂ ι) 2 (wMeas φ)) :=
  (Submodule.span ℂ {h | ∃ (i j : ι) (χ : EuclideanSpace ℂ ι → ℂ),
    ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ h =ᵐ[wMeas φ] formFun (curlTest φ i j χ)})ᗮ

/-- The closed forms are an orthogonal complement, so they have an orthogonal projection. -/
private instance (φ : EuclideanSpace ℂ ι → ℝ) : (closedForms φ).HasOrthogonalProjection := by
  unfold closedForms
  infer_instance

/-- A form is in `closedForms` exactly when it is `∂̄`-closed in the sense of distributions. -/
private theorem mem_closedForms_iff {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {f : ι → EuclideanSpace ℂ ι → ℂ} (hf : MemLp (formFun f) 2 (wMeas φ)) :
    hf.toLp _ ∈ closedForms φ ↔ ∀ i j, ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 χ →
      HasCompactSupport χ →
      ∫ z, (f j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        f i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0 := by
  rw [closedForms, Submodule.mem_orthogonal]
  constructor
  · intro h i j χ hχ hχc
    rw [← inner_curlTest hφ i j hχ hχc hf]
    exact h _ (Submodule.subset_span ⟨i, j, χ, hχ, hχc, MemLp.coeFn_toLp _⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, j, χ, hχ, hχc, hae⟩ := hu
      have he : u = (memLp_formFun (memLp_curlTest hφ i j hχ hχc)).toLp _ :=
        Lp.ext (hae.trans (MemLp.coeFn_toLp _).symm)
      rw [he, inner_curlTest hφ i j hχ hχc hf]
      exact h i j χ hχ hχc
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- A closed `(0,1)`-form `g` of class `C¹` is closed in the sense of distributions:
`∫ (gⱼ ∂̄ᵢχ - gᵢ ∂̄ⱼχ) = 0` for every `C¹` function `χ` with compact support, where `gⱼ` are the
coefficients of `g`. -/
theorem IsDbarClosed.integral_mul_conjWirtingerDeriv_sub_eq_zero
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hg : IsDbarClosed g)
    (hgs : ContDiff ℝ 1 g) (i j : ι) {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) :
    ∫ z, (g z (EuclideanSpace.single j 1) * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
      g z (EuclideanSpace.single i 1) *
        conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0 := by
  have hg1 (w : EuclideanSpace ℂ ι) : ContDiff ℝ 1 fun z ↦ g z w := contDiff_form_apply hgs w
  have hint : ∀ a b : ι, Integrable fun z ↦
      g z (EuclideanSpace.single a 1) *
        conjWirtingerDeriv χ z (EuclideanSpace.single b 1) := fun a b ↦
    ((hg1 _).continuous.mul (hχ.continuous_conjWirtingerDeriv_apply _))
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_conjWirtingerDeriv_apply hχc _).mul_left
  rw [integral_sub (hint j i) (hint i j),
    integral_mul_conjWirtingerDeriv_eq_neg isOpen_univ (hg1 _).contDiffOn hχ hχc (subset_univ _),
    integral_mul_conjWirtingerDeriv_eq_neg isOpen_univ (hg1 _).contDiffOn hχ hχc (subset_univ _)]
  simp only [hg _ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1),
    sub_self]

/-- The estimate for the projection of a test form on the weakly closed forms. -/
private theorem norm_sq_starProjection_le {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {c : ℝ} (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re) {α : ι → EuclideanSpace ℂ ι → ℂ}
    (hα : ∀ j, ContDiff ℝ 2 (α j)) (hαc : ∀ j, HasCompactSupport (α j))
    (ha : MemLp (formFun α) 2 (wMeas φ)) (hb : MemLp (dbarAdj φ α) 2 (wMeas φ)) :
    c * ‖(closedForms φ).starProjection (ha.toLp _)‖ ^ 2 ≤ ‖hb.toLp _‖ ^ 2 := by
  have hφ' := hφ.continuous
  have := isLocallyFiniteMeasure_wMeas hφ'
  set P := (closedForms φ).starProjection (ha.toLp _) with hP
  set β : ι → EuclideanSpace ℂ ι → ℂ := fun j z ↦ P z j
  have hβ : ∀ j, MemLp (β j) 2 (wMeas φ) := fun j ↦ MemLp.eval_piLp (Lp.memLp P) j
  have hβF : MemLp (formFun β) 2 (wMeas φ) := memLp_formFun hβ
  have hPβ : hβF.toLp _ = P := Lp.ext hβF.coeFn_toLp
  have hmem : hβF.toLp _ ∈ closedForms φ := by
    rw [hPβ]; exact Submodule.starProjection_apply_mem _ _
  have hδ : ∀ w : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        ∫ z, w z * conj (dbarAdj φ α z) * Real.exp (-φ z) := by
    intro w hw hwc
    have hdw : ∀ j : ι,
        MemLp (fun z ↦ conjWirtingerDeriv w z (EuclideanSpace.single j 1)) 2 (wMeas φ) := fun j ↦
      ((hw.of_le one_le_two).continuous_conjWirtingerDeriv_apply _).memLp_of_hasCompactSupport
        (hasCompactSupport_conjWirtingerDeriv_apply hwc _)
    have hD := memLp_formFun hdw
    have hDm : hD.toLp _ ∈ closedForms φ := (mem_closedForms_iff hφ' hD).2
      fun i j χ hχ hχc ↦
        (isDbarClosed_conjWirtingerDeriv hw).integral_mul_conjWirtingerDeriv_sub_eq_zero
          (contDiff_conjWirtingerDeriv (n := 1) hw) i j (hχ.of_le one_le_two) hχc
    have h0 := Submodule.inner_left_of_mem_orthogonal hDm
      (Submodule.sub_starProjection_mem_orthogonal (K := closedForms φ) (ha.toLp _))
    rw [inner_sub_left, sub_eq_zero, ← hP, ← hPβ, inner_formFun hφ', inner_formFun hφ'] at h0
    rw [← h0, integral_mul_conj_dbarAdj (hφ.of_le one_le_two) (fun j ↦ (hα j).of_le one_le_two) hαc
      (hw.of_le one_le_two)]
  have h := weak_estimate_wMeas hφ hφc hβ hb
    (fun i j ↦ (mem_closedForms_iff hφ' hβF).1 hmem i j) hδ
  rw [← hPβ, norm_sq_toLp_wMeas hφ', norm_sq_toLp_wMeas hφ']
  simpa only [formFun, EuclideanSpace.norm_sq_eq] using h

/-- `dbarAdj` is additive on test forms. -/
private theorem dbarAdj_add {φ : EuclideanSpace ℂ ι → ℝ} {α α' : ι → EuclideanSpace ℂ ι → ℂ}
    (hα : α ∈ testForms ι) (hα' : α' ∈ testForms ι) (z : EuclideanSpace ℂ ι) :
    dbarAdj φ (α + α') z = dbarAdj φ α z + dbarAdj φ α' z := by
  have h (j : ι) : wirtingerDeriv (α j + α' j) z (EuclideanSpace.single j 1) =
      wirtingerDeriv (α j) z (EuclideanSpace.single j 1) +
        wirtingerDeriv (α' j) z (EuclideanSpace.single j 1) := by
    rw [wirtingerDeriv_add ((hα.1 j).differentiable (by simp) z)
      ((hα'.1 j).differentiable (by simp) z)]
    rfl
  simp only [dbarAdj, h, Pi.add_apply, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `dbarAdj` commutes with complex scalars on test forms. -/
private theorem dbarAdj_smul {φ : EuclideanSpace ℂ ι → ℝ} {α : ι → EuclideanSpace ℂ ι → ℂ}
    (hα : α ∈ testForms ι) (a : ℂ) (z : EuclideanSpace ℂ ι) :
    dbarAdj φ (a • α) z = a * dbarAdj φ α z := by
  have h : ∀ j, wirtingerDeriv (a • α j) z (EuclideanSpace.single j 1) =
      a * wirtingerDeriv (α j) z (EuclideanSpace.single j 1) := by
    intro j
    have h1 := (((hα.1 j).differentiable (by simp) z).hasFDerivAt).const_smul a
    rw [wirtingerDeriv_apply, wirtingerDeriv_apply, h1.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  simp only [dbarAdj, h, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The adjoint of a test form is in `L²(e^{-φ} dV)`. -/
private theorem memLp_dbarAdj {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {α : ι → EuclideanSpace ℂ ι → ℂ} (hα : α ∈ testForms ι) : MemLp (dbarAdj φ α) 2 (wMeas φ) := by
  have := isLocallyFiniteMeasure_wMeas hφ.continuous
  have hd : ∀ j, Continuous fun z ↦ wirtingerDeriv (α j) z (EuclideanSpace.single j 1) := fun j ↦
    ((hα.1 j).of_le one_le_two).continuous_wirtingerDeriv_apply _
  have hc : Continuous (dbarAdj φ α) :=
    (continuous_finsetSum _ fun j _ ↦ (hd j).sub
      ((continuous_wirtingerDeriv_ofReal hφ _).mul (hα.1 j).continuous)).neg
  refine hc.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun j ↦ (hα.2 j).isCompact) fun z hz ↦ ?_)
  by_contra h
  rw [mem_iUnion, not_exists] at h
  refine hz ?_
  simp [dbarAdj, wirtingerDeriv_apply, fderiv_of_notMem_tsupport ℝ (h _),
    image_eq_zero_of_notMem_tsupport (h _)]

/-- The coefficients of a form with `∫ ‖g‖² e^{-φ} < ∞` are in `L²(e^{-φ} dV)`. -/
private theorem memLp_apply_single {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) (j : ι) :
    MemLp (fun z ↦ g z (EuclideanSpace.single j 1)) 2 (wMeas φ) := by
  have hgj : AEStronglyMeasurable (fun z ↦ g z (EuclideanSpace.single j 1)) volume :=
    ((ContinuousLinearMap.apply' ℂ (starRingEnd ℂ)
      (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ).continuous.comp_aestronglyMeasurable hg
  rw [memLp_two_wMeas_iff hφ hgj]
  refine hint.mono' ((hgj.norm.pow 2).mul hφ.neg.rexp.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_sq_eq_sum_norm_sq_apply_single (g z)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j ↦ ‖g z (EuclideanSpace.single j 1)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (Real.exp_pos _).le

/-- The a priori bound `|⟨G, α⟩| ≤ c^{-1/2} ‖G‖ ‖dbarAdj φ α‖` for a closed form `G`. -/
private theorem norm_inner_le_of_mem_closedForms {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {G : Lp (EuclideanSpace ℂ ι) 2 (wMeas φ)} (hG : G ∈ closedForms φ)
    {α : ι → EuclideanSpace ℂ ι → ℂ} (hα : α ∈ testForms ι)
    (ha : MemLp (formFun α) 2 (wMeas φ)) (hb : MemLp (dbarAdj φ α) 2 (wMeas φ)) :
    ‖inner ℂ G (ha.toLp _)‖ ≤ ‖G‖ / Real.sqrt c * ‖hb.toLp _‖ := by
  set a := ha.toLp _
  set P := (closedForms φ).starProjection a
  have h0 : inner ℂ G (a - P) = 0 := Submodule.inner_right_of_mem_orthogonal hG
    (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_sub_right, sub_eq_zero] at h0
  have h1 : c * ‖P‖ ^ 2 ≤ ‖hb.toLp _‖ ^ 2 := norm_sq_starProjection_le hφ hφc hα.1 hα.2 ha hb
  have h2 : Real.sqrt c * ‖P‖ ≤ ‖hb.toLp _‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt hc.le]
  rw [h0, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc)]
  refine (mul_le_mul_of_nonneg_right (norm_inner_le_norm G P) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm ‖P‖]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- The weak solution of `∂̄v = g`, in `L²(e^{-φ} dV)`. -/
private theorem exists_weak_solution_wMeas {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hgm : AEStronglyMeasurable g volume)
    (hcl : ∀ i j, ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, (g z (EuclideanSpace.single j 1) * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        g z (EuclideanSpace.single i 1) *
          conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ v : EuclideanSpace ℂ ι → ℂ, MemLp v 2 (wMeas φ) ∧
      ∫ z, ‖v z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) ∧
      ∀ α : ι → EuclideanSpace ℂ ι → ℂ, (∀ j, ContDiff ℝ 2 (α j)) →
        (∀ j, HasCompactSupport (α j)) →
        ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
          ∫ z, (∑ j, g z (EuclideanSpace.single j 1) * conj (α j z)) * Real.exp (-φ z) := by
  have hφ' := hφ.continuous
  have := isLocallyFiniteMeasure_wMeas hφ'
  have hsum : ∀ z, ∑ j, ‖g z (EuclideanSpace.single j 1)‖ ^ 2 = ‖g z‖ ^ 2 := fun z ↦
    (norm_sq_eq_sum_norm_sq_apply_single _).symm
  have hgj := memLp_apply_single hφ' hgm hint
  set G := (memLp_formFun hgj).toLp _ with hG
  have hGN : G ∈ closedForms φ := (mem_closedForms_iff hφ' _).2
    fun i j χ hχ hχc ↦ weak_curl_contDiff_one (locallyIntegrable_of_wMeas hφ' (hgj j))
      (locallyIntegrable_of_wMeas hφ' (hgj i)) (hcl i j) (hχ.of_le one_le_two) hχc
  have ha : ∀ α ∈ testForms ι, MemLp (formFun α) 2 (wMeas φ) := fun α hα ↦
    memLp_formFun fun j ↦ (hα.1 j).continuous.memLp_of_hasCompactSupport (hα.2 j)
  set A : testForms ι →ₗ[ℂ] Lp ℂ 2 (wMeas φ) :=
    { toFun := fun α ↦ (memLp_dbarAdj hφ α.property).toLp _
      map_add' := fun α α' ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ dbarAdj_add α.property α'.property z)
      map_smul' := fun a α ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ dbarAdj_smul α.property a z) }
  set ℓ : testForms ι →ₗ[ℂ] ℂ :=
    { toFun := fun α ↦ inner ℂ G ((ha α α.property).toLp _)
      map_add' := fun α α' ↦ by
        rw [← inner_add_right, ← MemLp.toLp_add]
        rfl
      map_smul' := fun a α ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← inner_smul_right, ← MemLp.toLp_const_smul]
        rfl }
  have hbound : ∀ α : testForms ι, ‖ℓ α‖ ≤ ‖G‖ / Real.sqrt c * ‖A α‖ := fun α ↦
    norm_inner_le_of_mem_closedForms hφ hc hφc hGN α.property (ha α α.property)
      (memLp_dbarAdj hφ α.property)
  obtain ⟨v, hv, hvA⟩ := exists_inner_eq_of_norm_le A ℓ
    (div_nonneg (norm_nonneg G) (Real.sqrt_nonneg c)) hbound
  have hvL : MemLp v 2 (wMeas φ) := Lp.memLp v
  have hvv : hvL.toLp _ = v := Lp.toLp_coeFn v hvL
  refine ⟨v, hvL, ?_, fun α hα hαc ↦ ?_⟩
  · rw [← norm_sq_toLp_wMeas hφ' hvL, hvv]
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hc.le, div_eq_inv_mul, hG, norm_sq_toLp_wMeas hφ']
    simp only [formFun, EuclideanSpace.norm_sq_eq, hsum]
  · have hα' : α ∈ testForms ι := ⟨hα, hαc⟩
    have h : inner ℂ G ((ha α hα').toLp _) = inner ℂ v ((memLp_dbarAdj hφ hα').toLp _) :=
      hvA ⟨α, hα'⟩
    have h' := congrArg conj h
    rw [inner_conj_symm, inner_conj_symm] at h'
    conv_rhs at h' => rw [← hvv]
    rw [hG, inner_formFun hφ', inner_toLp_wMeas hφ'] at h'
    exact h'.symm

/-- **The weak `L²` solution of `∂̄v = g`.** Let `φ` be `C²` with Levi form at least `c ‖v‖²`,
`0 < c`, and `g` a measurable `(0,1)`-form on `ℂⁿ` with `∫ ‖g‖² e^{-φ} < ∞` which is `∂̄`-closed in
the sense of distributions (for a closed form of class `C¹` see
`IsDbarClosed.integral_mul_conjWirtingerDeriv_sub_eq_zero`). Then there is `v ∈ L²(e^{-φ})` with
`∫ |v|² e^{-φ} ≤ c⁻¹ ∫ ‖g‖² e^{-φ}` and `⟨v, dbarAdj φ α⟩ = ⟨g, α⟩` in `L²(e^{-φ})` for every
`(0,1)`-form `α` with compactly supported `C²` coefficients. -/
theorem exists_integral_mul_conj_dbarAdj_eq_of_const_le_leviForm {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hgm : AEStronglyMeasurable g volume)
    (hcl : ∀ i j, ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, (g z (EuclideanSpace.single j 1) * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        g z (EuclideanSpace.single i 1) *
          conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ v : EuclideanSpace ℂ ι → ℂ, AEStronglyMeasurable v volume ∧
      Integrable (fun z ↦ ‖v z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∫ z, ‖v z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) ∧
      ∀ α : ι → EuclideanSpace ℂ ι → ℂ, (∀ j, ContDiff ℝ 2 (α j)) →
        (∀ j, HasCompactSupport (α j)) →
        ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
          ∫ z, (∑ j, g z (EuclideanSpace.single j 1) * conj (α j z)) * Real.exp (-φ z) := by
  obtain ⟨v, hv, hbound, hsol⟩ := exists_weak_solution_wMeas hφ hc hφc hgm hcl hint
  have hvm : AEStronglyMeasurable v volume :=
    hv.aestronglyMeasurable.mono_ac (volume_ac_wMeas hφ.continuous)
  exact ⟨v, hvm, (memLp_two_wMeas_iff hφ.continuous hvm).1 hv, hbound, hsol⟩

end AnalysisToolkit
