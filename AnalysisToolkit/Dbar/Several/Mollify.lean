/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import AnalysisToolkit.Dbar.Several.BasicEstimate
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import all AnalysisToolkit.Dbar.Several.BasicEstimate
import all AnalysisToolkit.Dbar.Several.WeaklyHolomorphic

/-!
# The basic estimate for compactly supported weak forms, by mollification

The basic estimate of `AnalysisToolkit.Dbar.Several.BasicEstimate` holds for a compactly supported
form in `L²` whose adjoint and whose `∂̄`, in the sense of distributions, are in `L²`.

## Main results

* `AnalysisToolkit.mul_integral_norm_sq_le_of_hasCompactSupport`: this estimate.

The equation is mollified without the weight: one mollifies `-∑ ∂ⱼβⱼ = b - ∑ (∂ⱼφ) βⱼ`, whose
right hand side is in `L²`, so that no commutator estimate occurs.

**Provenance.** MR2217685, `Hormander/Mollify.lean` and part of `Hormander/Weighted.lean` (same
author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate Convolution

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L²(dV)` convergence of a sequence of functions. -/
private def TendstoL2 {E : Type*} [NormedAddCommGroup E] (f : ℕ → EuclideanSpace ℂ ι → E) (g :
    EuclideanSpace ℂ ι → E) : Prop :=
  Tendsto (fun k ↦ eLpNorm (f k - g) 2 volume) atTop (𝓝 0)

omit [DecidableEq ι] in
/-- Weighted `L²` norms converge along `L²` convergent sequences with a common compact support. -/
private theorem tendsto_integral_sq_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → EuclideanSpace ℂ ι → E} {g : EuclideanSpace ℂ ι → E} {K : Set (EuclideanSpace ℂ ι)}
      (hK : IsCompact K) {w : EuclideanSpace ℂ ι → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (hfs : ∀ k, ∀ z ∉ K, f k z = 0) (hgs : ∀ z ∉ K, g z = 0)
    (h : TendstoL2 f g) :
    Tendsto (fun k ↦ ∫ z, ‖f k z‖ ^ 2 * w z) atTop (𝓝 (∫ z, ‖g z‖ ^ 2 * w z)) := by
  set s : EuclideanSpace ℂ ι → ℝ := K.indicator fun z ↦ Real.sqrt (w z) with hs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.sqrt).continuousOn
  have hsm : AEStronglyMeasurable s volume :=
    (hw.sqrt).aestronglyMeasurable.indicator hK.measurableSet
  have hsC : ∀ z, ‖s z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ K
    · rw [hs, indicator_of_mem hz]; exact (hC z hz).trans (le_max_left _ _)
    · rw [hs, indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  have hsL : MemLp s ∞ volume := memLp_top_of_bound hsm _ (.of_forall hsC)
  have hmem : ∀ u : EuclideanSpace ℂ ι → E, MemLp u 2 volume → MemLp (fun z ↦ s z • u z) 2 volume :=
    fun u hu ↦ MemLp.smul hsL hu
  have hnorm : ∀ u : EuclideanSpace ℂ ι → E, (∀ z ∉ K, u z = 0) → ∀ hu : MemLp u 2 volume,
      ∫ z, ‖u z‖ ^ 2 * w z = ‖(hmem u hu).toLp _‖ ^ 2 := by
    intro u hus hu
    have h2 : ∫ z, ‖u z‖ ^ 2 * w z = ∫ z, ‖s z • u z‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ K
      · dsimp only
        rw [hs, indicator_of_mem hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hw0 z), mul_comm]
      · simp [hus z hz]
    rw [h2, MemLp.norm_toLp_sq]
  have hlim : Tendsto (fun k ↦ (hmem _ (hf k)).toLp _) atTop (𝓝 ((hmem g hg).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hb : Tendsto (fun k ↦ ENNReal.ofReal (max C 0) * eLpNorm (f k - g) 2 volume) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
      fun k ↦ ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hmem _ (hf k)).sub (hmem g hg)).aestronglyMeasurable (.of_forall fun z ↦ ?_) 2
    simp only [Pi.sub_apply, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hsC z) (norm_nonneg _)
  rw [hnorm g hgs hg]
  simp only [fun k ↦ hnorm (f k) (hfs k) (hf k)]
  exact hlim.norm.pow 2

omit [DecidableEq ι] in
/-- `L²` convergence is additive. -/
private theorem TendstoL2.add {f₁ f₂ : ℕ → EuclideanSpace ℂ ι → ℂ} {g₁ g₂ : EuclideanSpace ℂ ι → ℂ}
    (h₁ : TendstoL2 f₁ g₁)
    (h₂ : TendstoL2 f₂ g₂) : TendstoL2 (fun k z ↦ f₁ k z + f₂ k z) fun z ↦ g₁ z + g₂ z := by
  have h := Filter.Tendsto.add h₁ h₂
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ ?_
  have he : ((fun z ↦ f₁ k z + f₂ k z) - fun z ↦ g₁ z + g₂ z) = (f₁ k - g₁) + (f₂ k - g₂) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [he]
  exact eLpNorm_add_le one_le_two

omit [DecidableEq ι] in
/-- `L²` convergence passes to finite sums. -/
private theorem TendstoL2.sum {κ : Type*} (s : Finset κ) {f : κ → ℕ → EuclideanSpace ℂ ι → ℂ}
    {g : κ → EuclideanSpace ℂ ι → ℂ}
    (h : ∀ i, TendstoL2 (f i) (g i)) :
    TendstoL2 (fun k z ↦ ∑ i ∈ s, f i k z) fun z ↦ ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (_ : ℕ) : ((fun _ : EuclideanSpace ℂ ι ↦ (0 : ℂ)) - fun _ ↦ 0) = 0 := sub_self _
    simp only [Finset.sum_empty]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [h k, eLpNorm_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

omit [DecidableEq ι] in
/-- Multiplication by a continuous function of functions supported in a compact set. -/
private theorem memLp_continuous_mul {a u : EuclideanSpace ℂ ι → ℂ} {K : Set (EuclideanSpace ℂ ι)}
    (hK : IsCompact K)
    (ha : Continuous a) (hu : MemLp u 2 volume) (hus : ∀ z ∉ K, u z = 0) :
    MemLp (fun z ↦ a z * u z) 2 volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine hu.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  · simp [hus z hz]

omit [DecidableEq ι] in
/-- `L²` convergence with a common compact support is preserved by a continuous factor. -/
private theorem TendstoL2.continuous_mul {a g : EuclideanSpace ℂ ι → ℂ} {f : ℕ → EuclideanSpace ℂ ι
    → ℂ} {K : Set (EuclideanSpace ℂ ι)}
    (hK : IsCompact K) (ha : Continuous a) (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (hfs : ∀ k, ∀ z ∉ K, f k z = 0) (hgs : ∀ z ∉ K, g z = 0)
    (h : TendstoL2 f g) : TendstoL2 (fun k z ↦ a z * f k z) fun z ↦ a z * g z := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hb : Tendsto (fun k ↦ ENNReal.ofReal C * eLpNorm (f k - g) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
    fun k ↦ ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((memLp_continuous_mul hK ha (hf k) (hfs k)).sub
    (memLp_continuous_mul hK ha hg hgs)).aestronglyMeasurable (.of_forall fun z ↦ ?_) 2
  simp only [Pi.sub_apply, ← mul_sub, norm_mul]
  by_cases hz : z ∈ K
  · exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  · simp [hfs k z hz, hgs z hz]

omit [DecidableEq ι] in
/-- A compactly supported `L²` function is square integrable for any continuous weight. -/
private theorem integrable_sq_mul_weight {u : EuclideanSpace ℂ ι → ℂ} {K : Set (EuclideanSpace ℂ ι)}
    (hK : IsCompact K)
    {w : EuclideanSpace ℂ ι → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hu : MemLp u 2 volume)
    (hus : ∀ z ∉ K, u z = 0) : Integrable fun z ↦ ‖u z‖ ^ 2 * w z := by
  have h := memLp_continuous_mul hK
    (show Continuous fun z ↦ (Real.sqrt (w z) : ℂ) by fun_prop) hu hus
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable] at h
  refine h.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hw0 z), mul_comm]

omit [DecidableEq ι] in
/-- Weighted norms of finite families converge along `L²` convergent sequences. -/
private theorem tendsto_integral_sum_sq_weight {κ : Type*} [Fintype κ] {u : κ → ℕ → EuclideanSpace ℂ
    ι → ℂ}
    {g : κ → EuclideanSpace ℂ ι → ℂ} {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K)
      {w : EuclideanSpace ℂ ι → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) (hu : ∀ i k, MemLp (u i k) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hus : ∀ i k, ∀ z ∉ K, u i k z = 0) (hgs : ∀ i, ∀ z ∉ K, g i z = 0)
    (h : ∀ i, TendstoL2 (u i) (g i)) :
    Tendsto (fun k ↦ ∫ z, (∑ i, ‖u i k z‖ ^ 2) * w z) atTop
      (𝓝 (∫ z, (∑ i, ‖g i z‖ ^ 2) * w z)) := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_sq_mul_weight hK hw hw0 (hg i) (hgs i)]
  simp only [fun k ↦ integral_finsetSum Finset.univ fun i _ ↦
    integrable_sq_mul_weight hK hw hw0 (hu i k) (hus i k)]
  exact tendsto_finsetSum _ fun i _ ↦
    tendsto_integral_sq_weight hK hw hw0 (hu i) (hg i) (hus i) (hgs i) (h i)

/-- Mollifiers with radius `1 / (k + 1)`. -/
private def molBump (ι : Type*) [Fintype ι] (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℂ ι) :=
  ⟨1 / (k + 2), 1 / (k + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> first | positivity | linarith⟩

/-- The mollification of `f`. -/
private def mol (k : ℕ) (f : EuclideanSpace ℂ ι → ℂ) : EuclideanSpace ℂ ι → ℂ :=
  (molBump ι k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The test function `t ↦ ρₖ (x - t)`. -/
private def molTest (k : ℕ) (x t : EuclideanSpace ℂ ι) : ℂ := ((molBump ι k).normed volume (x - t) :
    ℝ)

omit [DecidableEq ι] in
/-- The test function `molTest` is smooth. -/
private theorem contDiff_molTest (k : ℕ) (x : EuclideanSpace ℂ ι) : ContDiff ℝ ∞ (molTest k x) :=
  ofRealCLM.contDiff.comp ((molBump ι k).contDiff_normed.comp (contDiff_const.sub contDiff_id))

omit [DecidableEq ι] in
/-- The test function `molTest` has compact support. -/
private theorem hasCompactSupport_molTest (k : ℕ) (x : EuclideanSpace ℂ ι) : HasCompactSupport
    (molTest k x) := by
  refine ((molBump ι k).hasCompactSupport_normed.comp_homeomorph
    (Homeomorph.subLeft x)).comp_left ofReal_zero

omit [DecidableEq ι] in
/-- The mollification as an integral against `molTest`. -/
private theorem mol_apply (k : ℕ) (f : EuclideanSpace ℂ ι → ℂ) (x : EuclideanSpace ℂ ι) :
    mol k f x = ∫ t, molTest k x t * f t := by
  rw [mol, convolution_lsmul_swap]
  simp [molTest, Complex.real_smul]

omit [DecidableEq ι] in
/-- The mollification of a locally integrable function is smooth. -/
private theorem contDiff_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} (hf : LocallyIntegrable f volume)
    :
    ContDiff ℝ ∞ (mol k f) :=
  (molBump ι k).hasCompactSupport_normed.contDiff_convolution_left _
    (molBump ι k).contDiff_normed hf

omit [DecidableEq ι] in
/-- If `f` vanishes outside the ball of radius `R`, its mollifications vanish outside `R + 1`. -/
private theorem mol_eq_zero (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} {R : ℝ} (hf : ∀ z, R < ‖z‖ → f z =
    0) {x : EuclideanSpace ℂ ι}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℂ ι) (R + 1)) : mol k f x = 0 := by
  rw [mol_apply]
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  by_cases ht : R < ‖t‖
  · simp [hf t ht]
  have h1 : (molBump ι k).rOut ≤ 1 := by
    change 1 / ((k : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have h2 : x - t ∉ Function.support ((molBump ι k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    rw [mem_closedBall_zero_iff, not_le] at hx
    have := norm_sub_norm_le x t
    linarith [not_lt.1 ht]
  simp [molTest, Function.notMem_support.1 h2]

omit [DecidableEq ι] in
/-- The mollification of a compactly supported `L²` function is in `L²`. -/
private theorem memLp_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) :
    MemLp (mol k f) 2 volume :=
  (contDiff_mol k (hf.locallyIntegrable one_le_two)).continuous.memLp_of_hasCompactSupport
    ((molBump ι k).hasCompactSupport_normed.convolution _ hc)

omit [DecidableEq ι] in
/-- The mollifications of an `L²` function converge to it in `L²`. -/
private theorem tendstoL2_mol {f : EuclideanSpace ℂ ι → ℂ} (hf : MemLp f 2 volume) :
    TendstoL2 (fun k ↦ mol k f) f :=
  tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
    (phi := molBump ι) tendsto_one_div_add_atTop_nhds_zero_nat hf

omit [DecidableEq ι] in
/-- The derivative of the mollification, with the derivative on the test function. -/
private theorem fderiv_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} (hf : LocallyIntegrable f volume)
    (x w : EuclideanSpace ℂ ι) :
    fderiv ℝ (mol k f) x w = -∫ t, fderiv ℝ (molTest k x) t w * f t := by
  set ρ := (molBump ι k).normed volume with hρ
  have hρs : ContDiff ℝ 1 ρ := (molBump ι k).contDiff_normed
  have hρc : HasCompactSupport ρ := (molBump ι k).hasCompactSupport_normed
  have h := hρc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρs hf x
  rw [mol, ← hρ, h.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  swap
  · have := (hρc.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (EuclideanSpace ℂ ι))
      (hρs.continuous_fderiv one_ne_zero) hf x
    exact this.integrable_swap
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hd : HasFDerivAt (molTest k x)
      (ofRealCLM.comp ((fderiv ℝ ρ (x - t)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))))
        t :=
    ofRealCLM.hasFDerivAt.comp t ((hρs.differentiable one_ne_zero _).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_sub x))
  simp [hd.fderiv, Complex.real_smul]

omit [DecidableEq ι] in
/-- Integrability of the integrand in `fderiv_mol`. -/
private theorem integrable_fderiv_molTest_mul (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ}
    (hf : LocallyIntegrable f volume)
    (x w : EuclideanSpace ℂ ι) : Integrable fun t ↦ fderiv ℝ (molTest k x) t w * f t := by
  have h := contDiff_molTest (ι := ι) k x
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((hasCompactSupport_molTest k x).fderiv_apply ℝ w)

omit [DecidableEq ι] in
/-- `∂` of the mollification, with the derivative on the test function. -/
private theorem wirtingerDeriv_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} (hf : LocallyIntegrable f
    volume)
    (x w : EuclideanSpace ℂ ι) :
    wirtingerDeriv (mol k f) x w = -∫ t, wirtingerDeriv (molTest k x) t w * f t := by
  have h1 := integrable_fderiv_molTest_mul k hf x w
  have h2 := (integrable_fderiv_molTest_mul k hf x (I • w)).const_mul I
  have he : ∀ t, wirtingerDeriv (molTest k x) t w * f t = (2 : ℂ)⁻¹ *
      (fderiv ℝ (molTest k x) t w * f t - I * (fderiv ℝ (molTest k x) t (I • w) * f t)) := by
    intro t; rw [wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]; ring
  simp only [he]
  rw [integral_const_mul, integral_sub h1 h2, integral_const_mul, wirtingerDeriv_apply,
    fderiv_mol k hf, fderiv_mol k hf, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- `∂̄` of the mollification, with the derivative on the test function. -/
private theorem conjWirtingerDeriv_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} (hf : LocallyIntegrable
    f volume)
    (x w : EuclideanSpace ℂ ι) :
    conjWirtingerDeriv (mol k f) x w = -∫ t, conjWirtingerDeriv (molTest k x) t w * f t := by
  have h1 := integrable_fderiv_molTest_mul k hf x w
  have h2 := (integrable_fderiv_molTest_mul k hf x (I • w)).const_mul I
  have he : ∀ t, conjWirtingerDeriv (molTest k x) t w * f t = (2 : ℂ)⁻¹ *
      (fderiv ℝ (molTest k x) t w * f t + I * (fderiv ℝ (molTest k x) t (I • w) * f t)) := by
    intro t; rw [conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]; ring
  simp only [he]
  rw [integral_const_mul, integral_add h1 h2, integral_const_mul, conjWirtingerDeriv_apply,
    fderiv_mol k hf, fderiv_mol k hf, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The derivative `∂_w φ` of a smooth real function is continuous. -/
private theorem continuous_wirtingerDeriv_ofReal {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (w : EuclideanSpace ℂ ι) :
    Continuous fun z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z w :=
  (contDiff_infty.1 (ofRealCLM.contDiff.comp hφ) 1).continuous_wirtingerDeriv_apply w

/-- The adjoint of a mollified form. -/
private theorem dbarAdj_mol (k : ℕ) {φ : EuclideanSpace ℂ ι → ℝ} {β : ι → EuclideanSpace ℂ ι → ℂ}
    {b : EuclideanSpace ℂ ι → ℂ}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hδ : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z =
        ∫ z, v z * (b z - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
          β j z))
    (z : EuclideanSpace ℂ ι) :
    dbarAdj φ (fun j ↦ mol k (β j)) z =
      mol k (fun y ↦ b y - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (EuclideanSpace.single j 1) *
        β j y) z +
        ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * mol k (β j) z :=
          by
  have hint : ∀ j, Integrable fun t ↦ wirtingerDeriv (molTest k z) t (EuclideanSpace.single j 1) *
    β j t := by
    intro j
    have h := contDiff_infty.1 (contDiff_molTest (ι := ι) k z) 1
    simpa only [smul_eq_mul] using (hβ j).integrable_smul_left_of_hasCompactSupport
      (h.continuous_wirtingerDeriv_apply (EuclideanSpace.single j 1))
      (hasCompactSupport_wirtingerDeriv_apply (hasCompactSupport_molTest k z) _)
  have hsum : mol k (fun y ↦ b y - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) y
    (EuclideanSpace.single j 1) *
      β j y) z = -∑ j, wirtingerDeriv (mol k (β j)) z (EuclideanSpace.single j 1) := by
    simp only [wirtingerDeriv_mol k (hβ _), Finset.sum_neg_distrib, neg_neg]
    rw [mol_apply, ← integral_finsetSum _ fun j _ ↦ hint j,
      hδ _ (contDiff_molTest k z) (hasCompactSupport_molTest k z)]
  rw [hsum, dbarAdj, Finset.sum_sub_distrib]
  ring

/-- The `∂̄` of a mollified form. -/
private theorem conjWirtingerDeriv_mol_sub (k : ℕ) {β : ι → EuclideanSpace ℂ ι → ℂ}
    {θ : EuclideanSpace ℂ ι → ℂ} {i j : ι}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hcurl : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, (β j z * conjWirtingerDeriv v z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv v z (EuclideanSpace.single j 1)) = -∫ z, v z * θ z)
    (z : EuclideanSpace ℂ ι) :
    conjWirtingerDeriv (mol k (β j)) z (EuclideanSpace.single i 1) -
      conjWirtingerDeriv (mol k (β i)) z (EuclideanSpace.single j 1) = mol k θ z := by
  have hint : ∀ (i j : ι), Integrable fun t ↦
      conjWirtingerDeriv (molTest k z) t (EuclideanSpace.single i 1) * β j t := by
    intro i j
    have h1 := integrable_fderiv_molTest_mul k (hβ j) z (EuclideanSpace.single i 1)
    have h2 := (integrable_fderiv_molTest_mul k (hβ j) z (I • (EuclideanSpace.single i
      1))).const_mul I
    refine ((h1.add h2).const_mul (2 : ℂ)⁻¹).congr (.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, conjWirtingerDeriv_apply, smul_eq_mul]
    ring
  have h := hcurl _ (contDiff_molTest k z) (hasCompactSupport_molTest k z)
  simp only [mul_comm (β _ _)] at h
  rw [integral_sub (hint i j) (hint j i), ← mol_apply] at h
  simp only [conjWirtingerDeriv_mol k (hβ _)]
  linear_combination -h

omit [DecidableEq ι] in
/-- A ball containing the supports of the data of `mul_integral_le_of_hasCompactSupport`. -/
private theorem exists_radius {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    {θ : ι → ι → EuclideanSpace ℂ ι → ℂ} (hβc : ∀ j, HasCompactSupport (β j))
    (hbc : HasCompactSupport b) (hθc : ∀ i j, HasCompactSupport (θ i j)) :
    ∃ R : ℝ, ∀ z : EuclideanSpace ℂ ι, R < ‖z‖ → (∀ j, β j z = 0) ∧ b z = 0 ∧ ∀ i j, θ i j z = 0 :=
      by
  have hK : IsCompact ((⋃ j, tsupport (β j)) ∪ tsupport b ∪ ⋃ i, ⋃ j, tsupport (θ i j)) :=
    ((isCompact_iUnion fun j ↦ hβc j).union hbc).union
      (isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ hθc i j)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R, fun z hz ↦ ?_⟩
  have h : z ∉ (⋃ j, tsupport (β j)) ∪ tsupport b ∪ ⋃ i, ⋃ j, tsupport (θ i j) :=
    fun h ↦ (hR z h).not_gt hz
  simp only [mem_union, mem_iUnion, not_or, not_exists] at h
  exact ⟨fun j ↦ image_eq_zero_of_notMem_tsupport (h.1.1 j),
    image_eq_zero_of_notMem_tsupport h.1.2, fun i j ↦ image_eq_zero_of_notMem_tsupport (h.2 i j)⟩

/-- **The basic estimate for compactly supported weak forms.** Let the Levi form of `φ` be at least
`c ‖v‖²`, and `β` a `(0,1)`-form with compactly supported coefficients in `L²`, such that, in the
sense of distributions, `-∑ⱼ ∂ⱼβⱼ = b - ∑ⱼ (∂ⱼφ) βⱼ` and `∂̄ᵢβⱼ - ∂̄ⱼβᵢ = θᵢⱼ`, with `b` and `θᵢⱼ`
compactly supported in `L²`. Then `c ∫ |β|² e^{-φ} ≤ ∫ |b|² e^{-φ} + ½ ∫ ∑ᵢⱼ |θᵢⱼ|² e^{-φ}`. -/
theorem mul_integral_norm_sq_le_of_hasCompactSupport {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ}
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re) {β : ι → EuclideanSpace ℂ ι → ℂ}
      {b : EuclideanSpace ℂ ι → ℂ}
    {θ : ι → ι → EuclideanSpace ℂ ι → ℂ} (hβ : ∀ j, MemLp (β j) 2 volume)
    (hβc : ∀ j, HasCompactSupport (β j)) (hb : MemLp b 2 volume) (hbc : HasCompactSupport b)
    (hθ : ∀ i j, MemLp (θ i j) 2 volume) (hθc : ∀ i j, HasCompactSupport (θ i j))
    (hδ : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z =
        ∫ z, v z * (b z - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
          β j z))
    (hcurl : ∀ i j, ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, (β j z * conjWirtingerDeriv v z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv v z (EuclideanSpace.single j 1)) = -∫ z, v z * θ i j z) :
    c * ∫ z, (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖b z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖θ i j z‖ ^ 2) * Real.exp (-φ z)) / 2 := by
  obtain ⟨R, hR⟩ := exists_radius hβc hbc hθc
  set K : Set (EuclideanSpace ℂ ι) := closedBall 0 (R + 1) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hout : ∀ z ∉ K, R < ‖z‖ := fun z hz ↦ by
    rw [hKdef, mem_closedBall_zero_iff, not_le] at hz; linarith
  set φ' : ι → EuclideanSpace ℂ ι → ℂ := fun j z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z
    (EuclideanSpace.single j 1)
  have hφ' : ∀ j, Continuous (φ' j) := fun j ↦ continuous_wirtingerDeriv_ofReal hφ _
  set r : EuclideanSpace ℂ ι → ℂ := fun z ↦ b z - ∑ j, φ' j z * β j z with hr
  have hβs : ∀ j, ∀ z ∉ K, β j z = 0 := fun j z hz ↦ (hR z (hout z hz)).1 j
  have hφβ : ∀ j, MemLp (fun z ↦ φ' j z * β j z) 2 volume := fun j ↦
    memLp_continuous_mul hK (hφ' j) (hβ j) (hβs j)
  have hrL : MemLp r 2 volume := hb.sub (memLp_finsetSum _ fun j _ ↦ hφβ j)
  have hrs : ∀ z, R < ‖z‖ → r z = 0 := fun z hz ↦ by
    simp [hr, (hR z hz).1, (hR z hz).2.1]
  have hrc : HasCompactSupport r :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ by
      rw [mem_closedBall_zero_iff]; exact not_lt.1 fun h ↦ hz (hrs z h)
  have hβl : ∀ j, LocallyIntegrable (β j) volume := fun j ↦ (hβ j).locallyIntegrable one_le_two
  set α : ℕ → ι → EuclideanSpace ℂ ι → ℂ := fun k j ↦ mol k (β j)
  have hαs : ∀ k j, ContDiff ℝ ∞ (α k j) := fun k j ↦ contDiff_mol k (hβl j)
  have hαc : ∀ k j, HasCompactSupport (α k j) := fun k j ↦
    (molBump ι k).hasCompactSupport_normed.convolution _ (hβc j)
  have hαL : ∀ k j, MemLp (α k j) 2 volume := fun k j ↦ memLp_mol k (hβ j) (hβc j)
  have hαK : ∀ k j, ∀ z ∉ K, α k j z = 0 := fun k j z hz ↦
    mol_eq_zero k (fun t ht ↦ (hR t ht).1 j) hz
  have hadj : ∀ k z, dbarAdj φ (α k) z = mol k r z + ∑ j, φ' j z * α k j z :=
    fun k z ↦ dbarAdj_mol k hβl hδ z
  have hcu : ∀ k i j z, conjWirtingerDeriv (α k j) z (EuclideanSpace.single i 1) -
      conjWirtingerDeriv (α k i) z (EuclideanSpace.single j 1) = mol k (θ i j) z :=
    fun k i j z ↦ conjWirtingerDeriv_mol_sub k hβl (hcurl i j) z
  have hbasic : ∀ k, c * ∫ z, (∑ j, ‖α k j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖mol k r z + ∑ j, φ' j z * α k j z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖mol k (θ i j) z‖ ^ 2) * Real.exp (-φ z)) / 2 := by
    intro k
    have h := mul_integral_norm_sq_le_integral_norm_sq_dbarAdj hφ hc (hαs k) (hαc k)
    simpa only [hadj, hcu] using h
  have hw : Continuous fun z ↦ Real.exp (-φ z) := by
    have := hφ.continuous; fun_prop
  have hw0 : ∀ z, 0 ≤ Real.exp (-φ z) := fun z ↦ (Real.exp_pos _).le
  -- limits
  have hsq : ∀ (u : ℕ → EuclideanSpace ℂ ι → ℂ) (g : EuclideanSpace ℂ ι → ℂ),
    (∀ k, MemLp (u k) 2 volume) →
      MemLp g 2 volume → (∀ k, ∀ z ∉ K, u k z = 0) → (∀ z ∉ K, g z = 0) → TendstoL2 u g →
      Tendsto (fun k ↦ ∫ z, ‖u k z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z))) := fun u g hu hg hus hgs h ↦
    tendsto_integral_sq_weight hK hw hw0 hu hg hus hgs h
  have hsumlim : ∀ (κ : Type _) [Fintype κ] (u : κ → ℕ → EuclideanSpace ℂ ι → ℂ) (g : κ →
    EuclideanSpace ℂ ι → ℂ),
      (∀ i k, MemLp (u i k) 2 volume) → (∀ i, MemLp (g i) 2 volume) →
      (∀ i k, ∀ z ∉ K, u i k z = 0) → (∀ i, ∀ z ∉ K, g i z = 0) →
      (∀ i, TendstoL2 (u i) (g i)) →
      Tendsto (fun k ↦ ∫ z, (∑ i, ‖u i k z‖ ^ 2) * Real.exp (-φ z)) atTop
        (𝓝 (∫ z, (∑ i, ‖g i z‖ ^ 2) * Real.exp (-φ z))) :=
    fun _ _ u g hu hg hus hgs h ↦
      tendsto_integral_sum_sq_weight hK hw hw0 hu hg hus hgs h
  have hlim₁ := hsumlim (ι) (fun j k ↦ α k j) β (fun j k ↦ hαL k j) hβ
    (fun j k ↦ hαK k j) hβs fun j ↦ tendstoL2_mol (hβ j)
  have hθs : ∀ p : ι × ι, ∀ z ∉ K, θ p.1 p.2 z = 0 := fun p z hz ↦
    (hR z (hout z hz)).2.2 _ _
  have hlim₃ := hsumlim (ι × ι) (fun p k ↦ mol k (θ p.1 p.2)) (fun p ↦ θ p.1 p.2)
    (fun p k ↦ memLp_mol k (hθ _ _) (hθc _ _)) (fun p ↦ hθ _ _)
    (fun p k z hz ↦ mol_eq_zero k (fun t ht ↦ (hR t ht).2.2 _ _) hz) hθs
    fun p ↦ tendstoL2_mol (hθ _ _)
  simp only [Fintype.sum_prod_type] at hlim₃
  have hmrK : ∀ k, ∀ z ∉ K, mol k r z = 0 := fun k z hz ↦ mol_eq_zero k hrs hz
  have hmr : ∀ k, MemLp (mol k r) 2 volume := fun k ↦ memLp_mol k hrL hrc
  have hφα : ∀ j k, MemLp (fun z ↦ φ' j z * α k j z) 2 volume := fun j k ↦
    memLp_continuous_mul hK (hφ' j) (hαL k j) (hαK k j)
  have hlimb : TendstoL2 (fun k z ↦ mol k r z + ∑ j, φ' j z * α k j z) b := by
    have h := (tendstoL2_mol hrL).add
      (TendstoL2.sum Finset.univ fun j ↦ (tendstoL2_mol (hβ j)).continuous_mul hK
        (hφ' j) (fun k ↦ hαL k j) (hβ j) (fun k ↦ hαK k j) (hβs j))
    have he : (fun z ↦ r z + ∑ j, φ' j z * β j z) = b := by
      ext z; simp [hr]
    rwa [he] at h
  have hlim₂ := hsq _ b (fun k ↦ (hmr k).add (memLp_finsetSum _ fun j _ ↦ hφα j k)) hb
    (fun k z hz ↦ by simp [hmrK k z hz, hαK k _ z hz])
    (fun z hz ↦ (hR z (hout z hz)).2.1) hlimb
  exact le_of_tendsto_of_tendsto' (hlim₁.const_mul c) (hlim₂.add (hlim₃.div_const 2)) hbasic

end AnalysisToolkit
