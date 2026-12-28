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

* `AnalysisToolkit.integral_sum_conjWirtingerDeriv_mul_eq_of_forall_contDiff`: a weak `∂̄`
  equation that holds against smooth test functions holds against `C¹` ones.

The basic estimate for compactly supported weak forms is private: it is a step of the proof of
`AnalysisToolkit.mul_integral_norm_sq_le_integral_norm_sq_of_weak_dbarAdj`, and the following
modules of this folder read the private lemmas of this one with `import all`, as this one reads
those of `BasicEstimate` and `WeaklyHolomorphic`.

The equation is mollified without the weight: one mollifies `-∑ ∂ⱼβⱼ = b - ∑ (∂ⱼφ) βⱼ`, whose
right hand side is in `L²`, so that no commutator estimate occurs.

**Provenance.** MR2217685, `Hormander/Mollify.lean` and part of `Hormander/Weighted.lean` (same
author, Apache-2.0).
-/

public noncomputable section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate Convolution

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

/-- Mollifiers with radius `1 / (k + 1)`. -/
private def molBump (ι : Type*) (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℂ ι) :=
  ⟨1 / (k + 2), 1 / (k + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> first | positivity | linarith⟩

/-- The mollification of `f`. -/
private def mol (k : ℕ) (f : EuclideanSpace ℂ ι → ℂ) : EuclideanSpace ℂ ι → ℂ :=
  (molBump ι k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The test function `t ↦ ρₖ (x - t)`. -/
private def molTest (k : ℕ) (x t : EuclideanSpace ℂ ι) : ℂ :=
  ((molBump ι k).normed volume (x - t) : ℝ)

/-- The test function `molTest` is smooth. -/
private theorem contDiff_molTest (k : ℕ) (x : EuclideanSpace ℂ ι) : ContDiff ℝ 2 (molTest k x) :=
  ofRealCLM.contDiff.comp ((molBump ι k).contDiff_normed.comp (contDiff_const.sub contDiff_id))

/-- The test function `molTest` has compact support. -/
private theorem hasCompactSupport_molTest (k : ℕ) (x : EuclideanSpace ℂ ι) :
    HasCompactSupport (molTest k x) := by
  refine ((molBump ι k).hasCompactSupport_normed.comp_homeomorph
    (Homeomorph.subLeft x)).comp_left ofReal_zero

/-- The mollification as an integral against `molTest`. -/
private theorem mol_apply (k : ℕ) (f : EuclideanSpace ℂ ι → ℂ) (x : EuclideanSpace ℂ ι) :
    mol k f x = ∫ t, molTest k x t * f t := by
  rw [mol, convolution_lsmul_swap]
  simp [molTest, Complex.real_smul]

/-- The mollification of a locally integrable function is smooth. -/
private theorem contDiff_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mol k f) :=
  (molBump ι k).hasCompactSupport_normed.contDiff_convolution_left _
    (molBump ι k).contDiff_normed hf

/-- If `f` vanishes outside the ball of radius `R`, its mollifications vanish outside `R + 1`. -/
private theorem mol_eq_zero (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} {R : ℝ}
    (hf : ∀ z, R < ‖z‖ → f z = 0) {x : EuclideanSpace ℂ ι}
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

/-- The mollification of a compactly supported `L²` function is in `L²`. -/
private theorem memLp_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ} (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) : MemLp (mol k f) 2 volume :=
  (contDiff_mol k (hf.locallyIntegrable one_le_two)).continuous.memLp_of_hasCompactSupport
    ((molBump ι k).hasCompactSupport_normed.convolution _ hc)

/-- The mollifications of an `L²` function converge to it in `L²`. -/
private theorem tendstoL2_mol {f : EuclideanSpace ℂ ι → ℂ} (hf : MemLp f 2 volume) :
    TendstoL2 (fun k ↦ mol k f) f :=
  tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
    (phi := molBump ι) tendsto_one_div_add_atTop_nhds_zero_nat hf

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
      (ofRealCLM.comp ((fderiv ℝ ρ (x - t)).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)))) t :=
    ofRealCLM.hasFDerivAt.comp t ((hρs.differentiable one_ne_zero _).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_sub x))
  simp [hd.fderiv, Complex.real_smul]

/-- Integrability of the integrand in `fderiv_mol`. -/
private theorem integrable_fderiv_molTest_mul (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ}
    (hf : LocallyIntegrable f volume) (x w : EuclideanSpace ℂ ι) :
    Integrable fun t ↦ fderiv ℝ (molTest k x) t w * f t := by
  have h := contDiff_molTest (ι := ι) k x
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((hasCompactSupport_molTest k x).fderiv_apply ℝ w)

/-- `∂` of the mollification, with the derivative on the test function. -/
private theorem wirtingerDeriv_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ}
    (hf : LocallyIntegrable f volume) (x w : EuclideanSpace ℂ ι) :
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

/-- `∂̄` of the mollification, with the derivative on the test function. -/
private theorem conjWirtingerDeriv_mol (k : ℕ) {f : EuclideanSpace ℂ ι → ℂ}
    (hf : LocallyIntegrable f volume) (x w : EuclideanSpace ℂ ι) :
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

/-- The derivative `∂_w φ` of a smooth real function is continuous. -/
private theorem continuous_wirtingerDeriv_ofReal {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    (w : EuclideanSpace ℂ ι) :
    Continuous fun z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z w :=
  ((ofRealCLM.contDiff.comp hφ).of_le one_le_two).continuous_wirtingerDeriv_apply w

/-- Mollification of `r + ∑ aⱼβⱼ`, with the factors `aⱼ` left outside, converges in `L²`. -/
private theorem tendstoL2_mol_add_sum {κ : Type*} [Fintype κ] {K : Set (EuclideanSpace ℂ ι)}
    (hK : IsCompact K) {r : EuclideanSpace ℂ ι → ℂ} (hr : MemLp r 2 volume)
    {a β : κ → EuclideanSpace ℂ ι → ℂ} (ha : ∀ j, Continuous (a j))
    (hβ : ∀ j, MemLp (β j) 2 volume) (hβc : ∀ j, HasCompactSupport (β j))
    (hβs : ∀ j, ∀ z ∉ K, β j z = 0) (hαs : ∀ (k : ℕ) j, ∀ z ∉ K, mol k (β j) z = 0) :
    TendstoL2 (fun k z ↦ mol k r z + ∑ j, a j z * mol k (β j) z)
      fun z ↦ r z + ∑ j, a j z * β j z :=
  (tendstoL2_mol hr).add <| TendstoL2.sum Finset.univ fun j ↦
    (tendstoL2_mol (hβ j)).continuous_mul hK (ha j) (fun k ↦ memLp_mol k (hβ j) (hβc j)) (hβ j)
      (fun k ↦ hαs k j) (hβs j)

/-- A ball containing the supports of the data of `mul_integral_norm_sq_le_of_hasCompactSupport`. -/
private theorem exists_radius {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    {θ : ι → ι → EuclideanSpace ℂ ι → ℂ} (hβc : ∀ j, HasCompactSupport (β j))
    (hbc : HasCompactSupport b) (hθc : ∀ i j, HasCompactSupport (θ i j)) :
    ∃ R : ℝ, ∀ z : EuclideanSpace ℂ ι, R < ‖z‖ →
      (∀ j, β j z = 0) ∧ b z = 0 ∧ ∀ i j, θ i j z = 0 := by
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

section

variable [DecidableEq ι]

/-- The adjoint of a mollified form. -/
private theorem dbarAdj_mol (k : ℕ) {φ : EuclideanSpace ℂ ι → ℝ}
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hδ : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z =
        ∫ z, v z * (b z - ∑ j,
          wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z))
    (z : EuclideanSpace ℂ ι) :
    dbarAdj φ (fun j ↦ mol k (β j)) z =
      mol k (fun y ↦ b y - ∑ j,
        wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (EuclideanSpace.single j 1) * β j y) z +
        ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
          mol k (β j) z := by
  have hint (j : ι) : Integrable fun t ↦
      wirtingerDeriv (molTest k z) t (EuclideanSpace.single j 1) * β j t := by
    have h := (contDiff_molTest (ι := ι) k z).of_le one_le_two
    simpa only [smul_eq_mul] using (hβ j).integrable_smul_left_of_hasCompactSupport
      (h.continuous_wirtingerDeriv_apply (EuclideanSpace.single j 1))
      (hasCompactSupport_wirtingerDeriv_apply (hasCompactSupport_molTest k z) _)
  have hsum : mol k (fun y ↦ b y - ∑ j,
        wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (EuclideanSpace.single j 1) * β j y) z =
      -∑ j, wirtingerDeriv (mol k (β j)) z (EuclideanSpace.single j 1) := by
    simp only [wirtingerDeriv_mol k (hβ _), Finset.sum_neg_distrib, neg_neg]
    rw [mol_apply, ← integral_finsetSum _ fun j _ ↦ hint j,
      hδ _ (contDiff_molTest k z) (hasCompactSupport_molTest k z)]
  rw [hsum, dbarAdj, Finset.sum_sub_distrib]
  ring

/-- The `∂̄` of a mollified form. -/
private theorem conjWirtingerDeriv_mol_sub (k : ℕ) {β : ι → EuclideanSpace ℂ ι → ℂ}
    {θ : EuclideanSpace ℂ ι → ℂ} {i j : ι}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hcurl : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      ∫ z, (β j z * conjWirtingerDeriv v z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv v z (EuclideanSpace.single j 1)) = -∫ z, v z * θ z)
    (z : EuclideanSpace ℂ ι) :
    conjWirtingerDeriv (mol k (β j)) z (EuclideanSpace.single i 1) -
      conjWirtingerDeriv (mol k (β i)) z (EuclideanSpace.single j 1) = mol k θ z := by
  have hint : ∀ (i j : ι), Integrable fun t ↦
      conjWirtingerDeriv (molTest k z) t (EuclideanSpace.single i 1) * β j t := by
    intro i j
    have h1 := integrable_fderiv_molTest_mul k (hβ j) z (EuclideanSpace.single i 1)
    have h2 :=
      (integrable_fderiv_molTest_mul k (hβ j) z (I • EuclideanSpace.single i 1)).const_mul I
    refine ((h1.add h2).const_mul (2 : ℂ)⁻¹).congr (.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, conjWirtingerDeriv_apply, smul_eq_mul]
    ring
  have h := hcurl _ (contDiff_molTest k z) (hasCompactSupport_molTest k z)
  simp only [mul_comm (β _ _)] at h
  rw [integral_sub (hint i j) (hint j i), ← mol_apply] at h
  simp only [conjWirtingerDeriv_mol k (hβ _)]
  linear_combination -h

/-- The basic estimate for the mollification of a weak form. -/
private theorem mul_integral_norm_sq_mol_le {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {c : ℝ} (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    {θ : ι → ι → EuclideanSpace ℂ ι → ℂ} (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hβc : ∀ j, HasCompactSupport (β j))
    (hδ : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z =
        ∫ z, v z * (b z - ∑ j,
          wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z))
    (hcurl : ∀ i j, ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      ∫ z, (β j z * conjWirtingerDeriv v z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv v z (EuclideanSpace.single j 1)) = -∫ z, v z * θ i j z)
    (k : ℕ) :
    c * ∫ z, (∑ j, ‖mol k (β j) z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖mol k (fun y ↦ b y - ∑ j,
            wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (EuclideanSpace.single j 1) * β j y) z +
          ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
            mol k (β j) z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖mol k (θ i j) z‖ ^ 2) * Real.exp (-φ z)) / 2 := by
  have h := mul_integral_norm_sq_le_integral_norm_sq_dbarAdj_add hφ hc
    (α := fun j ↦ mol k (β j)) (fun j ↦ contDiff_infty.1 (contDiff_mol k (hβ j)) 2)
    fun j ↦ (molBump ι k).hasCompactSupport_normed.convolution _ (hβc j)
  simpa only [dbarAdj_mol k hβ hδ, conjWirtingerDeriv_mol_sub k hβ (hcurl _ _)] using h

/-- **The basic estimate for compactly supported weak forms.** Let the Levi form of `φ` be at least
`c ‖v‖²`, and `β` a `(0,1)`-form with compactly supported coefficients in `L²`, such that, in the
sense of distributions, `-∑ⱼ ∂ⱼβⱼ = b - ∑ⱼ (∂ⱼφ) βⱼ` and `∂̄ᵢβⱼ - ∂̄ⱼβᵢ = θᵢⱼ`, with `b` and `θᵢⱼ`
compactly supported in `L²`. Then `c ∫ |β|² e^{-φ} ≤ ∫ |b|² e^{-φ} + ½ ∫ ∑ᵢⱼ |θᵢⱼ|² e^{-φ}`. -/
private theorem mul_integral_norm_sq_le_of_hasCompactSupport {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    {θ : ι → ι → EuclideanSpace ℂ ι → ℂ} (hβ : ∀ j, MemLp (β j) 2 volume)
    (hβc : ∀ j, HasCompactSupport (β j)) (hb : MemLp b 2 volume) (hbc : HasCompactSupport b)
    (hθ : ∀ i j, MemLp (θ i j) 2 volume) (hθc : ∀ i j, HasCompactSupport (θ i j))
    (hδ : ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z =
        ∫ z, v z * (b z - ∑ j,
          wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z))
    (hcurl : ∀ i j, ∀ v : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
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
  set φ' : ι → EuclideanSpace ℂ ι → ℂ :=
    fun j z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1)
  have hφ' (j : ι) : Continuous (φ' j) := continuous_wirtingerDeriv_ofReal hφ _
  set r : EuclideanSpace ℂ ι → ℂ := fun z ↦ b z - ∑ j, φ' j z * β j z with hr
  have hβs (j : ι) : ∀ z ∉ K, β j z = 0 := fun z hz ↦ (hR z (hout z hz)).1 j
  have hrL : MemLp r 2 volume :=
    hb.sub (memLp_finsetSum _ fun j _ ↦ memLp_continuous_mul hK (hφ' j) (hβ j) (hβs j))
  have hrs : ∀ z, R < ‖z‖ → r z = 0 := fun z hz ↦ by
    simp [hr, (hR z hz).1, (hR z hz).2.1]
  have hrc : HasCompactSupport r :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ by
      rw [mem_closedBall_zero_iff]; exact not_lt.1 fun h ↦ hz (hrs z h)
  have hαL (k : ℕ) (j : ι) : MemLp (mol k (β j)) 2 volume := memLp_mol k (hβ j) (hβc j)
  have hαK (k : ℕ) (j : ι) : ∀ z ∉ K, mol k (β j) z = 0 := fun z hz ↦
    mol_eq_zero k (fun t ht ↦ (hR t ht).1 j) hz
  have hw : Continuous fun z ↦ Real.exp (-φ z) := hφ.continuous.neg.rexp
  have hw0 : ∀ z, 0 ≤ Real.exp (-φ z) := fun z ↦ (Real.exp_pos _).le
  have hlim₁ := tendsto_integral_sum_sq_weight hK hw hw0 (u := fun j k ↦ mol k (β j))
    (fun j k ↦ hαL k j) hβ (fun j k ↦ hαK k j) hβs fun j ↦ tendstoL2_mol (hβ j)
  have hlim₃ := tendsto_integral_sum_sq_weight hK hw hw0
    (u := fun (p : ι × ι) k ↦ mol k (θ p.1 p.2)) (g := fun p ↦ θ p.1 p.2)
    (fun p k ↦ memLp_mol k (hθ _ _) (hθc _ _)) (fun p ↦ hθ _ _)
    (fun p k z hz ↦ mol_eq_zero k (fun t ht ↦ (hR t ht).2.2 _ _) hz)
    (fun p z hz ↦ (hR z (hout z hz)).2.2 _ _) fun p ↦ tendstoL2_mol (hθ _ _)
  simp only [Fintype.sum_prod_type] at hlim₃
  have hmrK (k : ℕ) : ∀ z ∉ K, mol k r z = 0 := fun z hz ↦ mol_eq_zero k hrs hz
  have hlimb : TendstoL2 (fun k z ↦ mol k r z + ∑ j, φ' j z * mol k (β j) z) b := by
    have h := tendstoL2_mol_add_sum hK hrL hφ' hβ hβc hβs hαK
    have he : (fun z ↦ r z + ∑ j, φ' j z * β j z) = b := by
      ext z; simp [hr]
    rwa [he] at h
  have hmem (k : ℕ) : MemLp (fun z ↦ mol k r z + ∑ j, φ' j z * mol k (β j) z) 2 volume :=
    (memLp_mol k hrL hrc).add
      (memLp_finsetSum _ fun j _ ↦ memLp_continuous_mul hK (hφ' j) (hαL k j) (hαK k j))
  have hlim₂ := tendsto_integral_sq_weight hK hw hw0 hmem hb
    (fun k z hz ↦ by simp [hmrK k z hz, hαK k _ z hz])
    (fun z hz ↦ (hR z (hout z hz)).2.1) hlimb
  exact le_of_tendsto_of_tendsto' (hlim₁.const_mul c) (hlim₂.add (hlim₃.div_const 2)) fun k ↦
    mul_integral_norm_sq_mol_le hφ hc (fun j ↦ (hβ j).locallyIntegrable one_le_two) hβc hδ hcurl k

end

/-! ### From smooth test functions to `C²` test functions -/

/-- The mollifications of a bounded continuous function are bounded by three times its bound. -/
private theorem norm_normed_convolution_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) {g : EuclideanSpace ℂ ι → E} (hg : Continuous g) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) (z : EuclideanSpace ℂ ι) :
    ‖((molBump ι k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z‖ ≤
      2 * C + C := by
  have h := (molBump ι k).dist_normed_convolution_le (μ := volume) (g := g) (x₀ := z)
    (ε := 2 * C) hg.aestronglyMeasurable fun x _ ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hC x, hC z])
  rw [dist_eq_norm] at h
  exact (norm_le_norm_sub_add _ (g z)).trans (add_le_add h (hC z))

/-- A compactly supported `C¹` function is approximated, with its derivative, boundedly and with
supports in a fixed compact set, by its mollifications. -/
private theorem exists_radius_mol {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) :
    ∃ R C : ℝ, (∀ k : ℕ, ∀ z ∉ closedBall (0 : EuclideanSpace ℂ ι) R,
        mol k χ z = 0 ∧ fderiv ℝ (mol k χ) z = 0) ∧
      (∀ (k : ℕ) z, ‖mol k χ z‖ ≤ C ∧ ‖fderiv ℝ (mol k χ) z‖ ≤ C) ∧
      ∀ z, Tendsto (fun k ↦ mol k χ z) atTop (𝓝 (χ z)) ∧
        Tendsto (fun k ↦ fderiv ℝ (mol k χ) z) atTop (𝓝 (fderiv ℝ χ z)) := by
  have hr : Tendsto (fun k ↦ (molBump ι k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdc : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have hD (k : ℕ) : fderiv ℝ (mol k χ) =
      (molBump ι k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ χ := by
    funext z
    exact (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (molBump ι k).integrable_normed.locallyIntegrable hχ z).fderiv
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨C₁, hC₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hdc
  have h0 (k : ℕ) (z) (hz : z ∉ closedBall (0 : EuclideanSpace ℂ ι) (R + 1)) : mol k χ z = 0 :=
    mol_eq_zero k (fun t ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦ (hR t h).not_gt ht) hz
  refine ⟨R + 1, max (2 * C₀ + C₀) (2 * C₁ + C₁), fun k z hz ↦ ⟨h0 k z hz, ?_⟩,
    fun k z ↦ ⟨(norm_normed_convolution_le k hχ.continuous hC₀ z).trans
      (le_max_left _ _), ?_⟩, fun z ↦ ⟨?_, ?_⟩⟩
  · have h : mol k χ =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy using h0 k y hy
    rw [h.fderiv_eq]
    exact fderiv_const_apply 0
  · rw [hD]
    exact (norm_normed_convolution_le k hdc hC₁ z).trans (le_max_right _ _)
  · exact ContDiffBump.convolution_tendsto_right_of_continuous hr hχ.continuous z
  · simp only [hD]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hr hdc z

/-- Dominated convergence against a locally integrable function. -/
private theorem tendsto_integral_mul_of_bounded {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K)
    {C : ℝ} {F : ℕ → EuclideanSpace ℂ ι → ℂ} {f a : EuclideanSpace ℂ ι → ℂ}
    (ha : LocallyIntegrable a volume) (hF : ∀ k, Continuous (F k)) (h0 : ∀ k, ∀ z ∉ K, F k z = 0)
    (hC : ∀ k z, ‖F k z‖ ≤ C) (h : ∀ z, Tendsto (fun k ↦ F k z) atTop (𝓝 (f z))) :
    Tendsto (fun k ↦ ∫ z, F k z * a z) atTop (𝓝 (∫ z, f z * a z)) := by
  refine tendsto_integral_of_dominated_convergence (K.indicator fun z ↦ C * ‖a z‖)
    (fun k ↦ (hF k).aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
    (fun k ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ (h z).mul_const _)
  · exact (integrable_indicator_iff hK.measurableSet).2
      ((ha.integrableOn_isCompact hK).norm.const_mul C)
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC k z) (norm_nonneg _)
    · simp [indicator_of_notMem hz, h0 k z hz]

/-- Both `∫ χ a` and `∫ (∂̄_v χ) a`, `a` locally integrable, pass to the limit along the
mollifications of a compactly supported `C¹` function `χ`. -/
private theorem tendsto_integral_mol_mul {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {a : EuclideanSpace ℂ ι → ℂ} (ha : LocallyIntegrable a volume) :
    Tendsto (fun k ↦ ∫ z, mol k χ z * a z) atTop (𝓝 (∫ z, χ z * a z)) ∧
      ∀ v, Tendsto (fun k ↦ ∫ z, conjWirtingerDeriv (mol k χ) z v * a z) atTop
        (𝓝 (∫ z, conjWirtingerDeriv χ z v * a z)) := by
  obtain ⟨R, C, h0, hC, hlim⟩ := exists_radius_mol hχ hc
  have hs (k : ℕ) : ContDiff ℝ 1 (mol k χ) :=
    contDiff_infty.1 (contDiff_mol k hχ.continuous.locallyIntegrable) 1
  refine ⟨tendsto_integral_mul_of_bounded (isCompact_closedBall 0 R) ha
    (fun k ↦ (hs k).continuous) (fun k z hz ↦ (h0 k z hz).1) (fun k z ↦ (hC k z).1)
    fun z ↦ (hlim z).1, fun v ↦ ?_⟩
  refine tendsto_integral_mul_of_bounded (isCompact_closedBall 0 R) ha
    (C := ‖(2 : ℂ)⁻¹‖ * (C * ‖v‖ + C * ‖I • v‖))
    (fun k ↦ (hs k).continuous_conjWirtingerDeriv_apply v)
    (fun k z hz ↦ by simp [conjWirtingerDeriv_apply, (h0 k z hz).2]) (fun k z ↦ ?_) fun z ↦ ?_
  · have hb (w : EuclideanSpace ℂ ι) : ‖fderiv ℝ (mol k χ) z w‖ ≤ C * ‖w‖ :=
      (fderiv ℝ (mol k χ) z).le_of_opNorm_le (hC k z).2 w
    rw [conjWirtingerDeriv_apply, norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hb v) ?_))
      (norm_nonneg _)
    rw [norm_smul, norm_I, one_mul]
    exact hb _
  · simp only [conjWirtingerDeriv_apply]
    have h (w : EuclideanSpace ℂ ι) :
        Tendsto (fun k ↦ fderiv ℝ (mol k χ) z w) atTop (𝓝 (fderiv ℝ χ z w)) :=
      ((ContinuousLinearMap.apply ℝ ℂ w).continuous.tendsto _).comp (hlim z).2
    exact ((h v).add ((h _).const_smul I)).const_smul _

/-- **A weak `∂̄` equation holds against `C¹` test functions** as soon as it holds against smooth
ones: let `aⱼ` and `b` be locally integrable on `ℂⁿ` and `vⱼ` vectors such that
`∫ ∑ⱼ (∂̄_{vⱼ}χ) aⱼ = ∫ χ b` for every smooth `χ` with compact support. Then the same holds for
every `C¹` function `χ` with compact support. -/
theorem integral_sum_conjWirtingerDeriv_mul_eq_of_forall_contDiff {κ : Type*} [Fintype κ]
    {v : κ → EuclideanSpace ℂ ι} {a : κ → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (ha : ∀ j, LocallyIntegrable (a j) volume) (hb : LocallyIntegrable b volume)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, ∑ j, conjWirtingerDeriv χ z (v j) * a j z = ∫ z, χ z * b z)
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ∫ z, ∑ j, conjWirtingerDeriv χ z (v j) * a j z = ∫ z, χ z * b z := by
  have key {ψ : EuclideanSpace ℂ ι → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
      ∫ z, ∑ j, conjWirtingerDeriv ψ z (v j) * a j z =
        ∑ j, ∫ z, conjWirtingerDeriv ψ z (v j) * a j z := by
    refine integral_finsetSum _ fun j _ ↦ ?_
    simpa only [mul_comm, smul_eq_mul] using (ha j).integrable_smul_right_of_hasCompactSupport
      (hψ.continuous_conjWirtingerDeriv_apply (v j))
      (hasCompactSupport_conjWirtingerDeriv_apply hψc (v j))
  have h₁ := tendsto_finsetSum Finset.univ fun j _ ↦
    (tendsto_integral_mol_mul hχ hc (ha j)).2 (v j)
  rw [← key hχ hc] at h₁
  refine tendsto_nhds_unique h₁ ((tendsto_integral_mol_mul hχ hc hb).1.congr fun k ↦ ?_)
  have hs : ContDiff ℝ ∞ (mol k χ) := contDiff_mol k hχ.continuous.locallyIntegrable
  have hsc : HasCompactSupport (mol k χ) :=
    (molBump ι k).hasCompactSupport_normed.convolution _ hc
  rw [← key (contDiff_infty.1 hs 1) hsc, h _ hs hsc]

/-- The weak equation `∂̄ᵢβⱼ = ∂̄ⱼβᵢ` against smooth test functions holds against `C¹` ones. -/
private theorem weak_curl_contDiff_one {a b : EuclideanSpace ℂ ι → ℂ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    {v w : EuclideanSpace ℂ ι}
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, (a z * conjWirtingerDeriv χ z v - b z * conjWirtingerDeriv χ z w) = 0)
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ∫ z, (a z * conjWirtingerDeriv χ z v - b z * conjWirtingerDeriv χ z w) = 0 := by
  have e (ψ : EuclideanSpace ℂ ι → ℂ) :
      (fun z ↦ a z * conjWirtingerDeriv ψ z v - b z * conjWirtingerDeriv ψ z w) =
        fun z ↦ ∑ j, conjWirtingerDeriv ψ z (![v, w] j) * ![a, fun y ↦ -b y] j z := by
    funext z
    simp [Fin.sum_univ_two]
    ring
  have h0 := integral_sum_conjWirtingerDeriv_mul_eq_of_forall_contDiff (v := ![v, w])
    (a := ![a, fun y ↦ -b y]) (b := 0) (Fin.forall_fin_two.2 ⟨ha, hb.neg⟩)
    (locallyIntegrable_zero) (fun ψ hψ hψc ↦ by
      rw [← e, h ψ hψ hψc]
      simp) hχ hc
  rw [e, h0]
  simp

end AnalysisToolkit
