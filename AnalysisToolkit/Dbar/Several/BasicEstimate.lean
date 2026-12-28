/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import AnalysisToolkit.Dbar.Several.Defs
public import AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import all AnalysisToolkit.Dbar.Several.WeaklyHolomorphic

/-!
# The adjoint of `∂̄` and the basic `L²` estimate on test forms

A `(0,1)`-form `α = ∑ αⱼ dz̄ⱼ` on `ℂⁿ` with test coefficients is the family `j ↦ αⱼ`.

## Main definitions and results

* `AnalysisToolkit.integral_mul_conj_dbarAdj`: the adjoint formula for
  `AnalysisToolkit.dbarAdj`.
* `AnalysisToolkit.mul_integral_norm_sq_le_integral_norm_sq_dbarAdj_add`: the basic estimate of
  Morrey, Kohn and Hörmander, for a `C²` weight
  whose Levi form `TauCeti.leviForm` is bounded below.

The file ends with private facts on the measure `e^{-φ} dV`, which the following modules of this
folder read with `import all`; it reads those of `WeaklyHolomorphic` in the same way.

**Provenance.** MR2217685, `BasicEstimate.lean` and part of `Hormander/Weighted.lean` (same
author, Apache-2.0); the index set `Fin n` is now a finite type, the Levi form is
Tau Ceti's and the comparison with the Wirtinger derivatives is now used from there.
-/

public noncomputable section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

private theorem contDiff_wirtingerDeriv_apply {f : EuclideanSpace ℂ ι → ℂ} (hf : ContDiff ℝ 2 f)
    (v : EuclideanSpace ℂ ι) : ContDiff ℝ 1 fun z ↦ wirtingerDeriv f z v :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.wirtingerDeriv_apply (m := 1) (by norm_num) v

private theorem contDiff_conjWirtingerDeriv_apply {f : EuclideanSpace ℂ ι → ℂ}
    (hf : ContDiff ℝ 2 f) (v : EuclideanSpace ℂ ι) :
    ContDiff ℝ 1 fun z ↦ conjWirtingerDeriv f z v :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.conjWirtingerDeriv_apply (m := 1) (by norm_num) v

/-- The operator `δ_v f = ∂_v f - (∂_v φ) f`. -/
private def delta (φ : EuclideanSpace ℂ ι → ℝ) (v : EuclideanSpace ℂ ι)
    (f : EuclideanSpace ℂ ι → ℂ) (z : EuclideanSpace ℂ ι) : ℂ :=
  wirtingerDeriv f z v - wirtingerDeriv (fun x ↦ (φ x : ℂ)) z v * f z

private theorem contDiff_delta {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {f : EuclideanSpace ℂ ι → ℂ} (hf : ContDiff ℝ 2 f) (v : EuclideanSpace ℂ ι) :
    ContDiff ℝ 1 (delta φ v f) :=
  (contDiff_wirtingerDeriv_apply hf v).sub
    ((contDiff_wirtingerDeriv_apply (ofRealCLM.contDiff.comp hφ) v).mul (hf.of_le one_le_two))

private theorem hasCompactSupport_delta (φ : EuclideanSpace ℂ ι → ℝ) {f : EuclideanSpace ℂ ι → ℂ}
    (hf : HasCompactSupport f) (v : EuclideanSpace ℂ ι) : HasCompactSupport (delta φ v f) :=
  (hasCompactSupport_wirtingerDeriv_apply hf v).sub (hf.mul_left
    (f := fun z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z v))

/-- Integration by parts for `∂̄` when one of the two factors has compact support. -/
private theorem integral_mul_conjWirtingerDeriv_of_or {u χ : EuclideanSpace ℂ ι → ℂ}
    (hu : ContDiff ℝ 1 u) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport u ∨ HasCompactSupport χ) (v : EuclideanSpace ℂ ι) :
    ∫ z, u z * conjWirtingerDeriv χ z v = -∫ z, conjWirtingerDeriv u z v * χ z := by
  rcases hc with hc | hc
  · have h := integral_mul_conjWirtingerDeriv_eq_neg isOpen_univ hχ.contDiffOn hu hc
      (subset_univ _) v (μ := volume)
    simp only [mul_comm (χ _), mul_comm (conjWirtingerDeriv χ _ v)] at h
    rw [h, neg_neg]
  · exact integral_mul_conjWirtingerDeriv_eq_neg isOpen_univ hu.contDiffOn hχ hc
      (subset_univ _) v

/-- `-δ_v` is the formal adjoint of `∂̄_v` in `L²(e^{-φ})`. -/
private theorem integral_delta_mul_conj {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 1 φ)
    {f g : EuclideanSpace ℂ ι → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g) (v : EuclideanSpace ℂ ι) :
    ∫ z, delta φ v f z * conj (g z) * Real.exp (-φ z) =
      -∫ z, f z * conj (conjWirtingerDeriv g z v) * Real.exp (-φ z) := by
  set E : EuclideanSpace ℂ ι → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  have hEs : ContDiff ℝ 1 E := ofRealCLM.contDiff.comp hφ.neg.exp
  set F : EuclideanSpace ℂ ι → ℂ := fun z ↦ f z * E z
  have hFs : ContDiff ℝ 1 F := hf.mul hEs
  have hconj : ContDiff ℝ 1 fun z ↦ conj (F z) := conjCLE.contDiff.comp hFs
  have hdF (z : EuclideanSpace ℂ ι) : wirtingerDeriv F z v = delta φ v f z * E z := by
    have hEd : HasFDerivAt E (E z • -fderiv ℝ (fun x ↦ (φ x : ℂ)) z) z := by
      have h1 := (hφ.differentiable (by simp) z).hasFDerivAt
      have h2 := ofRealCLM.hasFDerivAt.comp z h1.neg.exp
      have h3 : fderiv ℝ (fun x ↦ (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) :=
        (ofRealCLM.hasFDerivAt.comp z h1).fderiv
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [E, h3]
    have hFd := (hf.differentiable (by simp) z).hasFDerivAt.mul hEd
    rw [wirtingerDeriv_apply, show fderiv ℝ F z = _ from hFd.fderiv, delta, wirtingerDeriv_apply,
      wirtingerDeriv_apply]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have hc' : HasCompactSupport (fun z ↦ conj (F z)) ∨ HasCompactSupport g :=
    hc.imp_left fun h ↦ (h.mul_right (f' := E)).comp_left (map_zero _)
  have key := integral_mul_conjWirtingerDeriv_of_or (hconj)
    (hg) hc' v
  have key' := congrArg conj key
  rw [map_neg, ← integral_conj, ← integral_conj] at key'
  have h₁ : (fun z ↦ conj (conj (F z) * conjWirtingerDeriv g z v)) =
      fun z ↦ f z * conj (conjWirtingerDeriv g z v) * E z := by
    funext z
    rw [map_mul, conj_conj]
    simp only [F]
    ring
  have h₂ : (fun z ↦ conj (conjWirtingerDeriv (fun y ↦ conj (F y)) z v * g z)) =
      fun z ↦ delta φ v f z * conj (g z) * E z := by
    funext z
    rw [map_mul, conjWirtingerDeriv_conj_comp_apply, conj_conj, hdF]
    ring
  rw [h₁, h₂] at key'
  rw [key', neg_neg]

/-- The entries of the Levi form of a smooth weight are continuous. -/
private theorem continuous_leviForm_apply {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    (a b : EuclideanSpace ℂ ι) : Continuous fun z ↦ leviForm φ z a b := by
  have h (z : EuclideanSpace ℂ ι) : leviForm φ z a b =
      conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) y b) z a :=
    (TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm
      (hφ).contDiffAt a b).symm
  simp only [h]
  exact (contDiff_wirtingerDeriv_apply (ofRealCLM.contDiff.comp hφ)
    b).continuous_conjWirtingerDeriv_apply a

/-- The commutator of `∂̄_a` and `δ_b` is the Levi form. -/
private theorem conjWirtingerDeriv_delta {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {g : EuclideanSpace ℂ ι → ℂ} (hg : ContDiff ℝ 2 g) (a b z : EuclideanSpace ℂ ι) :
    conjWirtingerDeriv (delta φ b g) z a =
      delta φ b (fun y ↦ conjWirtingerDeriv g y a) z - leviForm φ z a b * g z := by
  have hΦ : ContDiff ℝ 2 fun x ↦ (φ x : ℂ) := ofRealCLM.contDiff.comp hφ
  have h₁ := (contDiff_wirtingerDeriv_apply hg b).differentiable one_ne_zero z
  have h₂ := (contDiff_wirtingerDeriv_apply hΦ b).differentiable one_ne_zero z
  have h₃ := hg.differentiable two_ne_zero z
  unfold delta
  rw [conjWirtingerDeriv_fun_sub h₁ (by exact h₂.mul h₃), conjWirtingerDeriv_fun_mul h₂ h₃]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [← wirtingerDeriv_conjWirtingerDeriv_comm (hg).contDiffAt,
    TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm (hφ).contDiffAt]
  ring

/-- The integral `∫ δⱼαⱼ conj (δₖαₖ) e^{-φ}` after two integrations by parts. -/
private theorem integral_delta_mul_conj_delta {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {f g : EuclideanSpace ℂ ι → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (a b : EuclideanSpace ℂ ι) :
    ∫ z, delta φ a f z * conj (delta φ b g z) * Real.exp (-φ z) =
      ∫ z, conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a) * Real.exp (-φ z)
        + f z * conj (g z) * leviForm φ z b a * Real.exp (-φ z) := by
  have hE : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp hφ.continuous.neg.rexp
  have hδ := contDiff_delta hφ hg b
  have hga := contDiff_conjWirtingerDeriv_apply hg a
  have hfb := contDiff_conjWirtingerDeriv_apply hf b
  have hfbc := hasCompactSupport_conjWirtingerDeriv_apply hfc b
  have hφ1 := hφ.of_le one_le_two
  rw [integral_delta_mul_conj hφ1 (hf.of_le one_le_two) hδ (.inl hfc) a]
  have hi₁ : Integrable fun z ↦
      f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * Real.exp (-φ z) :=
    ((hf.continuous.mul (continuous_conj.comp
      (show Continuous (delta φ b fun y ↦ conjWirtingerDeriv g y a) from
        (hga.continuous_wirtingerDeriv_apply b).sub
          ((contDiff_wirtingerDeriv_apply (ofRealCLM.contDiff.comp hφ) b).continuous.mul
            hga.continuous)))).mul hE).integrable_of_hasCompactSupport
      (hfc.mul_right.mul_right)
  have hL' (z : EuclideanSpace ℂ ι) : leviForm φ z b a = conj (leviForm φ z a b) :=
    ((isSymm_leviForm (hφ).contDiffAt).eq a b).symm
  have hi₂ : Integrable fun z ↦ f z * conj (g z) * leviForm φ z b a * Real.exp (-φ z) :=
    (((hf.continuous.mul (continuous_conj.comp hg.continuous)).mul
      (continuous_leviForm_apply hφ b a)).mul hE).integrable_of_hasCompactSupport
      (hfc.mul_right.mul_right.mul_right)
  have hi₃ : Integrable fun z ↦
      conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a) * Real.exp (-φ z) :=
    ((hfb.continuous.mul (continuous_conj.comp hga.continuous)).mul
      hE).integrable_of_hasCompactSupport (hfbc.mul_right.mul_right)
  have h₁ : (fun z ↦ f z * conj (conjWirtingerDeriv (delta φ b g) z a) * Real.exp (-φ z)) =
      fun z ↦ f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * Real.exp (-φ z)
        - f z * conj (g z) * leviForm φ z b a * Real.exp (-φ z) := by
    funext z
    rw [conjWirtingerDeriv_delta hφ hg, map_sub, map_mul, hL']
    ring
  have h₂ : ∫ z, f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * Real.exp (-φ z)
      = -∫ z, conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a) * Real.exp (-φ z) := by
    have key := congrArg conj (integral_delta_mul_conj hφ1 hga (hf.of_le one_le_two) (.inr hfc) b)
    rw [map_neg, ← integral_conj, ← integral_conj] at key
    simp only [map_mul, conj_conj, conj_ofReal] at key
    have h₃ : (fun z ↦ f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z)
          * Real.exp (-φ z)) =
        fun z ↦ conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * f z
          * Real.exp (-φ z) := by
      funext z; ring
    have h₄ : (fun z ↦ conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a)
          * Real.exp (-φ z)) =
        fun z ↦ conj (conjWirtingerDeriv g z a) * conjWirtingerDeriv f z b * Real.exp (-φ z) := by
      funext z; ring
    rw [h₃, h₄, key]
  rw [h₁, integral_sub hi₁ hi₂, h₂, integral_add hi₃ hi₂]
  ring

private theorem integrable_norm_sq_mul_exp {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {g : EuclideanSpace ℂ ι → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  have h : HasCompactSupport fun z ↦ ‖g z‖ ^ 2 :=
    hgc.comp_left (g := fun w : ℂ ↦ ‖w‖ ^ 2) (by simp)
  exact ((hg.norm.pow 2).mul hφ.neg.rexp).integrable_of_hasCompactSupport h.mul_right

section

variable [DecidableEq ι]

private theorem dbarAdj_eq (φ : EuclideanSpace ℂ ι → ℝ) (α : ι → EuclideanSpace ℂ ι → ℂ)
    (z : EuclideanSpace ℂ ι) :
    dbarAdj φ α z = -∑ j, delta φ (EuclideanSpace.single j 1) (α j) z :=
  rfl

/-- **The adjoint of `∂̄`** in `L²(e^{-φ})`: if the weight `φ` is `C¹`, then for a
`(0,1)`-form `α` with compactly supported `C¹` coefficients and a `C¹` function `u`,
`∫ u conj(dbarAdj φ α) e^{-φ} = ∫ ⟨∂̄u, α⟩ e^{-φ}`. -/
theorem integral_mul_conj_dbarAdj {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 1 φ)
    {α : ι → EuclideanSpace ℂ ι → ℂ} (hα : ∀ j, ContDiff ℝ 1 (α j))
    (hαc : ∀ j, HasCompactSupport (α j)) {u : EuclideanSpace ℂ ι → ℂ} (hu : ContDiff ℝ 1 u) :
    ∫ z, u z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
      ∫ z, (∑ j, conjWirtingerDeriv u z (EuclideanSpace.single j 1) * conj (α j z)) *
        Real.exp (-φ z) := by
  have hE : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp hφ.continuous.neg.rexp
  set e : ι → EuclideanSpace ℂ ι := fun j ↦ EuclideanSpace.single j 1
  have hi₁ (j : ι) : Integrable fun z ↦
      u z * conj (delta φ (e j) (α j) z) * Real.exp (-φ z) :=
    ((hu.continuous.mul (continuous_conj.comp
      (show Continuous (delta φ (e j) (α j)) from
        ((hα j).continuous_wirtingerDeriv_apply (e j)).sub
          (((ofRealCLM.contDiff.comp hφ).continuous_wirtingerDeriv_apply (e j)).mul
            (hα j).continuous)))).mul
      hE).integrable_of_hasCompactSupport
      ((((hasCompactSupport_delta φ (hαc j) (e j)).comp_left (map_zero _)).mul_left).mul_right)
  have hi₂ (j : ι) : Integrable fun z ↦
      conjWirtingerDeriv u z (e j) * conj (α j z) * Real.exp (-φ z) :=
    (((hu.continuous_conjWirtingerDeriv_apply (e j)).mul
      (continuous_conj.comp (hα j).continuous)).mul hE).integrable_of_hasCompactSupport
      (((hαc j).comp_left (map_zero _)).mul_left).mul_right
  have h₁ : (fun z ↦ u z * conj (dbarAdj φ α z) * Real.exp (-φ z)) =
      fun z ↦ -∑ j, u z * conj (delta φ (e j) (α j) z) * Real.exp (-φ z) := by
    funext z
    rw [dbarAdj_eq, map_neg, map_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  have h₂ : (fun z ↦ (∑ j, conjWirtingerDeriv u z (e j) * conj (α j z)) * Real.exp (-φ z)) =
      fun z ↦ ∑ j, conjWirtingerDeriv u z (e j) * conj (α j z) * Real.exp (-φ z) := by
    funext z
    rw [Finset.sum_mul]
  rw [h₁, h₂, integral_neg, integral_finsetSum _ fun j _ ↦ hi₁ j,
    integral_finsetSum _ fun j _ ↦ hi₂ j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have key := congrArg conj
    (integral_delta_mul_conj hφ (hα j) hu (.inl (hαc j)) (e j))
  rw [map_neg, ← integral_conj, ← integral_conj] at key
  simp only [map_mul, conj_conj, conj_ofReal] at key
  have h₃ : (fun z ↦ u z * conj (delta φ (e j) (α j) z) * Real.exp (-φ z)) =
      fun z ↦ conj (delta φ (e j) (α j) z) * u z * Real.exp (-φ z) := by
    funext z; ring
  have h₄ : (fun z ↦ conjWirtingerDeriv u z (e j) * conj (α j z) * Real.exp (-φ z)) =
      fun z ↦ conj (α j z) * conjWirtingerDeriv u z (e j) * Real.exp (-φ z) := by
    funext z; ring
  rw [h₃, h₄, key, neg_neg]

/-- The pointwise inequality behind the basic estimate. -/
private theorem le_re_sum {φ : EuclideanSpace ℂ ι → ℝ} {c : ℝ}
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re) (z : EuclideanSpace ℂ ι)
    (a : ι → ι → ℂ) (x : ι → ℂ) :
    c * (∑ j, ‖x j‖ ^ 2) - (∑ i, ∑ j, ‖a i j - a j i‖ ^ 2) / 2 ≤
      (∑ j, ∑ k, (a k j * conj (a j k) + x j * conj (x k) *
        leviForm φ z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1))).re := by
  set v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hvs : v = ∑ j, x j • EuclideanSpace.single j (1 : ℂ) :=
    (by simpa using ((EuclideanSpace.basisFun ι ℂ).sum_repr v).symm)
  have hlevi : (∑ j, ∑ k, x j * conj (x k) *
      leviForm φ z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) =
      leviForm φ z v v := by
    conv_rhs => rw [hvs]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm : ∑ j, ‖x j‖ ^ 2 = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∑ i, ∑ j, ‖a i j - a j i‖ ^ 2 =
      2 * (∑ i, ∑ j, ‖a i j‖ ^ 2) - 2 * ∑ j, ∑ k, (a k j * conj (a j k)).re := by
    have h (i j : ι) : ‖a i j - a j i‖ ^ 2 =
        ‖a i j‖ ^ 2 + ‖a j i‖ ^ 2 - 2 * (a j i * conj (a i j)).re := by
      have h' : (a i j * conj (a j i)).re = (a j i * conj (a i j)).re := by
        simp [mul_re, mul_comm]
      simp only [Complex.sq_norm, normSq_sub, h']
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ ‖a j i‖ ^ 2)]
    ring
  have hpos : 0 ≤ ∑ i, ∑ j, ‖a i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [Finset.sum_add_distrib, add_re]
  rw [hlevi, hnorm, hsq]
  simp only [re_sum]
  linarith [hc z v]

/-- The integrand of `∫ |dbarAdj φ α|² e^{-φ}` after the integrations by parts. -/
private def basicForm (φ : EuclideanSpace ℂ ι → ℝ) (α : ι → EuclideanSpace ℂ ι → ℂ)
    (z : EuclideanSpace ℂ ι) : ℂ :=
  ∑ j, ∑ k, (conjWirtingerDeriv (α j) z (EuclideanSpace.single k 1) *
      conj (conjWirtingerDeriv (α k) z (EuclideanSpace.single j 1)) +
    α j z * conj (α k z) *
      leviForm φ z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1))

/-- `∫ |dbarAdj φ α|² e^{-φ}` is the integral of `basicForm φ α`, which is integrable. -/
private theorem integral_norm_sq_dbarAdj_eq {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {α : ι → EuclideanSpace ℂ ι → ℂ} (hα : ∀ j, ContDiff ℝ 2 (α j))
    (hαc : ∀ j, HasCompactSupport (α j)) :
    Integrable (fun z ↦ basicForm φ α z * Real.exp (-φ z)) ∧
      ∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z) =
        ∫ z, (basicForm φ α z * Real.exp (-φ z)).re := by
  set e : ι → EuclideanSpace ℂ ι := fun j ↦ EuclideanSpace.single j 1
  set a : ι → ι → EuclideanSpace ℂ ι → ℂ := fun i j z ↦ conjWirtingerDeriv (α j) z (e i)
  have hE : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp hφ.continuous.neg.rexp
  have ha (i j : ι) : Continuous (a i j) :=
    (contDiff_conjWirtingerDeriv_apply (hα j) (e i)).continuous
  have hac (i j : ι) : HasCompactSupport (a i j) :=
    hasCompactSupport_conjWirtingerDeriv_apply (hαc j) (e i)
  set δ : ι → EuclideanSpace ℂ ι → ℂ := fun j ↦ delta φ (e j) (α j)
  have hδ (j : ι) : Continuous (δ j) := (contDiff_delta hφ (hα j) (e j)).continuous
  have hδc (j : ι) : HasCompactSupport (δ j) := hasCompactSupport_delta φ (hαc j) (e j)
  have hiL (j k : ι) : Integrable fun z ↦ δ j z * conj (δ k z) * Real.exp (-φ z) :=
    (((hδ j).mul (continuous_conj.comp (hδ k))).mul hE).integrable_of_hasCompactSupport
      ((hδc j).mul_right.mul_right)
  have hiR (j k : ι) : Integrable fun z ↦ a k j z * conj (a j k z) * Real.exp (-φ z)
      + α j z * conj (α k z) * leviForm φ z (e k) (e j) * Real.exp (-φ z) :=
    ((((ha k j).mul (continuous_conj.comp (ha j k))).mul hE).integrable_of_hasCompactSupport
      (hac k j).mul_right.mul_right).add
    (((((hα j).continuous.mul (continuous_conj.comp (hα k).continuous)).mul
      (continuous_leviForm_apply hφ (e k) (e j))).mul hE).integrable_of_hasCompactSupport
      (hαc j).mul_right.mul_right.mul_right)
  have hRsum (z : EuclideanSpace ℂ ι) : basicForm φ α z * Real.exp (-φ z) = ∑ j, ∑ k,
      (a k j z * conj (a j k z) * Real.exp (-φ z)
        + α j z * conj (α k z) * leviForm φ z (e k) (e j) * Real.exp (-φ z)) := by
    simp only [basicForm, Finset.sum_mul, add_mul, a, e]
  have hR : Integrable fun z ↦ basicForm φ α z * Real.exp (-φ z) := by
    simp only [hRsum]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hiR j k
  have hnorm (z : EuclideanSpace ℂ ι) : ((‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z) : ℝ) : ℂ) =
      ∑ j, ∑ k, δ j z * conj (δ k z) * Real.exp (-φ z) := by
    rw [ofReal_mul, ofReal_pow, ← mul_conj', dbarAdj_eq, map_neg, map_sum, neg_mul_neg,
      Finset.sum_mul_sum]
    simp only [Finset.sum_mul, δ, e]
  have hmain : ∫ z, ((‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z) : ℝ) : ℂ) =
      ∫ z, basicForm φ α z * Real.exp (-φ z) := by
    simp only [hnorm, hRsum]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hiL j k,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hiR j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hiL j k, integral_finsetSum _ fun k _ ↦ hiR j k]
    exact Finset.sum_congr rfl fun k _ ↦ integral_delta_mul_conj_delta hφ (hα j) (hα k)
      (hαc j) (e j) (e k)
  rw [integral_complex_ofReal] at hmain
  refine ⟨hR, ?_⟩
  have h := congrArg Complex.re hmain
  have h' := integral_re hR
  simp only [RCLike.re_to_complex] at h'
  exact h.trans h'.symm

/-- **The basic estimate** of Morrey, Kohn and Hörmander for test forms: if `φ` is `C²` and its
Levi form is at least `c ‖v‖²` (`c` may be any real number), then for every `(0,1)`-form `α` with
compactly supported `C²` coefficients,
`c ∫ |α|² e^{-φ} ≤ ∫ |dbarAdj φ α|² e^{-φ} + ½ ∫ ∑ᵢⱼ |∂̄ᵢαⱼ - ∂̄ⱼαᵢ|² e^{-φ}`. -/
theorem mul_integral_norm_sq_le_integral_norm_sq_dbarAdj_add {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {α : ι → EuclideanSpace ℂ ι → ℂ} (hα : ∀ j, ContDiff ℝ 2 (α j))
    (hαc : ∀ j, HasCompactSupport (α j)) :
    c * ∫ z, (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖conjWirtingerDeriv (α j) z (EuclideanSpace.single i 1) -
          conjWirtingerDeriv (α i) z (EuclideanSpace.single j 1)‖ ^ 2) * Real.exp (-φ z)) / 2 := by
  set e : ι → EuclideanSpace ℂ ι := fun j ↦ EuclideanSpace.single j 1
  set a : ι → ι → EuclideanSpace ℂ ι → ℂ := fun i j z ↦ conjWirtingerDeriv (α j) z (e i)
  have ha (i j : ι) : Continuous (a i j) :=
    (contDiff_conjWirtingerDeriv_apply (hα j) (e i)).continuous
  have hac (i j : ι) : HasCompactSupport (a i j) :=
    hasCompactSupport_conjWirtingerDeriv_apply (hαc j) (e i)
  obtain ⟨hR, hre⟩ := integral_norm_sq_dbarAdj_eq hφ hα hαc
  have hsq {g : EuclideanSpace ℂ ι → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) :=
    integrable_norm_sq_mul_exp hφ.continuous hg hgc
  have hi₁ : Integrable fun z ↦ (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ ↦ hsq (hα j).continuous (hαc j)
  have hi₂ : Integrable fun z ↦
      (∑ i, ∑ j, ‖a i j z - a j i z‖ ^ 2) * Real.exp (-φ z) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hsq ((ha i j).sub (ha j i)) ((hac i j).sub (hac j i))
  have hmono : ∫ z, (c * ((∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z))
      - (∑ i, ∑ j, ‖a i j z - a j i z‖ ^ 2) * Real.exp (-φ z) / 2) ≤
      ∫ z, (basicForm φ α z * Real.exp (-φ z)).re := by
    refine integral_mono ((hi₁.const_mul c).sub (hi₂.div_const 2)) hR.re fun z ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (le_re_sum hc z (fun i j ↦ a i j z) (fun j ↦ α j z)) (Real.exp_pos (-φ z)).le
    rw [re_mul_ofReal]
    refine le_trans (le_of_eq ?_) h
    ring
  rw [integral_sub (hi₁.const_mul c) (hi₂.div_const 2), integral_const_mul, integral_div,
    ← hre] at hmono
  change c * ∫ z, (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) ≤
    (∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z)) +
      (∫ z, (∑ i, ∑ j, ‖a i j z - a j i z‖ ^ 2) * Real.exp (-φ z)) / 2
  linarith

end


/-! ### The measure `e^{-φ} dV`, for the other modules of this folder -/

/-- The measure `e^{-φ} dV`. -/
private def wMeas (φ : EuclideanSpace ℂ ι → ℝ) : Measure (EuclideanSpace ℂ ι) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-φ z))

/-- Lebesgue measure is absolutely continuous with respect to `e^{-φ} dV`. -/
private theorem volume_ac_wMeas {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) :
    volume ≪ wMeas φ    := by
  refine withDensity_absolutelyContinuous' (by fun_prop) (.of_forall fun z ↦ ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- `e^{-φ} dV` is absolutely continuous with respect to Lebesgue measure. -/
private theorem wMeas_ac_volume (φ : EuclideanSpace ℂ ι → ℝ) : wMeas φ ≪ volume := by
  exact withDensity_absolutelyContinuous _ _

/-- `e^{-φ} dV` is locally finite for continuous `φ`. -/
private theorem isLocallyFiniteMeasure_wMeas {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) :
    IsLocallyFiniteMeasure (wMeas φ) := by
  exact IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)

/-- The integral with respect to `e^{-φ} dV` as a weighted Lebesgue integral. -/
private theorem integral_wMeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) (f : EuclideanSpace ℂ ι → E) :
    ∫ z, f z ∂wMeas φ = ∫ z, Real.exp (-φ z) • f z := by
  rw [wMeas, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Integrability with respect to `e^{-φ} dV` as weighted Lebesgue integrability. -/
private theorem integrable_wMeas_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) (f : EuclideanSpace ℂ ι → E) :
    Integrable f (wMeas φ) ↔ Integrable fun z ↦ Real.exp (-φ z) • f z := by
  rw [wMeas, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Membership in `L²(e^{-φ} dV)` in terms of the weighted square integral. -/
private theorem memLp_two_wMeas_iff {E : Type*} [NormedAddCommGroup E]
    {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ) {f : EuclideanSpace ℂ ι → E}
    (hf : AEStronglyMeasurable f volume) :
    MemLp f 2 (wMeas φ) ↔ Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z) := by
  have hf' : AEStronglyMeasurable f (wMeas φ) := hf.mono_ac (wMeas_ac_volume φ)
  rw [memLp_two_iff_integrable_sq_norm hf', integrable_wMeas_iff hφ]
  simp only [smul_eq_mul, mul_comm]

/-- `e^{x} e^{-x} = 1` in `ℂ`. -/
private theorem ofReal_exp_mul_exp_neg (x : ℝ) : (Real.exp x : ℂ) * (Real.exp (-x) : ℂ) = 1 := by
  rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]

/-- If `f` is square integrable for the weight `φ`, then `f e^{-φ/2}` is in `L²(dV)`. -/
private theorem memLp_two_mul_exp_neg_half {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {f : EuclideanSpace ℂ ι → ℂ} (hf : AEStronglyMeasurable f volume)
    (hi : Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) :
    MemLp (fun z ↦ f z * (Real.exp (-φ z / 2) : ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z / 2) : ℂ)) volume :=
    hf.mul (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine hi.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_natCast_mul]
  ring_nf

/-- A compactly supported continuous multiple of a weighted `L²` function is in `L²(dV)`. -/
private theorem memLp_mul_of_wMeas {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {f χ : EuclideanSpace ℂ ι → ℂ} (hf : MemLp f 2 (wMeas φ)) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) : MemLp (fun z ↦ χ z * f z) 2 volume := by
  have hfm : AEStronglyMeasurable f volume :=
    hf.aestronglyMeasurable.mono_ac (volume_ac_wMeas hφ)
  have h := (memLp_two_wMeas_iff hφ hfm).1 hf
  have hg := memLp_two_mul_exp_neg_half hφ hfm h
  have hw : MemLp (fun z ↦ χ z * (Real.exp (φ z / 2) : ℂ)) ∞ volume :=
    (show Continuous fun z ↦ χ z * (Real.exp (φ z / 2) : ℂ) by fun_prop).memLp_of_hasCompactSupport
      hc.mul_right
  refine (hg.mul hw (r := 2)).ae_eq (.of_forall fun z ↦ ?_)
  have h1 : (Real.exp (φ z / 2) : ℂ) * (Real.exp (-φ z / 2) : ℂ) = 1 := by
    rw [neg_div]
    exact ofReal_exp_mul_exp_neg _
  simp only [Pi.mul_apply]
  linear_combination (χ z * f z) * h1

/-- A function in `L²(e^{-φ} dV)`, `φ` continuous, is locally integrable. -/
private theorem locallyIntegrable_of_wMeas {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {f : EuclideanSpace ℂ ι → ℂ} (hf : MemLp f 2 (wMeas φ)) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨χ, hχ1, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have h := memLp_mul_of_wMeas hφ hf (χ := fun z ↦ (χ z : ℂ))
    (continuous_ofReal.comp χ.continuous) (hχc.comp_left ofReal_zero)
  refine ((h.locallyIntegrable one_le_two).integrableOn_isCompact hK).congr_fun (fun z hz ↦ ?_)
    hK.measurableSet
  simp [hχ1 hz]

end AnalysisToolkit
