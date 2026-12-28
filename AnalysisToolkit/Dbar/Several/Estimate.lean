/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import all AnalysisToolkit.Dbar.Several.BasicEstimate
import all AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import all AnalysisToolkit.Dbar.Several.Mollify

/-!
# The estimate `c ‖β‖² ≤ ‖δβ‖²` for weakly closed forms, by cut-off

Here `δ` is the adjoint of `∂̄` in `L²(e^{-φ})`, taken in the weak sense, and the weight `φ`
is `C²`.

The private lemmas of `BasicEstimate`, `WeaklyHolomorphic` and `Mollify` are read with
`import all`; the private lemmas of this module are read in the same way by `Duality`.

## Main results

* `AnalysisToolkit.mul_integral_norm_sq_le_integral_norm_sq_of_weak_dbarAdj`: the basic estimate
  for weakly closed `(0,1)`-forms in `L²(e^{-φ})` with weak adjoint in `L²(e^{-φ})`.

**Provenance.** MR2217685, `Hormander/Estimate.lean` (same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate Convolution

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

/-- Pointwise bound for the curl `D ∧ x` when every `‖Dᵢ‖ ≤ M`. -/
private theorem sum_sq_curl_le {D : ι → ℂ} {M : ℝ} (hD : ∀ i, ‖D i‖ ≤ M) (x : ι → ℂ) :
    ∑ i, ∑ j, ‖D i * x j - D j * x i‖ ^ 2 ≤ M ^ 2 * (4 * Fintype.card ι) * ∑ j, ‖x j‖ ^ 2 := by
  have h : ∀ i j, ‖D i * x j - D j * x i‖ ^ 2 ≤
      2 * M ^ 2 * ‖x j‖ ^ 2 + 2 * M ^ 2 * ‖x i‖ ^ 2 := by
    intro i j
    have hb : ∀ a b : ι, ‖D a * x b‖ ≤ M * ‖x b‖ := fun a b ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hD a) (norm_nonneg _)
    have h1 := (norm_sub_le _ _).trans (add_le_add (hb i j) (hb j i))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (M * ‖x j‖ - M * ‖x i‖)]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, 
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private theorem tendsto_div_natCast_add_one (C : ℝ) :
    Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C

/-- A function in `L²(e^{-φ} dV)` is measurable for Lebesgue measure. -/
private theorem aestronglyMeasurable_of_wMeas {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {u : EuclideanSpace ℂ ι → ℂ} (hu : MemLp u 2 (wMeas φ)) : AEStronglyMeasurable u volume :=
  hu.aestronglyMeasurable.mono_ac (volume_ac_wMeas hφ)

/-- The weighted norm of `χₖβ` tends to that of `β`. -/
private theorem tendsto_integral_cutoff_sq {φ : EuclideanSpace ℂ ι → ℝ} (hφ : Continuous φ)
    {β : ι → EuclideanSpace ℂ ι → ℂ} (hβ : ∀ j, MemLp (β j) 2 (wMeas φ))
    (hSi : Integrable fun z ↦ (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z))
    {χ : ℕ → EuclideanSpace ℂ ι → ℂ} (hχs : ∀ k, Continuous (χ k)) (hχ1 : ∀ k z, ‖χ k z‖ ≤ 1)
    (hχlim : ∀ z, ∀ᶠ k : ℕ in atTop, χ k z = 1) :
    Tendsto (fun k ↦ ∫ z, (∑ j, ‖χ k z * β j z‖ ^ 2) * Real.exp (-φ z)) atTop
      (𝓝 (∫ z, (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z))) := by
  have hmeas {u : EuclideanSpace ℂ ι → ℂ} (hu : MemLp u 2 (wMeas φ)) :=
    aestronglyMeasurable_of_wMeas hφ hu
  set S : EuclideanSpace ℂ ι → ℝ := fun z ↦ (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z)
  refine tendsto_integral_of_dominated_convergence S (fun k ↦ ?_) hSi (fun k ↦ ?_)
    (.of_forall fun z ↦ ?_)
  · refine AEStronglyMeasurable.mul ?_ (Continuous.aestronglyMeasurable (by fun_prop))
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (((hχs k).aestronglyMeasurable.mul (hmeas (hβ j))).norm.pow 2)
  · refine .of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Real.exp_pos _).le
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hχ1 k z)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχlim z] with k hk
    simp [hk]

variable [DecidableEq ι]

/-- A bound for the derivative on unit vectors bounds `∂ⱼ` and `∂̄ⱼ`. -/
private theorem norm_wirtingerDeriv_single_le {χ : EuclideanSpace ℂ ι → ℂ}
    {z : EuclideanSpace ℂ ι} {M : ℝ} (h : ∀ w, ‖w‖ = 1 → ‖fderiv ℝ χ z w‖ ≤ M) (j : ι) :
    ‖wirtingerDeriv χ z (EuclideanSpace.single j 1)‖ ≤ M ∧
      ‖conjWirtingerDeriv χ z (EuclideanSpace.single j 1)‖ ≤ M := by
  have h₁ := h (EuclideanSpace.single j 1) (by simp)
  have h₂ : ‖I * fderiv ℝ χ z (I • EuclideanSpace.single j 1)‖ ≤ M := by
    rw [norm_mul, norm_I, one_mul]
    exact h _ (by simp [norm_smul])
  have h₃ : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
  constructor
  · rw [wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, norm_mul, h₃]
    linarith [(norm_sub_le _ _).trans (add_le_add h₁ h₂)]
  · rw [conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, norm_mul, h₃]
    linarith [(norm_add_le _ _).trans (add_le_add h₁ h₂)]

/-- Cut-off functions equal to `1` on `B(0, k + 1)` with derivatives `O(1 / (k + 1))`. -/
private theorem exists_cutoff_seq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ χ : ℕ → EuclideanSpace ℂ ι → ℂ,
      (∀ k, ContDiff ℝ 2 (χ k)) ∧ (∀ k, HasCompactSupport (χ k)) ∧ (∀ k z, ‖χ k z‖ ≤ 1) ∧
      (∀ (k : ℕ) z, ‖z‖ ≤ k + 1 → χ k z = 1) ∧
      (∀ (k : ℕ) z j, ‖wirtingerDeriv (χ k) z (EuclideanSpace.single j 1)‖ ≤ C / (k + 1)) ∧
      ∀ (k : ℕ) z j, ‖conjWirtingerDeriv (χ k) z (EuclideanSpace.single j 1)‖ ≤ C / (k + 1) := by
  let f : ContDiffBump (0 : EuclideanSpace ℂ ι) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ 2 f := f.contDiff
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set χ : ℕ → EuclideanSpace ℂ ι → ℂ := fun k z ↦ (f (((k : ℝ) + 1)⁻¹ • z) : ℂ) with hχ
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k ↦ by positivity
  have hD : ∀ (k : ℕ) z w, ‖w‖ = 1 → ‖fderiv ℝ (χ k) z w‖ ≤ C / (k + 1) := by
    intro k z w hw
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℂ ι ↦ ((k : ℝ) + 1)⁻¹ • z)
        (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) z :=
      (hasFDerivAt_id z).const_smul (((k : ℝ) + 1)⁻¹)
    have h : HasFDerivAt (χ k) (ofRealCLM.comp ((fderiv ℝ f (((k : ℝ) + 1)⁻¹ • z)).comp
        (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)))) z :=
      ofRealCLM.hasFDerivAt.comp z
        ((hf.differentiable (by simp) _).hasFDerivAt.comp z h1)
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, ofRealCLM_apply, norm_smul, norm_real]
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hk k).le), inv_mul_eq_div]
    gcongr
    exact ((fderiv ℝ f _).le_opNorm w).trans (by rw [hw, mul_one]; exact hC _)
  refine ⟨C, hC0, χ, fun k ↦ ?_, fun k ↦ ?_, fun k z ↦ ?_, fun k z hz ↦ ?_,
    fun k z j ↦ ?_, fun k z j ↦ ?_⟩
  · exact ofRealCLM.contDiff.comp (hf.comp (contDiff_const_smul _))
  · exact (f.hasCompactSupport.comp_smul (inv_ne_zero (hk k).ne')).comp_left ofReal_zero
  · rw [hχ, norm_real, Real.norm_of_nonneg f.nonneg]; exact f.le_one
  · rw [hχ]
    dsimp only
    rw [f.one_of_mem_closedBall, ofReal_one]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hk k).le),
      inv_mul_le_iff₀ (hk k)]
    simpa [f] using hz
  · exact (norm_wirtingerDeriv_single_le (hD k z) j).1
  · exact (norm_wirtingerDeriv_single_le (hD k z) j).2

/-- `∂̄ⱼ (e^{φ} v̄) = e^{φ} conj (∂ⱼv + v ∂ⱼφ)`. -/
private theorem conjWirtingerDeriv_exp_mul_conj {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {v : EuclideanSpace ℂ ι → ℂ} (hv : ContDiff ℝ 2 v)
    (z : EuclideanSpace ℂ ι) (j : ι) :
    conjWirtingerDeriv (fun x ↦ (Real.exp (φ x) : ℂ) * conj (v x)) z
        (EuclideanSpace.single j 1) =
      (Real.exp (φ z) : ℂ) * conj (wirtingerDeriv v z (EuclideanSpace.single j 1) +
        v z * wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1)) := by
  have he : HasFDerivAt (fun x ↦ (Real.exp (φ x) : ℂ))
      (ofRealCLM.comp (Real.exp (φ z) • fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt.exp)
  have hc : HasFDerivAt (fun x ↦ conj (v x)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ v z)) z :=
    conjCLE.hasFDerivAt.comp z (hv.differentiable (by simp) z).hasFDerivAt
  have hφc : HasFDerivAt (fun x ↦ (φ x : ℂ)) (ofRealCLM.comp (fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hφ.differentiable (by simp) z).hasFDerivAt
  have hm : HasFDerivAt (fun x ↦ (Real.exp (φ x) : ℂ) * conj (v x)) _ z := he.mul hc
  rw [conjWirtingerDeriv_apply, wirtingerDeriv_apply, wirtingerDeriv_apply, hm.fderiv,
    hφc.fderiv]
  simp [map_ofNat]
  ring

/-- The weak equation `δβ = b` without the weight: `-∑ ∂ⱼβⱼ = b - ∑ (∂ⱼφ) βⱼ`. -/
private theorem weak_dbarAdj_unweighted {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (hβ : ∀ j, LocallyIntegrable (β j) volume) (hb : LocallyIntegrable b volume)
    (hδ : ∀ w : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        ∫ z, w z * conj (b z) * Real.exp (-φ z))
    {v : EuclideanSpace ℂ ι → ℂ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z =
      ∫ z, v z * (b z - ∑ j,
        wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z) := by
  set w : EuclideanSpace ℂ ι → ℂ := fun x ↦ (Real.exp (φ x) : ℂ) * conj (v x)
  have hw : ContDiff ℝ 2 w :=
    (ofRealCLM.contDiff.comp hφ.exp).mul (conjCLE.contDiff.comp hv)
  have hwc : HasCompactSupport w := (hvc.comp_left (map_zero conj)).mul_left
  have hexp : ∀ z, (Real.exp (φ z) : ℂ) * Real.exp (-φ z) = 1 := fun z ↦
    ofReal_exp_mul_exp_neg (φ z)
  have hdw (z : EuclideanSpace ℂ ι) (j : ι) :
      conjWirtingerDeriv w z (EuclideanSpace.single j 1) =
        (Real.exp (φ z) : ℂ) * conj (wirtingerDeriv v z (EuclideanSpace.single j 1) +
          v z * wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1)) :=
    conjWirtingerDeriv_exp_mul_conj hφ hv z j
  have h := hδ w hw hwc
  have h1 (z : EuclideanSpace ℂ ι) :
      (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        conj (∑ j, (wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z +
          v z * (wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z))) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdw, ← mul_assoc (v z), ← add_mul, map_mul]
    linear_combination (conj (wirtingerDeriv v z (EuclideanSpace.single j 1) +
        v z * wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1)) *
      conj (β j z)) * hexp z
  have h2 : ∀ z, w z * conj (b z) * Real.exp (-φ z) = conj (v z * b z) := by
    intro z
    rw [map_mul]
    linear_combination (conj (v z) * conj (b z)) * hexp z
  simp only [h1, h2, integral_conj] at h
  have h3 := (starRingEnd ℂ).injective h
  have hdv (j : ι) :
      Integrable fun z ↦ wirtingerDeriv v z (EuclideanSpace.single j 1) * β j z := by
    simpa only [smul_eq_mul] using (hβ j).integrable_smul_left_of_hasCompactSupport
      ((hv.of_le one_le_two).continuous_wirtingerDeriv_apply (EuclideanSpace.single j 1))
      (hasCompactSupport_wirtingerDeriv_apply hvc _)
  have hφβ : ∀ j : ι, Integrable fun z ↦
      v z * (wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z) := by
    intro j
    have h := (hβ j).integrable_smul_left_of_hasCompactSupport
      (g := fun z ↦ v z * wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1))
      (hv.continuous.mul (continuous_wirtingerDeriv_ofReal hφ _)) hvc.mul_right
    simpa only [smul_eq_mul, mul_assoc] using h
  have hvb : Integrable fun z ↦ v z * b z := by
    simpa only [smul_eq_mul] using
      hb.integrable_smul_left_of_hasCompactSupport hv.continuous hvc
  simp only [Finset.sum_add_distrib] at h3
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hdv j)
    (integrable_finsetSum _ fun j _ ↦ hφβ j)] at h3
  simp only [mul_sub, Finset.mul_sum]
  rw [integral_sub hvb (integrable_finsetSum _ fun j _ ↦ hφβ j), ← h3, add_sub_cancel_right]

/-- The right hand side `b - ∑ (∂ⱼφ) βⱼ` of the unweighted equation is locally integrable. -/
private theorem locallyIntegrable_sub_sum_wirtingerDeriv_mul
    {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ) {β : ι → EuclideanSpace ℂ ι → ℂ}
    {b : EuclideanSpace ℂ ι → ℂ} (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hb : LocallyIntegrable b volume) :
    LocallyIntegrable fun z ↦ b z - ∑ j,
      wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z :=
  hb.sub (locallyIntegrable_finsetSum _ fun j _ ↦ locallyIntegrableOn_univ.1
    (((hβ j).locallyIntegrableOn univ).continuousOn_mul
      (continuous_wirtingerDeriv_ofReal hφ _).continuousOn isOpen_univ.isLocallyClosed))

/-- The equation for `δ(χβ)`. -/
private theorem weak_delta_cutoff {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (hβ : ∀ j, LocallyIntegrable (β j) volume) (hb : LocallyIntegrable b volume)
    (hδ : ∀ w : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        ∫ z, w z * conj (b z) * Real.exp (-φ z))
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    {v : EuclideanSpace ℂ ι → ℂ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ z, ∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * (χ z * β j z) =
      ∫ z, v z * ((χ z * b z - ∑ j, wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z) -
        ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
          (χ z * β j z)) :=
          by
  have h := weak_dbarAdj_unweighted hφ hβ hb hδ (v := fun z ↦ χ z * v z) (hχ.mul hv) hχc.mul_right
  have hmul (z : EuclideanSpace ℂ ι) (j : ι) :
      wirtingerDeriv (fun z ↦ χ z * v z) z (EuclideanSpace.single j 1) =
        χ z * wirtingerDeriv v z (EuclideanSpace.single j 1) +
          v z * wirtingerDeriv χ z (EuclideanSpace.single j 1) := by
    have h1 := (hχ.differentiable (by simp) z).hasFDerivAt.mul
      (hv.differentiable (by simp) z).hasFDerivAt
    rw [wirtingerDeriv_apply, wirtingerDeriv_apply, wirtingerDeriv_apply,
      HasFDerivAt.fderiv (f := fun z ↦ χ z * v z) h1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hint (j : ι) :
      Integrable fun z ↦ v z * (wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z) := by
    simpa only [smul_eq_mul, mul_assoc, Pi.mul_apply] using
      (hβ j).integrable_smul_left_of_hasCompactSupport
        (hv.continuous.mul ((hχ.of_le one_le_two).continuous_wirtingerDeriv_apply
          (EuclideanSpace.single j 1)))
        hvc.mul_right
  have hint' (j : ι) :
      Integrable fun z ↦ wirtingerDeriv v z (EuclideanSpace.single j 1) * (χ z * β j z) := by
    simpa only [smul_eq_mul, mul_assoc, Pi.mul_apply] using
      (hβ j).integrable_smul_left_of_hasCompactSupport
        (((hv.of_le one_le_two).continuous_wirtingerDeriv_apply (EuclideanSpace.single j 1)).mul
          hχ.continuous)
        hχc.mul_left
  have hsplit (z : EuclideanSpace ℂ ι) :
      ∑ j, wirtingerDeriv (fun z ↦ χ z * v z) z (EuclideanSpace.single j 1) * β j z =
        (∑ j, wirtingerDeriv v z (EuclideanSpace.single j 1) * (χ z * β j z)) +
          ∑ j, v z * (wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hmul]; ring
  simp only [hsplit] at h
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hint' j)
    (integrable_finsetSum _ fun j _ ↦ hint j)] at h
  rw [eq_sub_of_add_eq h]
  have hrhs (z : EuclideanSpace ℂ ι) :
      v z * ((χ z * b z - ∑ j, wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z) -
          ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
            (χ z * β j z)) =
        χ z * v z * (b z - ∑ j,
            wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z) -
          ∑ j, v z * (wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z) := by
    have e : ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) *
          (χ z * β j z) =
        χ z * ∑ j,
          wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, ← Finset.mul_sum]
    ring
  simp only [hrhs]
  have hA : Integrable fun z ↦ χ z * v z * (b z - ∑ j,
      wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * β j z) := by
    have h1 := locallyIntegrable_sub_sum_wirtingerDeriv_mul hφ hβ hb
    exact h1.integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul hv.continuous)
      hχc.mul_right
  rw [integral_sub hA (integrable_finsetSum _ fun j _ ↦ hint j)]

/-- The curl of `χβ`, for a weakly closed `β`. -/
private theorem weak_curl_cutoff {β : ι → EuclideanSpace ℂ ι → ℂ} {i j : ι}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hcl : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      ∫ z, (β j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0)
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    {v : EuclideanSpace ℂ ι → ℂ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ z, (χ z * β j z * conjWirtingerDeriv v z (EuclideanSpace.single i 1) -
        χ z * β i z * conjWirtingerDeriv v z (EuclideanSpace.single j 1)) =
      -∫ z, v z * (conjWirtingerDeriv χ z (EuclideanSpace.single i 1) * β j z -
        conjWirtingerDeriv χ z (EuclideanSpace.single j 1) * β i z) := by
  have h := hcl (fun z ↦ χ z * v z) (hχ.mul hv) hχc.mul_right
  have hmul (z : EuclideanSpace ℂ ι) (l : ι) :
      conjWirtingerDeriv (fun z ↦ χ z * v z) z (EuclideanSpace.single l 1) =
        χ z * conjWirtingerDeriv v z (EuclideanSpace.single l 1) +
          v z * conjWirtingerDeriv χ z (EuclideanSpace.single l 1) := by
    rw [conjWirtingerDeriv_fun_mul (hχ.differentiable (by simp) z)
      (hv.differentiable (by simp) z)]
    rfl
  have hcont : ∀ (u : EuclideanSpace ℂ ι → ℂ), ContDiff ℝ 2 u → ∀ l : ι,
      Continuous fun z ↦ conjWirtingerDeriv u z (EuclideanSpace.single l 1) := fun u hu l ↦
    (hu.of_le one_le_two).continuous_conjWirtingerDeriv_apply _
  have hint : ∀ (a : EuclideanSpace ℂ ι → ℂ), Continuous a → HasCompactSupport a → ∀ l,
      Integrable fun z ↦ a z * β l z := fun a ha hac l ↦ by
    simpa only [smul_eq_mul] using (hβ l).integrable_smul_left_of_hasCompactSupport ha hac
  have hA : ∀ l m : ι,
      Integrable fun z ↦ χ z * β m z * conjWirtingerDeriv v z (EuclideanSpace.single l 1) :=
    fun l m ↦ (hint (fun z ↦ χ z * conjWirtingerDeriv v z (EuclideanSpace.single l 1))
      (hχ.continuous.mul (hcont v hv l)) hχc.mul_right m).congr (.of_forall fun z ↦ by ring)
  have hB : ∀ l m : ι,
      Integrable fun z ↦ v z * (conjWirtingerDeriv χ z (EuclideanSpace.single l 1) * β m z) :=
    fun l m ↦ (hint (fun z ↦ v z * conjWirtingerDeriv χ z (EuclideanSpace.single l 1))
      (hv.continuous.mul (hcont χ hχ l)) hvc.mul_right m).congr (.of_forall fun z ↦ by ring)
  have hsplit (z : EuclideanSpace ℂ ι) :
      β j z * conjWirtingerDeriv (fun z ↦ χ z * v z) z (EuclideanSpace.single i 1) -
          β i z * conjWirtingerDeriv (fun z ↦ χ z * v z) z (EuclideanSpace.single j 1) =
        (χ z * β j z * conjWirtingerDeriv v z (EuclideanSpace.single i 1) -
            χ z * β i z * conjWirtingerDeriv v z (EuclideanSpace.single j 1)) +
          (v z * (conjWirtingerDeriv χ z (EuclideanSpace.single i 1) * β j z) -
            v z * (conjWirtingerDeriv χ z (EuclideanSpace.single j 1) * β i z)) := by
    rw [hmul, hmul]; ring
  simp only [hsplit] at h
  rw [integral_add] at h
  · rw [eq_neg_of_add_eq_zero_left h]
    simp only [mul_sub]
  · exact (hA i j).sub (hA j i)
  · exact (hB i j).sub (hB j i)

/-- The estimate for the cut-off `χβ` of a weakly closed form `β` with `δβ = b`. -/
private theorem estimate_cutoff {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ}
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re) {β : ι → EuclideanSpace ℂ ι → ℂ}
    {b : EuclideanSpace ℂ ι → ℂ} (hβ : ∀ j, MemLp (β j) 2 (wMeas φ)) (hb : MemLp b 2 (wMeas φ))
    (hcl : ∀ i j, ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      ∫ z, (β j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0)
    (hδ : ∀ w : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        ∫ z, w z * conj (b z) * Real.exp (-φ z))
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) :
    c * ∫ z, (∑ j, ‖χ z * β j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖χ z * b z - ∑ j, wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z‖ ^ 2 *
          Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖conjWirtingerDeriv χ z (EuclideanSpace.single i 1) * β j z -
          conjWirtingerDeriv χ z (EuclideanSpace.single j 1) * β i z‖ ^ 2) *
            Real.exp (-φ z)) / 2            := by
  have hφc := hφ.continuous
  have hβl : ∀ j, LocallyIntegrable (β j) volume := fun j ↦
    locallyIntegrable_of_wMeas hφc (hβ j)
  have hdc : ∀ j : ι, Continuous fun z ↦ wirtingerDeriv χ z (EuclideanSpace.single j 1) := fun j ↦
    (hχ.of_le one_le_two).continuous_wirtingerDeriv_apply _
  have hdbc : ∀ j : ι, Continuous fun z ↦ conjWirtingerDeriv χ z (EuclideanSpace.single j 1) :=
    fun j ↦ (hχ.of_le one_le_two).continuous_conjWirtingerDeriv_apply _
  have hds : ∀ j : ι, HasCompactSupport fun z ↦ wirtingerDeriv χ z (EuclideanSpace.single j 1) :=
    fun j ↦ hasCompactSupport_wirtingerDeriv_apply hχc _
  have hdbs : ∀ j : ι,
      HasCompactSupport fun z ↦ conjWirtingerDeriv χ z (EuclideanSpace.single j 1) :=
    fun j ↦ hasCompactSupport_conjWirtingerDeriv_apply hχc _
  have hmem : ∀ (a : EuclideanSpace ℂ ι → ℂ), Continuous a → HasCompactSupport a → ∀ j,
      MemLp (fun z ↦ a z * β j z) 2 volume := fun a ha hac j ↦
    memLp_mul_of_wMeas hφc (hβ j) ha hac
  refine mul_integral_norm_sq_le_of_hasCompactSupport hφ hc (β := fun j z ↦ χ z * β j z)
    (b := fun z ↦ χ z * b z - ∑ j, wirtingerDeriv χ z (EuclideanSpace.single j 1) * β j z)
    (θ := fun i j z ↦ conjWirtingerDeriv χ z (EuclideanSpace.single i 1) * β j z -
      conjWirtingerDeriv χ z (EuclideanSpace.single j 1) * β i z)
    (fun j ↦ hmem χ hχ.continuous hχc j) (fun j ↦ hχc.mul_right)
    ((memLp_mul_of_wMeas hφc hb hχ.continuous hχc).sub
      (memLp_finsetSum _ fun j _ ↦ hmem _ (hdc j) (hds j) j)) ?_
    (fun i j ↦ (hmem _ (hdbc i) (hdbs i) j).sub (hmem _ (hdbc j) (hdbs j) i))
    (fun i j ↦ ((hdbs i).mul_right).sub ((hdbs j).mul_right)) ?_ ?_
  · refine HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun z hz ↦ ?_
    by_contra h
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h, wirtingerDeriv_apply,
      fderiv_of_notMem_tsupport ℝ h])
  · intro v hv hvc
    exact weak_delta_cutoff hφ hβl (locallyIntegrable_of_wMeas hφc hb) hδ hχ hχc hv hvc
  · intro i j v hv hvc
    exact weak_curl_cutoff hβl (hcl i j) hχ hχc hv hvc

/-- The weighted norm of `δ(χₖβ) = χₖ b - ∑ (∂ⱼχₖ) βⱼ` tends to that of `b`. -/
private theorem tendsto_integral_cutoff_adjoint {φ : EuclideanSpace ℂ ι → ℝ} (hφc : Continuous φ)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (hβ : ∀ j, MemLp (β j) 2 (wMeas φ)) (hb : MemLp b 2 (wMeas φ)) {C : ℝ} (hC : 0 ≤ C)
    {χ : ℕ → EuclideanSpace ℂ ι → ℂ} (hχs : ∀ k, ContDiff ℝ 2 (χ k)) (hχ1 : ∀ k z, ‖χ k z‖ ≤ 1)
    (hdχ : ∀ (k : ℕ) z j, ‖wirtingerDeriv (χ k) z (EuclideanSpace.single j 1)‖ ≤ C / (k + 1))
    (hχlim : ∀ z, ∀ᶠ k : ℕ in atTop, χ k z = 1) :
    Tendsto (fun k ↦ ∫ z, ‖χ k z * b z -
        ∑ j, wirtingerDeriv (χ k) z (EuclideanSpace.single j 1) * β j z‖ ^ 2 * Real.exp (-φ z))
      atTop (𝓝 (∫ z, ‖b z‖ ^ 2 * Real.exp (-φ z))) := by
  have hmeas {u : EuclideanSpace ℂ ι → ℂ} (hu : MemLp u 2 (wMeas φ)) :=
    aestronglyMeasurable_of_wMeas hφc hu
  have hzero := tendsto_div_natCast_add_one C
  set M : EuclideanSpace ℂ ι → ℝ := fun z ↦ ‖b z‖ + C * ∑ j, ‖β j z‖
  have hM : MemLp M 2 (wMeas φ) :=
    hb.norm.add ((memLp_finsetSum _ fun j _ ↦ (hβ j).norm).const_mul C)
  have hMi : Integrable fun z ↦ M z ^ 2 * Real.exp (-φ z) := by
    have h := (memLp_two_wMeas_iff hφc (hM.aestronglyMeasurable.mono_ac
      (volume_ac_wMeas hφc))).1 hM
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hsmall (k : ℕ) (z : EuclideanSpace ℂ ι) :
      ‖∑ j, wirtingerDeriv (χ k) z (EuclideanSpace.single j 1) * β j z‖ ≤
        C / (k + 1) * ∑ j, ‖β j z‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hdχ k z j) (norm_nonneg _)
  refine tendsto_integral_of_dominated_convergence (fun z ↦ M z ^ 2 * Real.exp (-φ z))
    (fun k ↦ ?_) hMi (fun k ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
  · refine AEStronglyMeasurable.mul ?_ (Continuous.aestronglyMeasurable (by fun_prop))
    refine ((((hχs k).continuous.aestronglyMeasurable.mul (hmeas hb)).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_)).norm.pow 2)
    have hd := ((hχs k).of_le one_le_two).continuous_wirtingerDeriv_apply
      (EuclideanSpace.single j 1)
    exact hd.aestronglyMeasurable.mul (hmeas (hβ j))
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((hsmall k z).trans ?_))
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k z)
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      exact div_le_self hC (le_add_of_nonneg_left (Nat.cast_nonneg k))
  · have h0 : Tendsto (fun k ↦ ∑ j, wirtingerDeriv (χ k) z (EuclideanSpace.single j 1) * β j z)
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ hsmall k z) (by simpa using hzero.mul_const (∑ j, ‖β j z‖))
    have h1 : Tendsto (fun k ↦ χ k z * b z) atTop (𝓝 (b z)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hχlim z] with k hk
        rw [hk, one_mul])
    have h2 := ((h1.sub h0).norm.pow 2).mul_const (Real.exp (-φ z))
    rwa [sub_zero] at h2

/-- The weighted norm of the curl `∂̄χₖ ∧ β` tends to `0`. -/
private theorem tendsto_integral_cutoff_curl {φ : EuclideanSpace ℂ ι → ℝ}
    {β : ι → EuclideanSpace ℂ ι → ℂ}
    (hSi : Integrable fun z ↦ (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z)) {C : ℝ}
    {χ : ℕ → EuclideanSpace ℂ ι → ℂ}
    (hdbχ : ∀ (k : ℕ) z j,
      ‖conjWirtingerDeriv (χ k) z (EuclideanSpace.single j 1)‖ ≤ C / (k + 1)) :
    Tendsto (fun k ↦ ∫ z,
        (∑ i, ∑ j, ‖conjWirtingerDeriv (χ k) z (EuclideanSpace.single i 1) * β j z -
          conjWirtingerDeriv (χ k) z (EuclideanSpace.single j 1) * β i z‖ ^ 2) * Real.exp (-φ z))
      atTop (𝓝 0) := by
  have hzero := tendsto_div_natCast_add_one C
  set S : EuclideanSpace ℂ ι → ℝ := fun z ↦ (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z) with hS
  set T : ℕ → ℝ := fun k ↦ ∫ z,
    (∑ i, ∑ j, ‖conjWirtingerDeriv (χ k) z (EuclideanSpace.single i 1) * β j z -
      conjWirtingerDeriv (χ k) z (EuclideanSpace.single j 1) * β i z‖ ^ 2) * Real.exp (-φ z)
  change Tendsto T atTop (𝓝 0)
  have hbound : ∀ k : ℕ, T k ≤ (C / (k + 1)) ^ 2 * (4 * Fintype.card ι * ∫ z, S z) := by
    intro k
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le)
      ((hSi.const_mul _).const_mul _) (.of_forall fun z ↦ ?_)
    simp only [hS, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (sum_sq_curl_le (fun i ↦ hdbχ k z i) fun j ↦ β j z).trans_eq (by ring)
  refine squeeze_zero (fun k ↦ integral_nonneg fun z ↦ mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le)
    hbound ?_
  simpa using (hzero.pow 2).mul_const (4 * Fintype.card ι * ∫ z, S z)

/-- The basic estimate for weakly closed forms in `L²(e^{-φ} dV)`. -/
private theorem weak_estimate_wMeas {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (hβ : ∀ j, MemLp (β j) 2 (wMeas φ)) (hb : MemLp b 2 (wMeas φ))
    (hcl : ∀ i j, ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      ∫ z, (β j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0)
    (hδ : ∀ w : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        ∫ z, w z * conj (b z) * Real.exp (-φ z)) :
    c * ∫ z, (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z) ≤ ∫ z, ‖b z‖ ^ 2 * Real.exp (-φ z) := by
  have hφc := hφ.continuous
  obtain ⟨C, hC, χ, hχs, hχc, hχ1, hχe, hdχ, hdbχ⟩ := exists_cutoff_seq ι
  have hw : ∀ u : EuclideanSpace ℂ ι → ℂ, MemLp u 2 (wMeas φ) →
      Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z) := fun u hu ↦
    (memLp_two_wMeas_iff hφc (hu.aestronglyMeasurable.mono_ac (volume_ac_wMeas hφc))).1 hu
  have hSi : Integrable fun z ↦ (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ ↦ hw _ (hβ j)
  have hχlim : ∀ z, ∀ᶠ k : ℕ in atTop, χ k z = 1 := fun z ↦ by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖] with k hk
    exact hχe k z (hk.trans (le_add_of_nonneg_right zero_le_one))
  have h := le_of_tendsto_of_tendsto'
    ((tendsto_integral_cutoff_sq hφc hβ hSi (fun k ↦ (hχs k).continuous) hχ1 hχlim).const_mul c)
    ((tendsto_integral_cutoff_adjoint hφc hβ hb hC hχs hχ1 hdχ hχlim).add
      ((tendsto_integral_cutoff_curl hSi hdbχ).div_const 2))
    fun k ↦ estimate_cutoff hφ hc hβ hb hcl hδ (hχs k) (hχc k)
  rwa [zero_div, add_zero] at h

/-- **The basic estimate for weakly closed forms.** Let `φ` be `C²` with Levi form at least
`c ‖v‖²`, where `c` is any real number. Let `β` be a `(0,1)`-form with coefficients in
`L²(e^{-φ})` which is `∂̄`-closed in the sense of distributions, and let `b ∈ L²(e^{-φ})` be its
weak adjoint, `∫ ⟨∂̄w, β⟩ e^{-φ} = ∫ w b̄ e^{-φ}`. Both equations are asked only for smooth
compactly supported test functions (they then hold for `C¹` ones). Then
`c ∫ |β|² e^{-φ} ≤ ∫ |b|² e^{-φ}`. -/
theorem mul_integral_norm_sq_le_integral_norm_sq_of_weak_dbarAdj {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {β : ι → EuclideanSpace ℂ ι → ℂ} {b : EuclideanSpace ℂ ι → ℂ}
    (hβm : ∀ j, AEStronglyMeasurable (β j) volume)
    (hβ : ∀ j, Integrable fun z ↦ ‖β j z‖ ^ 2 * Real.exp (-φ z))
    (hbm : AEStronglyMeasurable b volume) (hb : Integrable fun z ↦ ‖b z‖ ^ 2 * Real.exp (-φ z))
    (hcl : ∀ i j, ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, (β j z * conjWirtingerDeriv χ z (EuclideanSpace.single i 1) -
        β i z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) = 0)
    (hδ : ∀ w : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (EuclideanSpace.single j 1) * conj (β j z)) *
          Real.exp (-φ z) =
        ∫ z, w z * conj (b z) * Real.exp (-φ z)) :
    c * ∫ z, (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z) ≤ ∫ z, ‖b z‖ ^ 2 * Real.exp (-φ z) := by
  have hβL (j : ι) := (memLp_two_wMeas_iff hφ.continuous (hβm j)).2 (hβ j)
  have hbL := (memLp_two_wMeas_iff hφ.continuous hbm).2 hb
  have hβl (j : ι) := locallyIntegrable_of_wMeas hφ.continuous (hβL j)
  have hE : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp hφ.continuous.neg.rexp
  have hconj {d : EuclideanSpace ℂ ι → ℂ} (hd : MemLp d 2 (wMeas φ)) :
      LocallyIntegrable (fun z ↦ conj (d z) * (Real.exp (-φ z) : ℂ)) volume := by
    have h := locallyIntegrable_of_wMeas hφ.continuous hd.star
    exact locallyIntegrable_iff.2 fun K hK ↦
      (h.integrableOn_isCompact hK).mul_continuousOn hE.continuousOn hK
  refine weak_estimate_wMeas hφ hc hβL hbL
    (fun i j χ hχ hχc ↦
      weak_curl_contDiff_one (hβl j) (hβl i) (hcl i j) (hχ.of_le one_le_two) hχc)
    fun w hw hwc ↦ ?_
  have h := integral_sum_conjWirtingerDeriv_mul_eq_of_forall_contDiff
    (v := fun j : ι ↦ EuclideanSpace.single j 1) (fun j ↦ hconj (hβL j)) (hconj hbL)
    (fun χ hχ hχc ↦ by simpa only [Finset.sum_mul, mul_assoc] using hδ χ hχ hχc)
    (hw.of_le one_le_two) hwc
  simpa only [Finset.sum_mul, mul_assoc] using h

end AnalysisToolkit
