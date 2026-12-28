/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Basic
public import AnalysisToolkit.Complex.Wirtinger.IntegrationByParts
public import TauCeti.Analysis.Normed.Operator.Extend
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# From an a priori inequality to a weak solution of `∂̄u = g`

## Main results

* `AnalysisToolkit.exists_inner_eq_of_norm_le`: a functional `ℓ` with `‖ℓ d‖ ≤ C ‖A d‖`, for a
  linear map `A` into a Hilbert space, is `ℓ d = ⟪u, A d⟫` with `‖u‖ ≤ C`.
* `AnalysisToolkit.exists_isWeakDbarSol_of_forall_setLIntegral_le`: if
  `∫_Ω |γ|² / K ≤ ∫_Ω |∂̄γ|² / w` for all test functions `γ` on `Ω` and `∫_Ω |g|² K < ∞`, then
  `∂̄U = g` has a weak solution on `Ω` with
  `∫_Ω |U|² w ≤ ∫_Ω |g|² K`.

**Provenance.** `BeurlingInterpolation/Dbar/Duality.lean` of MR2218984, first written for
MR1655834 (same author, Apache-2.0). The test functions are now Mathlib's `𝓓(Ω, ℂ)`, the
factorization of the functional is Tau Ceti's `LinearMap.exists_comp_eq_of_norm_le`, and local
integrability of the solution comes from Tau Ceti's `MemLp.locallyIntegrableOn`.
-/

public section

open MeasureTheory Set Complex TopologicalSpace
open scoped ENNReal ComplexConjugate Distributions InnerProductSpace

namespace AnalysisToolkit

/-- **Riesz representation through an operator**: if a linear functional `ℓ` satisfies
`‖ℓ d‖ ≤ C ‖A d‖`, where `A` is a linear map into a Hilbert space, then `ℓ d = ⟪u, A d⟫` for a
vector `u` with `‖u‖ ≤ C`. -/
theorem exists_inner_eq_of_norm_le {𝕜 D H : Type*} [RCLike 𝕜] [AddCommGroup D] [Module 𝕜 D]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : D →ₗ[𝕜] H)
    (ℓ : D →ₗ[𝕜] 𝕜) {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖ℓ d‖ ≤ C * ‖A d‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ d, ℓ d = ⟪u, A d⟫_𝕜 := by
  obtain ⟨g, hgA, hg⟩ := ℓ.exists_comp_eq_of_norm_le A hC h
  refine ⟨(InnerProductSpace.toDual 𝕜 H).symm g, by simpa using hg, fun d ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact congr($hgA d).symm

variable {Ω : Opens ℂ} {a b : ℂ → ℂ}

private theorem memLp_two_mul (ha : ContinuousOn a Ω) {β : ℂ → ℂ} (hβ : Continuous β)
    (hc : HasCompactSupport β) (hs : tsupport β ⊆ Ω) :
    MemLp (fun z ↦ a z * β z) 2 (volume.restrict Ω) :=
  ((ha.mul hβ.continuousOn).continuous_of_tsupport_subset Ω.isOpen
    (tsupport_mul_subset_right.trans hs)).memLp_of_hasCompactSupport hc.mul_left

private theorem memLp_two_mul_test (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    MemLp (fun z ↦ a z * γ z) 2 (volume.restrict Ω) :=
  memLp_two_mul ha γ.continuous γ.hasCompactSupport γ.tsupport_subset

private theorem memLp_two_mul_dbar_test (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    MemLp (fun z ↦ a z * dbar γ z) 2 (volume.restrict Ω) := by
  have hγ : ContDiff ℝ 2 γ := γ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  exact memLp_two_mul ha (continuous_dbar (hγ.of_le one_le_two))
    (hasCompactSupport_dbar γ.hasCompactSupport)
    ((tsupport_dbar_subset γ).trans γ.tsupport_subset)

/-- The operator `γ ↦ a γ` from the test functions on `Ω` to `L²(Ω)`. -/
private noncomputable def mulTest (ha : ContinuousOn a Ω) :
    𝓓(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℂ)) where
  toFun γ := (memLp_two_mul_test ha γ).toLp
  map_add' γ₁ γ₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ mul_add _ _ _)
  map_smul' c γ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ mul_left_comm _ _ _)

/-- The operator `γ ↦ a ∂̄γ` from the test functions on `Ω` to `L²(Ω)`. -/
private noncomputable def mulDbarTest (ha : ContinuousOn a Ω) :
    𝓓(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℂ)) where
  toFun γ := (memLp_two_mul_dbar_test ha γ).toLp
  map_add' γ₁ γ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    have h (γ : 𝓓(Ω, ℂ)) : DifferentiableAt ℝ γ z := γ.contDiff.differentiable (by simp) z
    change a z * dbar (fun w ↦ γ₁ w + γ₂ w) z = a z * dbar γ₁ z + a z * dbar γ₂ z
    rw [dbar_add (h γ₁) (h γ₂), mul_add]
  map_smul' c γ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    change a z * dbar (fun w ↦ c * γ w) z = c * (a z * dbar γ z)
    rw [dbar_const_mul, mul_left_comm]

private theorem coeFn_mulTest (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    mulTest ha γ =ᵐ[volume.restrict Ω] fun z ↦ a z * γ z :=
  (memLp_two_mul_test ha γ).coeFn_toLp

private theorem coeFn_mulDbarTest (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    mulDbarTest ha γ =ᵐ[volume.restrict Ω] fun z ↦ a z * dbar γ z :=
  (memLp_two_mul_dbar_test ha γ).coeFn_toLp

/-- The solution of the duality problem in normalized form: if `‖b γ‖ ≤ ‖a ∂̄γ‖` in `L²(Ω)` for all
test functions `γ`, then for `f ∈ L²(Ω)` there is `u` with `‖u‖ ≤ ‖f‖` and `∂̄(a u) = b f`. -/
private theorem exists_solution_of_norm_le (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω)
    (hab : ∀ γ : 𝓓(Ω, ℂ), eLpNorm (fun z ↦ b z * γ z) 2 (volume.restrict Ω) ≤
      eLpNorm (fun z ↦ a z * dbar γ z) 2 (volume.restrict Ω))
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : ℂ → ℂ, MemLp u 2 (volume.restrict Ω) ∧
      eLpNorm u 2 (volume.restrict Ω) ≤ eLpNorm f 2 (volume.restrict Ω) ∧
      ∀ γ : 𝓓(Ω, ℂ), ∫ z in Ω, a z * u z * dbar γ z = -∫ z in Ω, b z * f z * γ z := by
  -- The solution is `u = -conj u₀`, where `⟪u₀, a ∂̄γ⟫ = ⟪conj f, b γ⟫` for all `γ`.
  have hf' : MemLp (fun z ↦ conj (f z)) 2 (volume.restrict Ω) := hf.star
  set F := hf'.toLp
  obtain ⟨u₀, hu₀, hu⟩ := exists_inner_eq_of_norm_le (mulDbarTest ha)
    ((innerₛₗ ℂ F).comp (mulTest hb)) (norm_nonneg F) fun γ ↦ by
      refine (norm_inner_le_norm F (mulTest hb γ)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [mulTest, mulDbarTest, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      exact ENNReal.toReal_mono (memLp_two_mul_dbar_test ha γ).eLpNorm_ne_top (hab γ)
  have hum : MemLp (fun z ↦ -conj (u₀ z)) 2 (volume.restrict Ω) := (Lp.memLp u₀).star.neg
  refine ⟨_, hum, ?_, fun γ ↦ ?_⟩
  · calc eLpNorm (fun z ↦ -conj (u₀ z)) 2 (volume.restrict Ω)
        = eLpNorm (conj (u₀ : ℂ → ℂ)) 2 (volume.restrict Ω) := eLpNorm_neg _ _ _
      _ = eLpNorm u₀ 2 (volume.restrict Ω) := eLpNorm_conj _ _ _
      _ ≤ eLpNorm (conj f) 2 (volume.restrict Ω) := by
        rw [Lp.norm_def, Lp.norm_toLp] at hu₀
        exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) hf'.eLpNorm_ne_top).1 hu₀
      _ = eLpNorm f 2 (volume.restrict Ω) := eLpNorm_conj _ _ _
  have h := hu γ
  rw [LinearMap.comp_apply, innerₛₗ_apply_apply, L2.inner_def, L2.inner_def] at h
  have e₁ : ∫ z in Ω, ⟪F z, mulTest hb γ z⟫_ℂ = ∫ z in Ω, b z * f z * γ z := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulTest hb γ, hf'.coeFn_toLp] with z hz hz'
    rw [hz, hz', RCLike.inner_apply, conj_conj]
    ring
  have e₂ : ∫ z in Ω, ⟪u₀ z, mulDbarTest ha γ z⟫_ℂ =
      ∫ z in Ω, a z * dbar γ z * conj (u₀ z) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulDbarTest ha γ] with z hz
    rw [hz, RCLike.inner_apply]
  rw [← e₁, h, e₂, ← integral_neg]
  congr 1 with z
  ring

/-- The squared norm of `x / √v`. -/
private theorem enorm_inv_sqrt_mul_sq {v : ℝ} (hv : 0 < v) (x : ℂ) :
    ‖(((√v)⁻¹ : ℝ) : ℂ) * x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2 / v) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow, Real.sq_sqrt hv.le, div_eq_inv_mul]

/-- A measurable function with finite integral of its squared norm is in `L²`. -/
private theorem memLp_two_of_lintegral_enorm_sq_lt_top {f : ℂ → ℂ} {ν : Measure ℂ}
    (hf : AEStronglyMeasurable f ν) (h : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν < ∞) : MemLp f 2 ν := by
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm one_le_two]
  rw [← TauCeti.eLpNorm_two_sq_eq_lintegral hf] at h
  exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero

/-- A weak equation tested on `Ω` with functions supported in `Ω` is one on the whole plane. -/
private theorem integral_mul_dbar_eq_neg_of_setIntegral {Ω : Set ℂ} {U g α : ℂ → ℂ}
    (hs : tsupport α ⊆ Ω)
    (h : ∫ z in Ω, U z * dbar α z = -∫ z in Ω, g z * α z) :
    ∫ z, U z * dbar α z = -∫ z, g z * α z := by
  have hα0 {z : ℂ} (hz : z ∉ Ω) : z ∉ tsupport α := fun h ↦ hz (hs h)
  rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hα0 hz (tsupport_dbar_subset α h)],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun z ↦ g z * α z) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport (hα0 hz)]]

/-- **Duality for `∂̄` with weights.** Let `w`, `K` be continuous and positive on the open set `Ω`
and suppose that the a priori inequality `∫_Ω |γ|² / K ≤ ∫_Ω |∂̄γ|² / w` holds for every smooth
`γ` with compact support in `Ω`. Then for `g` with `∫_Ω |g|² K < ∞` the equation `∂̄U = g` has a
weak solution on `Ω` with `∫_Ω |U|² w ≤ ∫_Ω |g|² K`. Here `g` is assumed a.e. strongly measurable
on `Ω`. -/
theorem exists_isWeakDbarSol_of_forall_setLIntegral_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {w K : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hw0 : ∀ z ∈ Ω, 0 < w z)
    (hK : ContinuousOn K Ω) (hK0 : ∀ z ∈ Ω, 0 < K z)
    (hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / K z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z))
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgK : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) < ∞) :
    ∃ U : ℂ → ℂ, IsWeakDbarSol Ω U g ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * w z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) := by
  lift Ω to Opens ℂ using hΩ
  have hm : MeasurableSet (Ω : Set ℂ) := Ω.isOpen.measurableSet
  -- normalization: `a = w ^ (-1/2)`, `b = K ^ (-1/2)`, `f = K ^ (1/2) g`
  set a : ℂ → ℂ := fun z ↦ (((√(w z))⁻¹ : ℝ) : ℂ)
  set b : ℂ → ℂ := fun z ↦ (((√(K z))⁻¹ : ℝ) : ℂ)
  have hcont {v : ℂ → ℝ} (hv : ContinuousOn v Ω) (hv0 : ∀ z ∈ Ω, 0 < v z) :
      ContinuousOn (fun z ↦ (((√(v z))⁻¹ : ℝ) : ℂ)) Ω :=
    continuous_ofReal.comp_continuousOn
      (hv.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hv0 z hz)).ne')
  have ha : ContinuousOn a Ω := hcont hw hw0
  have hb : ContinuousOn b Ω := hcont hK hK0
  have hb0 : ∀ z ∈ Ω, b z ≠ 0 := fun z hz ↦
    ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hK0 z hz)).ne')
  set f : ℂ → ℂ := fun z ↦ (b z)⁻¹ * g z
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    ((hb.inv₀ hb0).aestronglyMeasurable hm).mul hg
  have hf2 : ∫⁻ z in Ω, ‖f z‖ₑ ^ 2 = ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) := by
    refine setLIntegral_congr_fun hm fun z hz ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [f, b, ofReal_inv, inv_inv, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (hK0 z hz).le, mul_comm (K z)]
  have hf : MemLp f 2 (volume.restrict Ω) := memLp_two_of_lintegral_enorm_sq_lt_top hfm (hf2 ▸ hgK)
  obtain ⟨u, hu, huf, hsol⟩ := exists_solution_of_norm_le ha hb (fun γ ↦ by
    have h₁ := memLp_two_mul_dbar_test ha γ
    have h₂ := memLp_two_mul_test hb γ
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, TauCeti.eLpNorm_two_sq_eq_lintegral
      h₂.aestronglyMeasurable, TauCeti.eLpNorm_two_sq_eq_lintegral h₁.aestronglyMeasurable,
      setLIntegral_congr_fun hm fun z hz ↦ enorm_inv_sqrt_mul_sq (hK0 z hz) (γ z),
      setLIntegral_congr_fun hm fun z hz ↦ enorm_inv_sqrt_mul_sq (hw0 z hz) (dbar γ z)]
    exact hAP γ γ.contDiff γ.hasCompactSupport γ.tsupport_subset) hf
  have hloc {c v : ℂ → ℂ} (hc : ContinuousOn c Ω) (hv : MemLp v 2 (volume.restrict Ω)) :
      LocallyIntegrableOn (fun z ↦ c z * v z) Ω :=
    (hv.locallyIntegrableOn one_le_two).continuousOn_mul hc Ω.isOpen.isLocallyClosed
  have hbf : ∀ z ∈ Ω, b z * f z = g z := fun z hz ↦ mul_inv_cancel_left₀ (hb0 z hz) _
  refine ⟨fun z ↦ a z * u z, ⟨hloc ha hu,
    (hloc hb hf).congr ((ae_restrict_mem hm).mono hbf), fun α hα hc hs ↦ ?_⟩, ?_⟩
  · refine integral_mul_dbar_eq_neg_of_setIntegral hs ?_
    refine (hsol ⟨α, hα, hc, hs⟩).trans (congr_arg Neg.neg (setIntegral_congr_fun hm fun z hz ↦ ?_))
    -- the right side is `b f` paired with the test function
    change b z * f z * α z = g z * α z
    rw [hbf z hz]
  · have hU : ∫⁻ z in Ω, ENNReal.ofReal (‖a z * u z‖ ^ 2 * w z) = ∫⁻ z in Ω, ‖u z‖ₑ ^ 2 := by
      refine setLIntegral_congr_fun hm fun z hz ↦ ?_
      rw [← ofReal_norm (u z), ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp only [a, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt (hw0 z hz).le]
      congr 1
      field_simp [(hw0 z hz).ne']
    rw [hU, ← hf2, ← TauCeti.eLpNorm_two_sq_eq_lintegral hu.aestronglyMeasurable,
      ← TauCeti.eLpNorm_two_sq_eq_lintegral hfm]
    exact pow_le_pow_left huf 2

end AnalysisToolkit
