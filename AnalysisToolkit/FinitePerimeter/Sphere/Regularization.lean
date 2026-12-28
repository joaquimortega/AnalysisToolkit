/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.WeakGradient
public import AnalysisToolkit.FinitePerimeter.Sphere.Averages
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Regularization on the sphere

The average over rotations near the identity converges in `L¹`, does not increase the energy, the
total variation, and gives the lower semicontinuity of the energy. In the
differentiability of the average, the rotation that moves a point is a reflection in a line.

**Provenance.** MR4805837, `LinearStatistics/SphereCalculus.lean` (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

open SphereRotation

/-- The ambient space `ℝ^{d+1}` of `𝕊^d`. -/
local notation "Amb" d:max => EuclideanSpace ℝ (Fin (d + 1))

/-- The orthogonal group `O(d+1)`. -/
local notation "Rot" d:max => unitary (Amb d →L[ℝ] Amb d)

/-- The normalized Haar measure of `O(d+1)`. -/
local notation "haarRot" d:max => TauCeti.haarProb (Rot d)

variable {d : ℕ}
/-- Jensen's inequality for the norm of an integral against a probability measure. -/
theorem eNorm_integral_rpow_le {α E : Type*} [MeasurableSpace α] {κ : Measure α}
    [IsProbabilityMeasure κ] [NormedAddCommGroup E] [NormedSpace ℝ E] (u : α → E) {p : ℝ}
    (hp : 1 ≤ p) : ‖∫ x, u x ∂κ‖ₑ ^ p ≤ ∫⁻ x, ‖u x‖ₑ ^ p ∂κ :=
  (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (zero_le_one.trans hp)).trans
    ((TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hp).trans_eq
      (by rw [measure_univ, ENNReal.one_rpow, one_mul]))

/-- The regularizations are of class `C¹`. -/
theorem isSphereC1_sphereRegularize {f : Sph d → ℝ} (hf : Integrable f (normSphereMeasure d))
    (n : ℕ) : IsSphereC1 (sphereRegularize f n) := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  set x₀ : Sph d := ⟨NormedSpace.normalize z₀, mem_sphere_zero_iff_norm.2
      (NormedSpace.norm_normalize hz₀)⟩
  set k : Rot d → ℝ := fun μ ↦ f (μ⁻¹ • x₀) with hk
  have hkint : Integrable k (haarRot d) := integrable_inv_smul hf x₀
  set q : Amb d → Amb d := fun z ↦ NormedSpace.normalize z + NormedSpace.normalize z₀
  have hq0 : q z₀ ≠ 0 := by
    have : q z₀ = (2 : ℝ) • (x₀ : Amb d) := by
      rw [two_smul]
    rw [this]
    exact smul_ne_zero two_ne_zero (ne_zero_of_mem_unit_sphere x₀)
  have hqs : ContDiffAt ℝ 1 q z₀ := (contDiffAt_normalize hz₀).add contDiffAt_const
  have hH := (contDiff_integral_rotationBump n hkint).contDiffAt.comp z₀
    (contDiffAt_lineReflection hqs hq0)
  refine (contDiffAt_const (c := (∫ ν : Rot d, rotationBump d n (ν : Amb d →L[ℝ] Amb d)
    ∂haarRot d)⁻¹)).mul hH |>.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz₀, hqs.continuousAt.eventually_ne hq0]
    with z hz hqz
  have hz' : z ≠ 0 := hz
  set x : Sph d := ⟨NormedSpace.normalize z, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize
      hz')⟩
  have hhom : sphereHomExt (sphereRegularize f n) z = sphereRegularize f n x := by
    rw [sphereHomExt, dite_eq_right hz']
    rfl
  rw [hhom, sphereRegularize]
  congr 1
  set Rz : Rot d := Unitary.linearIsometryEquiv.symm (ℝ ∙ q z).reflection
  have hRc : lineReflection (q z) = (Rz : Amb d →L[ℝ] Amb d) := lineReflection_eq _
  have hRx : Rz • x₀ = x := by
    refine Subtype.ext ?_
    change (Rz : Amb d →L[ℝ] Amb d) (NormedSpace.normalize z₀) = NormedSpace.normalize z
    rw [← hRc]
    exact lineReflection_add (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere x₀) hqz
  rw [← integral_mul_left_eq_self _ Rz, Function.comp_apply, hRc]
  refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
  have h1 : (Rz * μ)⁻¹ • x = μ⁻¹ • x₀ := by
    rw [mul_inv_rev, mul_smul, ← hRx, inv_smul_smul_rot]
  simp only [h1, hk]
  rfl

/-- The regularizations converge in `L¹`. -/
theorem tendsto_lintegral_sphereRegularize_sub {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d) atTop (𝓝 0) := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, Measurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  have heq : ∀ n, ∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d =
      ∫⁻ x, ‖sphereRegularize g n x - g x‖ₑ ∂normSphereMeasure d := fun n ↦ by
    refine lintegral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx, sphereRegularize_congr hfg]
  simp only [heq]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_forall_lintegral_inv_smul_sub_le hg hgm hε.ne'
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn
  have hm : Measurable fun q : Rot d × Sph d ↦ ‖g (q.1⁻¹ • q.2) - g q.2‖ₑ :=
    ((hgm.comp continuous_inv_smul.measurable).sub (hgm.comp measurable_snd)).eNorm
  calc ∫⁻ x, ‖sphereRegularize g n x - g x‖ₑ ∂normSphereMeasure d
      ≤ ∫⁻ x, ∫⁻ ν, ‖g (ν⁻¹ • x) - g x‖ₑ ∂rotationLaw d n ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ ?_
        have hi : Integrable (fun ν : Rot d ↦ g (ν⁻¹ • x)) (rotationLaw d n) :=
          integrable_rotationLaw (integrable_inv_smul hg x) n
        have e : sphereRegularize g n x - g x = ∫ ν, (g (ν⁻¹ • x) - g x) ∂rotationLaw d n := by
          rw [integral_sub hi (integrable_const _), sphereRegularize_eq]
          simp
        rw [e]
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ν, ∫⁻ x, ‖g (ν⁻¹ • x) - g x‖ₑ ∂normSphereMeasure d ∂rotationLaw d n :=
        lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ _, ε ∂rotationLaw d n := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_rotationLaw_norm_sub_one_lt d n] with ν hν
        exact h ν (hν.trans hn)
    _ = ε := by simp

/-- A weak gradient may be taken measurable and tangent everywhere. -/
private theorem exists_measurable_isSphereWeakGradient {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) :
    ∃ G₀ : Sph d → Amb d, StronglyMeasurable G₀ ∧ G =ᵐ[normSphereMeasure d] G₀ ∧
      IsSphereWeakGradient f G₀ := by
  have hGm := h.integrable_gradient.aestronglyMeasurable
  set M := hGm.mk G with hM
  set G₀ : Sph d → Amb d := fun x ↦ M x - ⟪M x, (x : Amb d)⟫_ℝ • (x : Amb d) with hG₀
  have hm : StronglyMeasurable G₀ := by
    have h1 : Measurable M := hGm.stronglyMeasurable_mk.measurable
    have h2 : Measurable fun x : Sph d ↦ ⟪M x, (x : Amb d)⟫_ℝ :=
      h1.inner (𝕜 := ℝ) measurable_subtypeVal
    exact (h1.sub (h2.smul measurable_subtypeVal)).stronglyMeasurable
  have hae : G =ᵐ[normSphereMeasure d] G₀ := by
    filter_upwards [hGm.ae_eq_mk] with x hx
    rw [← hM] at hx
    simp only [hG₀, ← hx, h.inner_eq_zero, zero_smul, sub_zero]
  refine ⟨G₀, hm, hae, h.integrable, h.integrable_gradient.congr hae, fun x ↦ ?_,
    fun φ hφ ht ↦ ?_⟩
  · simp only [hG₀, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    ring
  · rw [h.integral_mul_sphereDiv φ hφ ht]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

/-- The regularization of the gradient: `H(x) = 𝔼 ν G(ν⁻¹ x)`. -/
private def regGradient (G : Sph d → Amb d) (n : ℕ) (x : Sph d) : Amb d :=
  ∫ ν : Rot d, Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x)) ∂rotationLaw d n

private theorem stronglyMeasurable_rot_apply {G : Sph d → Amb d} (hG : StronglyMeasurable G) :
    StronglyMeasurable fun q : Rot d × Sph d ↦
      Unitary.linearIsometryEquiv q.1 (G (q.1⁻¹ • q.2)) := by
  have h : Continuous fun q : (Amb d →L[ℝ] Amb d) × Amb d ↦ q.1 q.2 :=
    continuous_fst.clm_apply continuous_snd
  exact h.comp_stronglyMeasurable
    ((continuous_subtypeVal.comp continuous_fst).stronglyMeasurable.prodMk
      (hG.comp_measurable continuous_inv_smul.measurable))

private theorem integrable_prod_rot_apply {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) (hGm : StronglyMeasurable G) (n : ℕ) :
    Integrable (fun q : Rot d × Sph d ↦ Unitary.linearIsometryEquiv q.1 (G (q.1⁻¹ • q.2)))
      ((rotationLaw d n).prod (normSphereMeasure d)) :=
  (integrable_prod_inv_smul hG hGm n).congr'
    (stronglyMeasurable_rot_apply hGm).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (LinearIsometryEquiv.norm_map _ _).symm)

private theorem isSphereWeakGradient_sphereRegularize {g : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient g G) (hgm : StronglyMeasurable g) (hGm : StronglyMeasurable G)
    (n : ℕ) : IsSphereWeakGradient (sphereRegularize g n) (regGradient G n) := by
  have hH := integrable_prod_rot_apply h.integrable_gradient hGm n
  have hHi : Integrable (regGradient G n) (normSphereMeasure d) := hH.integral_prod_right
  refine ⟨(isSphereC1_sphereRegularize h.integrable n).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _), hHi,
    fun x ↦ ?_, fun φ hφ ht ↦ ?_⟩
  · have hbad : ∀ y : Sph d, Integrable (fun ν : Rot d ↦
        Unitary.linearIsometryEquiv ν (G (ν⁻¹ • y))) (rotationLaw d n) →
        ⟪regGradient G n y, (y : Amb d)⟫_ℝ = 0 := by
      intro y hy
      rw [regGradient, real_inner_comm, ← integral_inner hy]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ν ↦ ?_)
      have e : (y : Amb d) = Unitary.linearIsometryEquiv ν (ν⁻¹ • y : Sph d) := by
        rw [← coe_smul_rot, smul_inv_smul_rot]
      change ⟪(y : Amb d), _⟫_ℝ = 0
      conv_lhs => arg 2; rw [e]
      rw [LinearIsometryEquiv.inner_map_map, real_inner_comm]
      exact h.inner_eq_zero _
    by_cases hx : Integrable (fun ν : Rot d ↦
        Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x))) (rotationLaw d n)
    · exact hbad x hx
    · rw [regGradient, integral_undef hx, inner_zero_left]
  · have hφc : Continuous fun x : Sph d ↦ φ x := hφ.continuous.comp continuous_subtypeVal
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
    have hprod : Integrable (fun q : Rot d × Sph d ↦
        ⟪Unitary.linearIsometryEquiv q.1 (G (q.1⁻¹ • q.2)), φ q.2⟫_ℝ)
        ((rotationLaw d n).prod (normSphereMeasure d)) := by
      refine (hH.norm.mul_const C).mono'
        (hH.aestronglyMeasurable.inner (hφc.comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ ?_)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hC q.2 (mem_univ _)) (norm_nonneg _))
    have h1 : ∀ ν : Rot d, ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d =
        -∫ x, ⟪Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x)), φ x⟫_ℝ ∂normSphereMeasure d := by
      intro ν
      rw [h.integral_mul_sphereDiv _ (contDiff_conjField ν hφ) (isSphereTangent_conjField ν ht)]
      congr 1
      refine Eq.trans ?_ (integral_comp_rot ν
        (fun x ↦ ⟪Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x)), φ x⟫_ℝ))
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [inv_smul_smul_rot, inner_conjField]
    rw [integral_sphereRegularize_mul_sphereDiv h.integrable hgm n hφ]
    simp only [h1]
    rw [integral_neg, integral_integral_swap hprod]
    congr 1
    have hae := hH.prod_left_ae
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [regGradient, real_inner_comm, ← integral_inner hx]
    simp only [real_inner_comm]

private theorem lintegral_eNorm_regGradient_rpow_le {G : Sph d → Amb d}
    (hGm : StronglyMeasurable G) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖regGradient G n x‖ₑ ^ p ∂normSphereMeasure d ≤
      ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
  have hm' : Measurable fun q : Rot d × Sph d ↦ ‖G (q.1⁻¹ • q.2)‖ₑ ^ p :=
    (measurable_inv_smul_comp hGm.eNorm).pow_const p
  calc ∫⁻ x, ‖regGradient G n x‖ₑ ^ p ∂normSphereMeasure d
      ≤ ∫⁻ x, ∫⁻ ν, ‖G (ν⁻¹ • x)‖ₑ ^ p ∂rotationLaw d n ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ ?_
        refine (eNorm_integral_rpow_le _ hp).trans_eq ?_
        refine lintegral_congr fun ν ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm]
        simp only [LinearIsometryEquiv.norm_map]
    _ = ∫⁻ ν, ∫⁻ x, ‖G (ν⁻¹ • x)‖ₑ ^ p ∂normSphereMeasure d ∂rotationLaw d n :=
        lintegral_lintegral_swap (hm'.comp measurable_swap).aemeasurable
    _ = ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
        have h : ∀ ν : Rot d, ∫⁻ x, ‖G (ν⁻¹ • x)‖ₑ ^ p ∂normSphereMeasure d =
            ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := fun ν ↦
          lintegral_comp_rot ν⁻¹ (hGm.eNorm.pow_const p)
        simp only [h, lintegral_const, measure_univ, mul_one]

/-- The regularization does not increase the energy. -/
theorem lintegral_sphereGrad_sphereRegularize_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d ≤
      sphereGradEnergy p f := by
  refine le_iInf₂ fun G hG ↦ ?_
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, StronglyMeasurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hf.aestronglyMeasurable.ae_eq_mk⟩
  obtain ⟨G₀, hGm, hGG, hG₀⟩ := exists_measurable_isSphereWeakGradient hG
  have hg : IsSphereWeakGradient g G₀ := by
    refine ⟨hf.congr hfg, hG₀.integrable_gradient, hG₀.inner_eq_zero, fun φ hφ ht ↦ ?_⟩
    rw [← hG₀.integral_mul_sphereDiv φ hφ ht]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  have hreg := isSphereWeakGradient_sphereRegularize hg hgm hGm n
  have hC := isSphereC1_sphereRegularize hg.integrable n
  have hae := (hC.isSphereWeakGradient hd).ae_eq hreg
  rw [sphereRegularize_congr hfg]
  have e1 : ∫⁻ x, ‖sphereGrad (sphereRegularize g n) x‖ₑ ^ p ∂normSphereMeasure d =
      ∫⁻ x, ‖regGradient G₀ n x‖ₑ ^ p ∂normSphereMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d =
      ∫⁻ x, ‖G₀ x‖ₑ ^ p ∂normSphereMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hGG] with x hx
    rw [hx]
  rw [e1, e2]
  exact lintegral_eNorm_regGradient_rpow_le hGm n hp

/-- The regularization does not increase the total variation. -/
theorem lintegral_sphereGrad_sphereRegularize_le_sphereTotalVariation (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) (n : ℕ) :
    ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ∂normSphereMeasure d ≤ sphereTotalVariation f := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, StronglyMeasurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  have hC := isSphereC1_sphereRegularize hg n
  rw [sphereRegularize_congr hfg,
    ← (hC.isSphereWeakGradient hd).sphereTotalVariation_eq]
  nth_rw 1 [sphereTotalVariation_eq]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_
  by_cases htop : sphereTotalVariation f = ⊤
  · simp [htop]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [integral_sphereRegularize_mul_sphereDiv hg hgm n hφ]
  have hint : Integrable (fun ν : Rot d ↦
      ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d) (rotationLaw d n) := by
    refine (integrable_prod_mul_sphereDiv hg hgm n hφ).integral_prod_left.congr
      (Eventually.of_forall fun ν ↦ ?_)
    refine (integral_comp_rot ν (fun x ↦ g (ν⁻¹ • x) * sphereDiv φ x)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [inv_smul_smul_rot, sphereDiv_conjField ν hφ]
  refine (integral_mono hint (integrable_const (sphereTotalVariation f).toReal) fun ν ↦ ?_).trans_eq
    (by simp)
  have e : ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d =
      ∫ y, f y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  have hle : ENNReal.ofReal (∫ y, f y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d) ≤
      sphereTotalVariation f := by
    rw [sphereTotalVariation_eq]
    exact le_iSup_of_le (conjField ν φ) <| le_iSup_of_le (contDiff_conjField ν hφ) <|
      le_iSup_of_le (isSphereTangent_conjField ν ht) <|
        le_iSup_of_le (norm_conjField_le ν h1) le_rfl
  change ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d ≤ _
  rw [e]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1 hle

/-- The product of an integrable function and the divergence of a smooth field is integrable. -/
private theorem integrable_mul_sphereDiv {u : Sph d → ℝ} (hu : Integrable u (normSphereMeasure d))
    {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun x ↦ u x * sphereDiv φ x) (normSphereMeasure d) := by
  have hDc := continuous_sphereDiv (d := d) (hφ.of_le (m := 1) (by exact_mod_cast le_top))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  exact hu.mul_bdd hDc.aestronglyMeasurable (Eventually.of_forall fun x ↦ hC x (mem_univ x))

/-- The integrals against a divergence pass to the limit along the regularizations. -/
private theorem tendsto_integral_sphereRegularize_mul_sphereDiv {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun n ↦ ∫ x, sphereRegularize f n x * sphereDiv φ x ∂normSphereMeasure d)
      atTop (𝓝 (∫ x, f x * sphereDiv φ x ∂normSphereMeasure d)) := by
  have hDc := continuous_sphereDiv (d := d) (hφ.of_le (m := 1) (by exact_mod_cast le_top))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  refine tendsto_integral_of_L1 _ (integrable_mul_sphereDiv hf hφ).aestronglyMeasurable
    (Eventually.of_forall fun n ↦ integrable_mul_sphereDiv
      ((isSphereC1_sphereRegularize hf n).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)) hφ) ?_
  have h0 : Tendsto (fun n ↦ (∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d) *
      ENNReal.ofReal C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_lintegral_sphereRegularize_sub hf)
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← sub_mul, eNorm_mul]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x (mem_univ x))

/-- Lower semicontinuity of the total variation. -/
theorem sphereTotalVariation_le_liminf_sphereRegularize (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) :
    sphereTotalVariation f ≤
      liminf (fun n ↦ ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ∂normSphereMeasure d)
        atTop := by
  rw [sphereTotalVariation_eq]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_
  refine le_of_eq_of_le (ENNReal.tendsto_ofReal
    (tendsto_integral_sphereRegularize_mul_sphereDiv hf hφ)).liminf_eq.symm
    (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
  have hw := (isSphereC1_sphereRegularize hf n).isSphereWeakGradient hd
  rw [hw.integral_mul_sphereDiv φ hφ ht]
  exact ofReal_neg_integral_inner_le hw.integrable_gradient h1

/-- Weak compactness: if the gradients of a subsequence of the regularizations are bounded in
`L^p`, `p > 1`, then `f` has a weak gradient with the same bound. -/
private theorem exists_isSphereWeakGradient_of_forall_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p) {ns : ℕ → ℕ}
    (hns : StrictMono ns) {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hle : ∀ k, ∫⁻ x, ‖sphereGrad (sphereRegularize f (ns k)) x‖ₑ ^ p ∂normSphereMeasure d ≤ c) :
    ∃ G, IsSphereWeakGradient f G ∧ ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d ≤ c := by
  have hreg := fun n ↦ isSphereC1_sphereRegularize hf n
  have hw := fun n ↦ (hreg n).isSphereWeakGradient hd
  have hp0 : 0 < p := zero_lt_one.trans hp
  set u : ℕ → Sph d → Amb d := fun k ↦ sphereGrad (sphereRegularize f (ns k))
  set P : ℝ≥0∞ := ENNReal.ofReal p
  set Q : ℝ≥0∞ := ENNReal.ofReal p.conjExponent
  have hpq := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderConjugate P Q := hpq.ennrealOfReal
  have : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 hpq.symm.lt.le⟩
  have : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hnorm : ∀ v : Sph d → Amb d, AEStronglyMeasurable v (normSphereMeasure d) →
      eLpNorm v P (normSphereMeasure d) =
        (∫⁻ x, ‖v x‖ₑ ^ p ∂normSphereMeasure d) ^ (1 / p) := fun v hv ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hv, hPr]
  set C : ℝ≥0 := (c ^ (1 / p)).toNNReal
  have hCc : (C : ℝ≥0∞) = c ^ (1 / p) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hctop)
  have hbound : ∀ k, eLpNorm (u k) P (normSphereMeasure d) ≤ C := fun k ↦ by
    rw [hnorm _ (hreg (ns k)).continuous_sphereGrad.aestronglyMeasurable, hCc]
    exact ENNReal.rpow_le_rpow (hle k) (by positivity)
  obtain ⟨H, hHm, hHC, ψ, hψ, hlim⟩ :=
    MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le (p := P) (q := Q)
      (μ := normSphereMeasure d) ENNReal.ofReal_ne_top C hbound
  have hHi : Integrable H (normSphereMeasure d) :=
    hHm.integrable (ENNReal.one_le_ofReal.2 hp.le)
  -- the weak limit of the tangent gradients, projected on the tangent spaces
  set G : Sph d → Amb d := fun x ↦ H x - ⟪H x, (x : Amb d)⟫_ℝ • (x : Amb d) with hG
  have hGH : ∀ x, ‖G x‖ ≤ ‖H x‖ := fun x ↦ by
    have := norm_sphereTangentPart_le (u := fun _ ↦ H x) x
    rwa [sphereTangentPart_coe] at this
  have hGi : Integrable G (normSphereMeasure d) :=
    hHi.mono (hHi.aestronglyMeasurable.sub ((hHi.aestronglyMeasurable.inner (𝕜 := ℝ)
      continuous_subtypeVal.aestronglyMeasurable).smul continuous_subtypeVal.aestronglyMeasurable))
      (Eventually.of_forall hGH)
  have htan : ∀ x : Sph d, ⟪G x, (x : Amb d)⟫_ℝ = 0 := fun x ↦ by
    simp only [hG, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    ring
  refine ⟨G, ⟨hf, hGi, htan, fun φ hφ ht ↦ ?_⟩, ?_⟩
  · have hφc : Continuous fun x : Sph d ↦ φ x := hφ.continuous.comp continuous_subtypeVal
    have hφm : MemLp (fun x : Sph d ↦ φ x) Q (normSphereMeasure d) :=
      hφc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGHφ : ∫ x, ⟪G x, φ x⟫_ℝ ∂normSphereMeasure d =
        ∫ x, ⟪H x, φ x⟫_ℝ ∂normSphereMeasure d := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have h1 : ⟪(x : Amb d), φ x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact ht x
      simp only [hG, inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero]
    have hlim1 : Tendsto (fun k ↦ ∫ x, ⟪u (ψ k) x, φ x⟫_ℝ ∂normSphereMeasure d) atTop
        (𝓝 (∫ x, ⟪H x, φ x⟫_ℝ ∂normSphereMeasure d)) := by
      have key : ∀ v : Sph d → Amb d,
          ∫ x, ⟪v x, hφm.toLp _ x⟫_ℝ ∂normSphereMeasure d =
            ∫ x, ⟪v x, φ x⟫_ℝ ∂normSphereMeasure d := fun v ↦ by
        refine integral_congr_ae ?_
        filter_upwards [hφm.coeFn_toLp] with x hx
        rw [hx]
      simpa only [key] using hlim (hφm.toLp _)
    have hlim2 := ((tendsto_integral_sphereRegularize_mul_sphereDiv hf hφ).comp
      (hns.comp hψ).tendsto_atTop).neg
    have heq : ∀ k, -∫ x, sphereRegularize f (ns (ψ k)) x * sphereDiv φ x ∂normSphereMeasure d =
        ∫ x, ⟪u (ψ k) x, φ x⟫_ℝ ∂normSphereMeasure d := fun k ↦ by
      rw [(hw (ns (ψ k))).integral_mul_sphereDiv φ hφ ht, neg_neg]
    rw [hGHφ, ← tendsto_nhds_unique (hlim2.congr heq) hlim1, neg_neg]
  · have h1 : ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d ≤
        ∫⁻ x, ‖H x‖ₑ ^ p ∂normSphereMeasure d := by
      refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hGH x)
    refine h1.trans ?_
    rw [hnorm _ hHm.aestronglyMeasurable, hCc] at hHC
    exact (ENNReal.rpow_le_rpow_iff (one_div_pos.2 hp0)).1 hHC

/-- Lower semicontinuity of the energy, for `p > 1`. -/
theorem sphereGradEnergy_le_liminf_sphereRegularize (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p) :
    sphereGradEnergy p f ≤
      liminf (fun n ↦ ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d)
        atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  by_cases hctop : c = ⊤
  · simp [hctop]
  obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (h := hc))
  obtain ⟨G, hG, hGc⟩ :=
    exists_isSphereWeakGradient_of_forall_le hd hf hp hns hctop fun k ↦ (hle k).le
  exact (iInf₂_le G hG).trans hGc

end AnalysisToolkit
