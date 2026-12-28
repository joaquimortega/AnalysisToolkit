/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Calculus

/-!
# Weak gradients on the sphere and the total variation

## Main results

* `IsSphereWeakGradient.ae_eq`, `IsSphereWeakGradient.sphereGradEnergy_eq`: uniqueness of the weak
  gradient.
* `IsSphereWeakGradient.sphereTotalVariation_eq`: if `G` is the weak gradient of `f`, the total
  variation of `f` is `∫ |G|`.

**Provenance.** MR4805837, `LinearStatistics/SphereCalculus.lean` and `SphereCalculus/Prelim.lean`
(same author, Apache-2.0).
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

/-- The tangent part `|z|² v - ⟨v, z⟩ z` of a vector. -/
def sphereTangentPart (u : Amb d → Amb d) (z : Amb d) : Amb d :=
  ‖z‖ ^ 2 • u z - ⟪u z, z⟫_ℝ • z

/-- The tangent part of a field of class `C^n` is of class `C^n`. -/
theorem contDiff_sphereTangentPart {n : ℕ∞ω} {u : Amb d → Amb d} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (sphereTangentPart u) :=
  ((contDiff_norm_sq ℝ).smul hu).sub ((hu.inner ℝ contDiff_id).smul contDiff_id)

/-- The tangent part at a point of the sphere. -/
theorem sphereTangentPart_coe (u : Amb d → Amb d) (x : Sph d) :
    sphereTangentPart u x = u x - ⟪u x, (x : Amb d)⟫_ℝ • (x : Amb d) := by
  simp [sphereTangentPart]

/-- The tangent part is tangent. -/
theorem isSphereTangent_sphereTangentPart (u : Amb d → Amb d) : IsSphereTangent (sphereTangentPart
    u) := by
  intro x
  rw [sphereTangentPart_coe, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]
  ring

/-- A tangent vector does not see the normal part. -/
theorem inner_sphereTangentPart {u : Amb d → Amb d} {w : Amb d} {x : Sph d}
    (hw : ⟪w, (x : Amb d)⟫_ℝ = 0) : ⟪w, sphereTangentPart u x⟫_ℝ = ⟪w, u x⟫_ℝ := by
  rw [sphereTangentPart_coe, inner_sub_right, real_inner_smul_right, hw, mul_zero, sub_zero]

/-- The inclusion of the sphere is a measurable embedding. -/
private theorem measurableEmbedding_coe_sph :
    MeasurableEmbedding (Subtype.val : Sph d → Amb d) :=
  MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet

/-- The product of an integrable and a continuous field is integrable. -/
private theorem integrable_inner_of_continuous {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) {v : Sph d → Amb d} (hv : Continuous v) :
    Integrable (fun x ↦ ⟪G x, v x⟫_ℝ) (normSphereMeasure d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  refine (hG.norm.mul_const C).mono'
    (hG.aestronglyMeasurable.inner hv.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC x (mem_univ x)) (norm_nonneg _))

/-- The retraction `v ↦ 2v / (1 + |v|²)` onto the unit ball; it fixes the unit sphere. -/
private def ballRetraction (v : Amb d) : Amb d := (2 / (1 + ‖v‖ ^ 2)) • v

/-- The retraction is smooth. -/
private theorem contDiff_ballRetraction : ContDiff ℝ ∞ (ballRetraction (d := d)) :=
  (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ))
    fun v ↦ (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2).ne').smul contDiff_id

/-- The retraction takes values in the unit ball. -/
private theorem norm_ballRetraction_le (v : Amb d) : ‖ballRetraction v‖ ≤ 1 := by
  have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  rw [ballRetraction, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_one h]
  nlinarith [sq_nonneg (‖v‖ - 1)]

/-- The tangent part does not increase the norm. -/
theorem norm_sphereTangentPart_le {u : Amb d → Amb d} (x : Sph d) :
    ‖sphereTangentPart u x‖ ≤ ‖u x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sphereTangentPart_coe, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      norm_eq_of_mem_sphere,
    mul_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪u x, (x : Amb d)⟫_ℝ]

/-- Weak gradients are unique. -/
theorem IsSphereWeakGradient.ae_eq {f : Sph d → ℝ} {G G' : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) (h' : IsSphereWeakGradient f G') :
    G =ᵐ[normSphereMeasure d] G' := by
  set μ : Measure (Amb d) := (normSphereMeasure d).map Subtype.val with hμ
  have hcomp : ∀ v : Amb d, ∀ᵐ x ∂normSphereMeasure d, ⟪G x - G' x, v⟫_ℝ = 0 := by
    intro v
    set k : Amb d → ℝ := Function.extend Subtype.val (fun x : Sph d ↦ ⟪G x - G' x, v⟫_ℝ) 0
    have hkv : ∀ x : Sph d, k x = ⟪G x - G' x, v⟫_ℝ := fun x ↦
      Subtype.val_injective.extend_apply _ _ x
    have hkint : Integrable k μ := by
      rw [hμ, measurableEmbedding_coe_sph.integrable_map_iff]
      have : k ∘ Subtype.val = fun x : Sph d ↦ ⟪G x - G' x, v⟫_ℝ := funext hkv
      rw [this]
      exact (h.integrable_gradient.sub h'.integrable_gradient).inner_const v
    have h0 : ∀ᵐ z ∂μ, k z = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hkint.locallyIntegrable
        fun ψ hψ _ ↦ ?_
      set φ : Amb d → Amb d := sphereTangentPart fun z ↦ ψ z • v with hφ
      have hφs : ContDiff ℝ ∞ φ := contDiff_sphereTangentPart (hψ.smul contDiff_const)
      have htan : IsSphereTangent φ := isSphereTangent_sphereTangentPart _
      have hφc : Continuous fun x : Sph d ↦ φ x := hφs.continuous.comp continuous_subtypeVal
      have e := h.integral_mul_sphereDiv φ hφs htan
      have e' := h'.integral_mul_sphereDiv φ hφs htan
      have hsub : ∫ x, ⟪G x - G' x, φ x⟫_ℝ ∂normSphereMeasure d = 0 := by
        simp only [inner_sub_left]
        rw [integral_sub (integrable_inner_of_continuous h.integrable_gradient hφc)
          (integrable_inner_of_continuous h'.integrable_gradient hφc)]
        linarith
      rw [hμ, measurableEmbedding_coe_sph.integral_map, ← hsub]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have htx : ⟪G x - G' x, (x : Amb d)⟫_ℝ = 0 := by
        rw [inner_sub_left, h.inner_eq_zero, h'.inner_eq_zero, sub_zero]
      simp only [hkv, hφ, inner_sphereTangentPart htx, real_inner_smul_right, smul_eq_mul]
    rw [hμ, measurableEmbedding_coe_sph.ae_map_iff] at h0
    filter_upwards [h0] with x hx
    rwa [hkv] at hx
  have hall := ae_all_iff.2 fun i : Fin (d + 1) ↦ hcomp (EuclideanSpace.single i 1)
  filter_upwards [hall] with x hx
  rw [← sub_eq_zero]
  ext i
  simpa [EuclideanSpace.inner_single_right] using hx i

/-- The energy of a function with weak gradient `G` is `∫ |G|^p`. -/
theorem IsSphereWeakGradient.sphereGradEnergy_eq {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) (p : ℝ) :
    sphereGradEnergy p f = ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' ↦ le_of_eq ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_eq h'] with x hx
  rw [hx]

/-- `-∫ ⟨G, φ⟩ ≤ ∫ |G|` if `|φ| ≤ 1` on the sphere. If `⟨G, φ⟩` is not integrable, the left side is
`0`. -/
theorem ofReal_neg_integral_inner_le (G : Sph d → Amb d) {φ : Amb d → Amb d}
    (h1 : ∀ x : Sph d, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (-∫ x, ⟪G x, φ x⟫_ℝ ∂normSphereMeasure d) ≤
      ∫⁻ x, ‖G x‖ₑ ∂normSphereMeasure d := by
  refine (Real.ofReal_le_eNorm _).trans ?_
  rw [eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h1 x)))

/-- An integrable field on the sphere is the almost everywhere limit of smooth fields of the
ambient space. -/
private theorem exists_contDiff_ae_tendsto_coe {u : Sph d → Amb d}
    (hu : Integrable u (normSphereMeasure d)) :
    ∃ g : ℕ → Amb d → Amb d, (∀ k, ContDiff ℝ ∞ (g k)) ∧
      ∀ᵐ x : Sph d ∂normSphereMeasure d, Tendsto (fun k ↦ g k x) atTop (𝓝 (u x)) := by
  set μ : Measure (Amb d) := (normSphereMeasure d).map Subtype.val with hμ
  set U : Amb d → Amb d := Function.extend Subtype.val u 0
  have hUu : ∀ x : Sph d, U x = u x := fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hUcomp : U ∘ Subtype.val = u := funext hUu
  have hUm : MemLp U 1 μ := by
    refine memLp_one_iff_integrable.2 ?_
    rwa [hμ, measurableEmbedding_coe_sph.integrable_map_iff, hUcomp]
  have happ : ∀ n : ℕ, ∃ g : Amb d → Amb d, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (U - g) 1 μ ≤ ENNReal.ofReal (1 / (n + 1)) := fun n ↦
    hUm.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (by positivity)
  choose g _ hgs hge using happ
  have h0 : Tendsto (fun n ↦ eLpNorm (g n - U) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) ?_ (fun _ ↦ zero_le) fun n ↦ ?_
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · rw [eLpNorm_sub_comm]
      exact hge n
  obtain ⟨ns, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h0).exists_seq_tendsto_ae
  rw [hμ, measurableEmbedding_coe_sph.ae_map_iff] at hae
  refine ⟨fun k ↦ g (ns k), fun k ↦ hgs _, ?_⟩
  filter_upwards [hae] with x hx
  rwa [hUu] at hx

/-- Smooth tangent fields of norm at most `1` approximate `-G/|G|` for an integrable tangent field
`G`. -/
private theorem exists_tendsto_integral_inner_neg_norm {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) (ht : ∀ x : Sph d, ⟪G x, (x : Amb d)⟫_ℝ = 0) :
    ∃ φ : ℕ → Amb d → Amb d, (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, IsSphereTangent (φ k)) ∧
      (∀ k (x : Sph d), ‖φ k x‖ ≤ 1) ∧
      Tendsto (fun k ↦ ∫ x, ⟪G x, φ k x⟫_ℝ ∂normSphereMeasure d) atTop
        (𝓝 (∫ x, -‖G x‖ ∂normSphereMeasure d)) := by
  set u : Sph d → Amb d := fun x ↦ -(‖G x‖⁻¹ • G x) with hu
  have hu1 : ∀ x, ‖u x‖ ≤ 1 := fun x ↦ by
    rw [hu]
    simp only [norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hum : AEStronglyMeasurable u (normSphereMeasure d) :=
    (hG.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul
      hG.aestronglyMeasurable).neg
  obtain ⟨g, hgs, hae⟩ := exists_contDiff_ae_tendsto_coe
    ((integrable_const (1 : ℝ)).mono' hum (Eventually.of_forall hu1))
  set φ : ℕ → Amb d → Amb d := fun k ↦ sphereTangentPart (ballRetraction ∘ g k)
  have hφs : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦
    contDiff_sphereTangentPart (contDiff_ballRetraction.comp (hgs _))
  have htan : ∀ k, IsSphereTangent (φ k) := fun k ↦ isSphereTangent_sphereTangentPart _
  have hφ1 : ∀ k (x : Sph d), ‖φ k x‖ ≤ 1 := fun k x ↦
    (norm_sphereTangentPart_le x).trans (norm_ballRetraction_le _)
  refine ⟨φ, hφs, htan, hφ1, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖G x‖)
    (fun k ↦ hG.aestronglyMeasurable.inner
      ((hφs k).continuous.comp continuous_subtypeVal).aestronglyMeasurable) hG.norm
    (fun k ↦ Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hφ1 k x))) ?_
  filter_upwards [hae] with x hx
  have hr : ballRetraction (u x) = u x := by
    by_cases hGx : G x = 0
    · simp [ballRetraction, hu, hGx]
    have : ‖u x‖ = 1 := by
      simp only [hu, norm_neg, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hGx)
    rw [ballRetraction, this]
    norm_num
  have hr' : Tendsto (fun k ↦ ballRetraction (g k x)) atTop (𝓝 (u x)) := by
    rw [← hr]
    exact (contDiff_ballRetraction.continuous.tendsto _).comp hx
  have hval : -‖G x‖ = ⟪G x, u x⟫_ℝ := by
    rw [hu]
    simp only [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hGx : G x = 0
    · simp [hGx]
    have : ‖G x‖ ≠ 0 := norm_ne_zero_iff.2 hGx
    field_simp
  rw [hval]
  have : ∀ k, ⟪G x, φ k x⟫_ℝ = ⟪G x, ballRetraction (g k x)⟫_ℝ := fun k ↦
    inner_sphereTangentPart (ht x)
  simp only [this]
  exact tendsto_const_nhds.inner hr'

/-- If `f` has a weak gradient, then `[f]_{BV} = ∫ |∇f|`. -/
theorem IsSphereWeakGradient.sphereTotalVariation_eq {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) :
    sphereTotalVariation f = ∫⁻ x, ‖G x‖ₑ ∂normSphereMeasure d := by
  have hG := h.integrable_gradient
  rw [AnalysisToolkit.sphereTotalVariation_eq]
  refine le_antisymm (iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_) ?_
  · rw [h.integral_mul_sphereDiv φ hφ ht]
    exact ofReal_neg_integral_inner_le G h1
  obtain ⟨φ, hφs, htan, hφ1, hlim⟩ := exists_tendsto_integral_inner_neg_norm hG h.inner_eq_zero
  have hlim' : Tendsto (fun k ↦ ENNReal.ofReal
      (∫ x, f x * sphereDiv (φ k) x ∂normSphereMeasure d)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, ‖G x‖ ∂normSphereMeasure d))) := by
    refine ENNReal.tendsto_ofReal ?_
    have := hlim.neg
    rw [integral_neg, neg_neg] at this
    exact this.congr fun k ↦ (h.integral_mul_sphereDiv (φ k) (hφs k) (htan k)).symm
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hG]
  exact le_of_tendsto' hlim' fun k ↦
    le_iSup_of_le (φ k) <| le_iSup_of_le (hφs k) <| le_iSup_of_le (htan k) <|
      le_iSup_of_le (hφ1 k) le_rfl

end AnalysisToolkit
