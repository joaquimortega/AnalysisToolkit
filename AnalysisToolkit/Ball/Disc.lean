/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Spaces.Bergman
public import AnalysisToolkit.Ball.Spaces.Bloch
public import AnalysisToolkit.Disc.Area
public import AnalysisToolkit.Disc.Bergman.Defs
public import AnalysisToolkit.Disc.Hardy.Defs
import AnalysisToolkit.Disc.Bergman.Basic
import AnalysisToolkit.Disc.Hardy.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# The unit ball of `ℂ¹` and the unit disc

In dimension one the measures and the function spaces of the ball are those of the disc. A function
`f` of the disc is the function `z ↦ f (z 0)` of the ball of `ℂ¹ = EuclideanSpace ℂ (Fin 1)`.

## Main results

* measures: `map_apply_zero_ballWeightedVolume` (`bergmanMeasure α`),
  `map_apply_zero_ballInvariantVolume` (`1/π` times `hyperbolicArea`);
* Hardy spaces: `Ball.hardyNorm_fin_one`, `Ball.memHardy_fin_one_iff`;
* Bergman spaces: `Ball.bergmanNorm_fin_one`, `Ball.memBergman_fin_one_iff`;
* `Ball.blochSeminorm_eq_iSup_deriv`: on `ℂ` the Bloch seminorm is `sup (1 - |z|²) |f'(z)|`.

The involutions are compared in `ballInvolution_fin_one_apply` and the homogeneous parts with the
Taylor coefficients in `homogeneousPart_eq_taylorCoeff_mul_pow`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti.Probability AddCircle
open scoped ENNReal Real

namespace AnalysisToolkit

/-- `c_α = α + 1` in dimension one, `α > -1`. -/
theorem ballWeightConst_one {α : ℝ} (hα : -1 < α) : ballWeightConst 1 α = α + 1 := by
  have h : α + 1 ≠ 0 := by intro h; linarith
  rw [ballWeightConst_of_neg_one_lt 1 hα, Nat.factorial_one, Nat.cast_one, one_mul,
    add_comm (1 : ℝ) α, Real.Gamma_add_one h,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- The isometry `ℂ ≃ ℂ¹`. -/
private def lineEquiv : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℂ).repr

private theorem lineEquiv_apply (w : ℂ) : lineEquiv w 0 = w :=
  ((OrthonormalBasis.singleton (Fin 1) ℂ).repr_apply_apply w 0).trans (by simp)

private theorem norm_apply_zero (x : EuclideanSpace ℂ (Fin 1)) : ‖x 0‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private theorem apply_zero_eq_lineEquiv_symm :
    (fun z : EuclideanSpace ℂ (Fin 1) ↦ z 0) = lineEquiv.symm := by
  funext z
  obtain ⟨w, rfl⟩ := lineEquiv.surjective z
  rw [lineEquiv_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem measurableEmbedding_apply_zero :
    MeasurableEmbedding fun z : EuclideanSpace ℂ (Fin 1) ↦ z 0 := by
  rw [apply_zero_eq_lineEquiv_symm]
  exact lineEquiv.symm.toHomeomorph.measurableEmbedding

/-! ## The measures -/

/-- The normalized volume of the ball of `ℂ¹` is the normalized area of the disc. -/
private theorem map_apply_zero_ballVolume :
    (ballVolume 1).map (fun z ↦ z 0) = bergmanMeasure 0 := by
  let e' : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) :=
    { lineEquiv.toLinearEquiv.restrictScalars ℝ with norm_map' := lineEquiv.norm_map }
  have hmp : MeasurePreserving lineEquiv volume volume := e'.measurePreserving
  have hball : lineEquiv ⁻¹' ball 0 1 = ball (0 : ℂ) 1 := by ext w; simp
  have hvol : volume (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) = ENNReal.ofReal π := by
    rw [← hmp.measure_preimage measurableSet_ball.nullMeasurableSet, hball, Complex.volume_ball]
    simp [← NNReal.coe_real_pi]
  have h : MeasurePreserving lineEquiv.symm volume volume := e'.symm.measurePreserving
  have h2 := h.restrict_preimage (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have hpre : lineEquiv.symm ⁻¹' ball (0 : ℂ) 1 = ball 0 1 := by ext w; simp
  rw [apply_zero_eq_lineEquiv_symm, bergmanMeasure_zero, ballVolume, Measure.map_smul, hvol,
    ← hpre, h2.map_eq]
  exact lineEquiv.symm.continuous.aemeasurable

/-- **In dimension one `ν_α` is the measure `(α + 1)/π (1 - |z|²)^α dA` of the disc**, for every
`α`: both vanish for `α ≤ -1`. -/
theorem map_apply_zero_ballWeightedVolume (α : ℝ) :
    (ballWeightedVolume 1 α).map (fun z ↦ z 0) = bergmanMeasure α := by
  rcases le_or_gt α (-1) with hα | hα
  · rw [ballWeightedVolume_of_le_neg_one 1 hα, bergmanMeasure_of_le_neg_one hα, Measure.map_zero]
  have hm := measurableEmbedding_apply_zero.measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have h : ∫⁻ z, f z ∂bergmanMeasure α =
      ∫⁻ z, ENNReal.ofReal ((α + 1) * (1 - ‖z‖ ^ 2) ^ α) * f z ∂bergmanMeasure 0 := by
    rw [lintegral_bergmanMeasure, lintegral_bergmanMeasure]
    refine lintegral_congr fun w ↦ ?_
    rw [← mul_assoc, Real.rpow_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [lintegral_map hf hm, lintegral_ballWeightedVolume, h, ← map_apply_zero_ballVolume,
    lintegral_map (by fun_prop) hm]
  simp only [ballWeightConst_one hα, norm_apply_zero]

/-- **In dimension one the invariant measure is `1/π` times the hyperbolic area** of the disc. -/
theorem map_apply_zero_ballInvariantVolume :
    (ballInvariantVolume 1).map (fun z ↦ z 0) = (ENNReal.ofReal π)⁻¹ • hyperbolicArea := by
  have hm := measurableEmbedding_apply_zero.measurable
  have h : (ballInvariantVolume 1).map (fun z ↦ z 0) = (bergmanMeasure 0).withDensity
      fun w ↦ ENNReal.ofReal (((1 - ‖w‖ ^ 2) ^ (1 + 1))⁻¹) := by
    rw [← map_apply_zero_ballVolume]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf hm, lintegral_ballInvariantVolume,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, lintegral_map (by fun_prop) hm]
    simp only [Pi.mul_apply, norm_apply_zero]
  rw [h, bergmanMeasure_zero, hyperbolicArea, withDensity_smul_measure]
  simp [inv_pow]

namespace Ball

/-! ## Hardy spaces -/

/-- The point `e^{2πit}` of the circle, as a point of the unit sphere of `ℂ¹`. -/
private def circlePoint (t : UnitAddCircle) : sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 :=
  ⟨lineEquiv (toCircle t), by simp⟩

private theorem continuous_circlePoint : Continuous circlePoint :=
  Continuous.subtype_mk
    (lineEquiv.continuous.comp (continuous_subtypeVal.comp continuous_toCircle)) _

private theorem measurableEmbedding_circlePoint : MeasurableEmbedding circlePoint := by
  refine (continuous_circlePoint.isClosedEmbedding fun t s h ↦ ?_).measurableEmbedding
  have := lineEquiv.injective (congrArg Subtype.val h)
  exact injective_toCircle one_ne_zero (Subtype.ext this)

/-- A unitary map of `ℂ¹` is a rotation of the circle. -/
private theorem exists_smul_circlePoint
    (A : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)) :
    ∃ s : UnitAddCircle, ∀ t, A • circlePoint t = circlePoint (t + s) := by
  obtain ⟨s, hs⟩ : ∃ s : UnitAddCircle,
      (toCircle s : ℂ) = lineEquiv.symm (A (lineEquiv 1)) := by
    have h : ‖lineEquiv.symm (A (lineEquiv 1))‖ = 1 := by simp
    obtain ⟨s, hs⟩ := (homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective
      ⟨_, mem_sphere_zero_iff_norm.2 h⟩
    rw [homeomorphCircle_apply] at hs
    exact ⟨s, congrArg Subtype.val hs⟩
  refine ⟨s, fun t ↦ Subtype.ext ?_⟩
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  have h1 : lineEquiv (toCircle t : ℂ) = (toCircle t : ℂ) • lineEquiv 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  -- the two points of `ℂ¹` behind the points of the sphere
  change A (lineEquiv (toCircle t)) = lineEquiv (toCircle (t + s))
  rw [h1, map_smul, toCircle_add, Circle.coe_mul, hs, ← smul_eq_mul, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- The uniform measure of the sphere of `ℂ¹` is the normalized arc length. -/
private theorem map_circlePoint : (haarAddCircle : Measure UnitAddCircle).map circlePoint =
    uniformSphereMeasure (EuclideanSpace ℂ (Fin 1)) := by
  have hm := continuous_circlePoint.measurable
  have : IsProbabilityMeasure ((haarAddCircle : Measure UnitAddCircle).map circlePoint) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [eq_measure_univ_smul_uniformSphereMeasure_of_map_linearIsometryEquiv
    ((haarAddCircle : Measure UnitAddCircle).map circlePoint) fun A ↦ ?_, measure_univ, one_smul]
  obtain ⟨s, hs⟩ := exists_smul_circlePoint A
  rw [Measure.map_map (measurable_const_smul A) hm]
  have h : (fun ζ ↦ A • ζ) ∘ circlePoint = circlePoint ∘ fun t ↦ t + s := funext hs
  rw [h, ← Measure.map_map hm (measurable_add_const s), map_add_right_eq_self]

/-- **In dimension one the Hardy norm of the ball is that of the disc**, for every `f`. -/
theorem hardyNorm_fin_one (p : ℝ≥0∞) (f : ℂ → ℂ) :
    hardyNorm p (fun z : EuclideanSpace ℂ (Fin 1) ↦ f (z 0)) = AnalysisToolkit.hardyNorm p f := by
  refine biSup_congr fun r _ ↦ ?_
  rw [← map_circlePoint, measurableEmbedding_circlePoint.eLpNorm_map_measure]
  congr 1
  funext t
  -- the coordinate of the point `r e^{2πit}` of `ℂ¹`
  change f ((r • lineEquiv (toCircle t : ℂ)) 0) = _
  rw [PiLp.smul_apply, lineEquiv_apply, Complex.real_smul]

/-- A function of `z 0` is holomorphic in the ball of `ℂ¹` exactly if the function is holomorphic
in the disc. -/
private theorem differentiableOn_comp_apply_zero (f : ℂ → ℂ) :
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin 1) ↦ f (z 0)) (ball 0 1) ↔
      DifferentiableOn ℂ f (ball 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.comp (t := ball 0 1) (s := ball (0 : ℂ) 1) (f := lineEquiv)
      lineEquiv.toContinuousLinearEquiv.differentiable.differentiableOn
      fun w hw ↦ by simpa using hw
    refine this.congr fun w _ ↦ ?_
    rw [Function.comp_apply, lineEquiv_apply]
  · refine h.comp (g := f) (f := fun z : EuclideanSpace ℂ (Fin 1) ↦ z 0) (t := ball 0 1)
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable.differentiableOn fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_apply_zero]

/-- In dimension one the Hardy space of the ball is that of the disc. -/
theorem memHardy_fin_one_iff (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemHardy p (fun z : EuclideanSpace ℂ (Fin 1) ↦ f (z 0)) ↔ AnalysisToolkit.MemHardy p f :=
  ⟨fun h ↦ ⟨(differentiableOn_comp_apply_zero f).1 h.differentiableOn,
      hardyNorm_fin_one p f ▸ h.hardyNorm_lt_top⟩,
    fun h ↦ ⟨(differentiableOn_comp_apply_zero f).2 h.differentiableOn,
      (hardyNorm_fin_one p f).symm ▸ h.hardyNorm_lt_top⟩⟩

/-! ## Bergman spaces -/

/-- **In dimension one the Bergman norm of the ball is that of the disc**, for every `f`. -/
theorem bergmanNorm_fin_one (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) :
    bergmanNorm p α (fun z : EuclideanSpace ℂ (Fin 1) ↦ f (z 0)) =
      AnalysisToolkit.bergmanNorm p α f := by
  rw [AnalysisToolkit.bergmanNorm, ← map_apply_zero_ballWeightedVolume,
    measurableEmbedding_apply_zero.eLpNorm_map_measure]
  rfl

/-- In dimension one the Bergman spaces of the ball are those of the disc. -/
theorem memBergman_fin_one_iff (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) :
    MemBergman p α (fun z : EuclideanSpace ℂ (Fin 1) ↦ f (z 0)) ↔
      AnalysisToolkit.MemBergman p α f :=
  ⟨fun h ↦ ⟨(differentiableOn_comp_apply_zero f).1 h.differentiableOn,
      bergmanNorm_fin_one p α f ▸ h.bergmanNorm_lt_top⟩,
    fun h ↦ ⟨(differentiableOn_comp_apply_zero f).2 h.differentiableOn,
      (bergmanNorm_fin_one p α f).symm ▸ h.bergmanNorm_lt_top⟩⟩

/-! ## The Bloch seminorm -/

/-- On `ℂ`, `M_a` is the multiplication by `1 - |a|²`. -/
private theorem ballMetricRoot_complex {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) :
    ballMetricRoot a z = (1 - (‖a‖ : ℂ) ^ 2) * z := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  have h : z = (z / a) • a := by rw [smul_eq_mul, div_mul_cancel₀ _ h0]
  conv_lhs => rw [h, map_smul, ballMetricRoot_self ha]
  simp only [smul_eq_mul]
  field_simp

/-- **On `ℂ` the Bloch seminorm** is `sup_{|z| < 1} (1 - |z|²) ‖f'(z)‖`. -/
theorem blochSeminorm_eq_iSup_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ → F) : blochSeminorm f =
      ⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) := by
  refine biSup_congr fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.1 hz
  have ht : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h : fderiv ℂ f z ∘L ballMetricRoot z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • fderiv ℂ f z := by
    ext
    simp [ballMetricRoot_complex hz'.le]
  rw [h, ← ofReal_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
    norm_deriv_eq_norm_fderiv]

end Ball

end AnalysisToolkit
