/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Isoperimetry.Model
import AnalysisToolkit.Isoperimetry.Thickening
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# The isoperimetric inequality of the plane

The reflections in the perpendicular bisectors preserve the area, so discs have the smallest
neighbourhoods (`measure_thickening_ball_le`), and the inequality follows from the growth of the
area of a disc. The paper quotes the inequality.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

/-- The standard metric of the plane is continuous. -/
theorem isContinuousRiemannianBundle_complex :
    IsContinuousRiemannianBundle ℂ (fun z : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
  instIsContinuousRiemannianBundle (riemannianMetricVectorSpace ℂ).toContinuousRiemannianMetric


attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- Any two points of the plane are exchanged by the reflection in their bisector. -/
private theorem exists_isReflection_complex (x y : ℂ) (hxy : x ≠ y) :
    ∃ σ s, IsReflection (volume : Measure ℂ) σ s ∧ σ x = y ∧ 0 < s x := by
  set e := x - y with he
  set c := midpoint ℝ x y with hc
  set R := (ℝ ∙ e)ᗮ.reflection
  have he0 : e ≠ 0 := sub_ne_zero.2 hxy
  have hRe : R e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
  have hRR : ∀ z, R (R z) = z := fun z ↦ Submodule.reflection_reflection _ z
  have hxc : x - c = (2 : ℝ)⁻¹ • e := by
    rw [hc, he, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hyc : y - c = -((2 : ℝ)⁻¹ • e) := by
    rw [hc, he, midpoint_eq_smul_add, invOf_eq_inv]
    module
  refine ⟨fun z ↦ R (z - c) + c, fun z ↦ inner ℝ (z - c) e, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine Isometry.of_dist_eq fun z w ↦ ?_
    rw [dist_add_right, R.dist_map, dist_sub_right]
  · intro z
    simp only [add_sub_cancel_right, hRR, sub_add_cancel]
  · exact (measurePreserving_add_right volume c).comp
      (R.measurePreserving.comp (measurePreserving_sub_right volume c))
  · fun_prop
  · intro z
    simp only [add_sub_cancel_right]
    exact inner_reflection_orthogonal_singleton e (z - c)
  · intro z w hz hw
    have h1 : inner ℝ (z - c) (R (w - c)) ≤ inner ℝ (z - c) (w - c) :=
      inner_reflection_orthogonal_singleton_le hz hw
    have h2 : dist z w = ‖(z - c) - (w - c)‖ := by rw [dist_eq_norm, sub_sub_sub_cancel_right]
    have h3 : dist z (R (w - c) + c) = ‖(z - c) - R (w - c)‖ := by
      rw [dist_eq_norm, sub_add_eq_sub_sub_swap]
    rw [h2, h3, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real (z - c) (w - c),
      norm_sub_sq_real (z - c) (R (w - c)), R.norm_map]
    linarith
  · simp only [hxc, map_smul, hRe]
    rw [smul_neg, ← hyc, sub_add_cancel]
  · simp only [hxc, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 < ‖e‖ := norm_pos_iff.2 he0
    positivity

attribute [local instance] isContinuousRiemannianBundle_complex

/-- `4πx` is a regular profile on `(0, ∞)`. -/
theorem isRegularProfile_complex : IsRegularProfile ⊤ fun x ↦ 4 * Real.pi * x := by
  refine ⟨by fun_prop, fun x hx ↦ ?_, fun h ↦ absurd rfl h⟩
  have := hx.1
  positivity

/-- **The isoperimetric inequality of the plane**: `|∂A|² ≥ 4π |A|`. -/
theorem isoperimetricInequality_complex :
    IsoperimetricInequality 𝓘(ℝ, ℂ) (volume : Measure ℂ) fun x ↦ 4 * Real.pi * x := by
  have hvol : riemannianVolume 𝓘(ℝ, ℂ) ℂ = volume := riemannianVolume_eq_volume
  have hball : ∀ t : ℝ, 0 ≤ t →
      volume (Metric.ball (0 : ℂ) t) = ENNReal.ofReal (Real.pi * t ^ 2) := by
    intro t ht
    rw [Complex.volume_ball, mul_comm Real.pi, ENNReal.ofReal_mul (sq_nonneg t),
      ENNReal.ofReal_pow ht, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [← hvol]
  refine IsoperimetricInequality.of_thickening (v := fun r ↦ Real.pi * r ^ 2)
    (v' := fun r ↦ 2 * Real.pi * r) (R := ⊤)
    (fun x hx ↦ ?_) (fun r _ ↦ ?_) (fun r hr ↦ ?_) ?_
  · have hx0 : 0 < x := hx.1
    refine ⟨Real.sqrt (x / Real.pi), ⟨by positivity, ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_ne_zero]
  · exact ((hasDerivAt_pow 2 r).const_mul Real.pi).congr_deriv (by push_cast; ring)
  · have := hr.1
    exact ⟨by positivity, by ring⟩
  · intro A hA r hr hAr
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [thickening_ofRiemannianMetric, hvol]
    rw [hvol, ← hball r hr.1.le] at hAr
    have h := measure_thickening_ball_le exists_isReflection_complex hA 0 hAr.ge ε
    rwa [thickening_ball hε hr.1, hball _ (add_pos hε hr.1).le, add_comm] at h

end AnalysisToolkit.Isoperimetry
