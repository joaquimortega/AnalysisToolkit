/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Defs
public import AnalysisToolkit.Isoperimetry.Polarization
public import AnalysisToolkit.Isoperimetry.SphereRiesz.Compactness
import AnalysisToolkit.Sphere.Euclidean.Caps

/-!
# Two-point symmetrization of functions on the sphere

For a unit vector `v`, `sphereReflect v` is the reflection in the hyperplane orthogonal to `v`, and
`spherePolarize v f` takes the larger of the values `f(x)`, `f(R x)` on the side `⟨x, v⟩ ≥ 0`.

## Main results

* `measure_lt_spherePolarize`: polarization keeps the distribution function.
* `lipschitzWith_spherePolarize`: it keeps the Lipschitz constant.
* `integral_le_integral_spherePolarize`: it does not decrease the Riesz functional.

**Provenance.** `ConcStab/Riesz/Polarization.lean` of MR4895872 (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace AnalysisToolkit.SphereRiesz

variable {d : ℕ}

/-- The reflection of the sphere in the hyperplane orthogonal to the unit vector `v`. -/
noncomputable def sphereReflect (v x : Sph d) : Sph d :=
  ⟨(ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ.reflection x, by
    simp⟩

/-- The two-point symmetrization of `f`. -/
noncomputable def spherePolarize (v : Sph d) (f : Sph d → ℝ) (x : Sph d) : ℝ :=
  if 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) then
    max (f x) (f (sphereReflect v x)) else min (f x) (f (sphereReflect v x))

/-- Reflections are isometries. -/
theorem dist_sphereReflect (v x y : Sph d) :
    dist (sphereReflect v x) (sphereReflect v y) = dist x y := by
  exact (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ.reflection.dist_map _ _

/-- Reflections are involutions. -/
theorem sphereReflect_sphereReflect (v x : Sph d) : sphereReflect v (sphereReflect v x) = x := by
  exact Subtype.ext ((ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ.reflection_reflection _)

/-- Reflections preserve the area. -/
theorem measurePreserving_sphereReflect (v : Sph d) :
    MeasurePreserving (sphereReflect v) (normSphereMeasure d) (normSphereMeasure d) := by
  have h := measurePreserving_normSphereMeasure_smul
    (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ.reflection
  convert h using 1
  funext x
  exact Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere _ _).symm

/-- Points on the same side are closer than a point and the reflection of the other. -/
theorem dist_le_dist_sphereReflect {v x y : Sph d}
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))
    (hy : 0 ≤ inner ℝ (y : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1)))) :
    dist x y ≤ dist x (sphereReflect v y) := by
  have h := Isoperimetry.inner_reflection_orthogonal_singleton_le hx hy
  have h2 : ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - y‖ ^ 2 ≤
      ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - sphereReflect v y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_eq_of_mem_sphere y,
      norm_eq_of_mem_sphere (sphereReflect v y)]
    -- `sphereReflect v y` has as value the reflection of `y`
    change _ - 2 * inner ℝ _ (y : EuclideanSpace ℝ (Fin (d + 1))) + _ ≤
      _ - 2 * inner ℝ _ ((ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ.reflection y) + _
    linarith
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Two different points are exchanged by a reflection. -/
theorem exists_sphereReflect_eq {x y : Sph d} (hxy : x ≠ y) : ∃ v : Sph d, sphereReflect v x = y ∧
    0 < inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
    ∀ e : Sph d, dist x e < dist y e →
      0 < inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) := by
  set a : EuclideanSpace ℝ (Fin (d + 1)) := (x : EuclideanSpace ℝ (Fin (d + 1))) with ha
  set b : EuclideanSpace ℝ (Fin (d + 1)) := (y : EuclideanSpace ℝ (Fin (d + 1))) with hb
  have ha1 : ‖a‖ = 1 := norm_eq_of_mem_sphere x
  have hb1 : ‖b‖ = 1 := norm_eq_of_mem_sphere y
  have hab : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxy (Subtype.ext h))
  have hv : ‖a - b‖⁻¹ • (a - b) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hab.ne']
  refine ⟨⟨_, hv⟩, Subtype.ext ?_, ?_, fun e he ↦ ?_⟩
  -- the value of `sphereReflect _ a` in the sphere is the reflection of `a`
  · change (ℝ ∙ (‖a - b‖⁻¹ • (a - b)))ᗮ.reflection a = b
    simp only [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hab.ne'))]
    exact Submodule.reflection_sub (ha1.trans hb1.symm)
  -- unfold the side condition of `a`: a positive inner product with the normal
  · change 0 < inner ℝ a (‖a - b‖⁻¹ • (a - b))
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, ha1]
    have h := norm_sub_sq_real a b
    rw [ha1, hb1] at h
    have : 0 < ‖a - b‖ ^ 2 := by positivity
    exact mul_pos (inv_pos.2 hab) (by linarith)
  -- unfold the side condition of `e`: a positive inner product with the normal
  · change 0 < inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (‖a - b‖⁻¹ • (a - b))
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← ha, ← hb] at he
    have h := pow_lt_pow_left₀ he (norm_nonneg _) two_ne_zero
    rw [norm_sub_sq_real, norm_sub_sq_real, ha1, hb1, real_inner_comm _ a,
      real_inner_comm _ b] at h
    rw [real_inner_smul_right, inner_sub_right]
    exact mul_pos (inv_pos.2 hab) (by linarith)

/-- `sphereReflect v` is a reflection in the sense of `Isoperimetry.IsReflection`. -/
theorem isReflection_sphereReflect (v : Sph d) :
    Isoperimetry.IsReflection (normSphereMeasure d) (sphereReflect v)
      fun x : Sph d ↦ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1)))
        (v : EuclideanSpace ℝ (Fin (d + 1))) where
  isometry := Isometry.of_dist_eq (dist_sphereReflect v)
  involutive := sphereReflect_sphereReflect v
  measurePreserving := measurePreserving_sphereReflect v
  continuous := by fun_prop
  apply_reflection x := Isoperimetry.inner_reflection_orthogonal_singleton _ _
  dist_le _ _ hx hy := dist_le_dist_sphereReflect hx hy

/-- The side function changes its sign under the reflection. -/
theorem inner_sphereReflect (v x : Sph d) :
    inner ℝ (sphereReflect v x : EuclideanSpace ℝ (Fin (d + 1)))
        (v : EuclideanSpace ℝ (Fin (d + 1))) =
      -inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) :=
  (isReflection_sphereReflect v).apply_reflection x

/-- The points of the mirror are fixed. -/
private theorem sphereReflect_eq_self {v x : Sph d}
    (hx : inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1)))
      (v : EuclideanSpace ℝ (Fin (d + 1))) = 0) : sphereReflect v x = x :=
  (isReflection_sphereReflect v).apply_eq_self hx

/-- Polarization keeps the distribution function. -/
theorem measure_lt_spherePolarize (v : Sph d) {f : Sph d → ℝ} (hf : Measurable f) (t : ℝ) :
    normSphereMeasure d {x | t < spherePolarize v f x} = normSphereMeasure d {x | t < f x} := by
  have h : {x | t < spherePolarize v f x} = Isoperimetry.polarization (sphereReflect v)
      (fun x : Sph d ↦ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1)))
        (v : EuclideanSpace ℝ (Fin (d + 1)))) {x | t < f x} := by
    ext x
    simp only [spherePolarize, Isoperimetry.polarization, mem_union, mem_inter_iff, mem_preimage,
      mem_ofPred_eq]
    split_ifs with hx
    · simp only [lt_max_iff, hx, true_and]
      tauto
    · simp only [lt_min_iff, hx, false_and, or_false]
  rw [h]
  exact (isReflection_sphereReflect v).measure_polarization (measurableSet_lt measurable_const hf)

/-- Polarization keeps the Lipschitz constant. -/
theorem lipschitzWith_spherePolarize (v : Sph d) {f : Sph d → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) :
    LipschitzWith K (spherePolarize v f) := by
  have hR : ∀ x y, |f (sphereReflect v x) - f (sphereReflect v y)| ≤ K * dist x y := fun x y ↦ by
    rw [← Real.dist_eq, ← dist_sphereReflect v x y]
    exact hf.dist_le_mul _ _
  have hD : ∀ x y, |f x - f y| ≤ K * dist x y := fun x y ↦ by
    rw [← Real.dist_eq]
    exact hf.dist_le_mul _ _
  set s : Sph d → ℝ := fun x ↦ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1)))
    (v : EuclideanSpace ℝ (Fin (d + 1))) with hs
  have hcross : ∀ x y, 0 ≤ s x → s y < 0 →
      |spherePolarize v f x - spherePolarize v f y| ≤ K * dist x y := by
    intro x y hx hy
    have h1 : dist x (sphereReflect v y) ≤ dist x y := by
      have hRy : 0 ≤ s (sphereReflect v y) := by
        simp only [hs, inner_sphereReflect] at hy ⊢
        linarith
      simpa only [sphereReflect_sphereReflect] using dist_le_dist_sphereReflect hx hRy
    have h2 : dist (sphereReflect v x) y ≤ dist x y := by
      rwa [← dist_sphereReflect v, sphereReflect_sphereReflect]
    have hac := hD x y
    have had := (hD x (sphereReflect v y)).trans (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
    have hbc := (hD (sphereReflect v x) y).trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    have hbd := hR x y
    rw [spherePolarize, spherePolarize, ite_eq_left hx, ite_eq_right (not_le.2 hy)]
    rw [abs_le] at hac had hbc hbd ⊢
    rcases max_cases (f x) (f (sphereReflect v x)) with h | h <;>
      rcases min_cases (f y) (f (sphereReflect v y)) with h' | h' <;>
      rw [h.1, h'.1] <;> constructor <;> linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  rcases le_or_gt 0 (s x) with hx | hx <;> rcases le_or_gt 0 (s y) with hy | hy
  · rw [spherePolarize, spherePolarize, ite_eq_left hx, ite_eq_left hy]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hD x y) (hR x y))
  · exact hcross x y hx hy
  · rw [abs_sub_comm, dist_comm]
    exact hcross y x hy hx
  · rw [spherePolarize, spherePolarize, ite_eq_right (not_le.2 hx), ite_eq_right (not_le.2 hy)]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hD x y) (hR x y))

/-- The polarization of a continuous function is measurable and bounded. -/
theorem measurable_spherePolarize (v : Sph d) {f : Sph d → ℝ} (hf : Continuous f) :
    Measurable (spherePolarize v f) ∧ ∃ A, ∀ x, ‖spherePolarize v f x‖ ≤ A := by
  have hR : Measurable (sphereReflect v) := (measurePreserving_sphereReflect v).measurable
  have hfR : Measurable fun x ↦ f (sphereReflect v x) := hf.measurable.comp hR
  refine ⟨Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    (hf.measurable.max hfR) (hf.measurable.min hfR), ?_⟩
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support (.of_compactSpace f)
  refine ⟨A, fun x ↦ ?_⟩
  unfold spherePolarize
  split_ifs
  · rcases max_choice (f x) (f (sphereReflect v x)) with h | h <;> rw [h] <;> exact hA _
  · rcases min_choice (f x) (f (sphereReflect v x)) with h | h <;> rw [h] <;> exact hA _

/-- The two-point inequality for real numbers: `K₁` weighs the pairs of the same order. -/
private theorem two_point_real {K₁ K₂ : ℝ} (h : K₂ ≤ K₁) (a b c d : ℝ) :
    K₁ * (a * c + b * d) + K₂ * (b * c + a * d) ≤
      K₁ * (max a b * max c d + min a b * min c d) +
        K₂ * (min a b * max c d + max a b * min c d) := by
  rcases le_total b a with hab | hab <;> rcases le_total d c with hcd | hcd <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hab, hcd]
  · linarith
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)) (sub_nonneg.2 hcd)]
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)) (sub_nonneg.2 hcd)]
  · linarith

/-- On the side `⟨x, v⟩ ≥ 0` the polarization takes the maximum, and at the mirror image of `x`
the minimum. -/
theorem spherePolarize_of_nonneg (v : Sph d) (f : Sph d → ℝ) {x : Sph d}
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1)))) :
    spherePolarize v f x = max (f x) (f (sphereReflect v x)) ∧
      spherePolarize v f (sphereReflect v x) = min (f x) (f (sphereReflect v x)) := by
  refine ⟨ite_eq_left hx, ?_⟩
  rcases hx.eq_or_lt with h0 | h0
  · rw [sphereReflect_eq_self h0.symm, min_self, spherePolarize, ite_eq_left hx,
      sphereReflect_eq_self h0.symm, max_self]
  · rw [spherePolarize, ite_eq_right (by rw [inner_sphereReflect]; linarith),
      sphereReflect_sphereReflect, min_comm]

/-- The two-point inequality for the four pairs made of `x`, `y` and their mirror images. -/
private theorem two_point (v : Sph d) (f g : Sph d → ℝ) {ψ : ℝ → ℝ} (hψ : Antitone ψ)
    (x y : Sph d) :
    f x * g y * ψ (dist x y) + f (sphereReflect v x) * g y * ψ (dist (sphereReflect v x) y) +
        f x * g (sphereReflect v y) * ψ (dist x (sphereReflect v y)) +
        f (sphereReflect v x) * g (sphereReflect v y) *
          ψ (dist (sphereReflect v x) (sphereReflect v y)) ≤
      spherePolarize v f x * spherePolarize v g y * ψ (dist x y) +
        spherePolarize v f (sphereReflect v x) * spherePolarize v g y *
          ψ (dist (sphereReflect v x) y) +
        spherePolarize v f x * spherePolarize v g (sphereReflect v y) *
          ψ (dist x (sphereReflect v y)) +
        spherePolarize v f (sphereReflect v x) * spherePolarize v g (sphereReflect v y) *
          ψ (dist (sphereReflect v x) (sphereReflect v y)) := by
  have hd : dist (sphereReflect v x) y = dist x (sphereReflect v y) := by
    rw [← dist_sphereReflect v, sphereReflect_sphereReflect]
  rw [dist_sphereReflect, hd]
  -- the side of a point, or of its mirror image
  have side : ∀ (F : Sph d → ℝ) (z : Sph d),
      (0 ≤ inner ℝ (z : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
        spherePolarize v F z = max (F z) (F (sphereReflect v z)) ∧
        spherePolarize v F (sphereReflect v z) = min (F z) (F (sphereReflect v z))) ∨
      (0 ≤ inner ℝ (sphereReflect v z : EuclideanSpace ℝ (Fin (d + 1)))
          (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
        spherePolarize v F z = min (F z) (F (sphereReflect v z)) ∧
        spherePolarize v F (sphereReflect v z) = max (F z) (F (sphereReflect v z))) := by
    intro F z
    rcases le_total 0 (inner ℝ (z : EuclideanSpace ℝ (Fin (d + 1)))
      (v : EuclideanSpace ℝ (Fin (d + 1)))) with h | h
    · exact Or.inl ⟨h, spherePolarize_of_nonneg v F h⟩
    · have h' : 0 ≤ inner ℝ (sphereReflect v z : EuclideanSpace ℝ (Fin (d + 1)))
          (v : EuclideanSpace ℝ (Fin (d + 1))) := by rw [inner_sphereReflect]; linarith
      have := spherePolarize_of_nonneg v F h'
      rw [sphereReflect_sphereReflect, max_comm, min_comm] at this
      exact Or.inr ⟨h', this.2, this.1⟩
  rcases side f x with ⟨hx, e1, e2⟩ | ⟨hx, e1, e2⟩ <;>
    rcases side g y with ⟨hy, e3, e4⟩ | ⟨hy, e3, e4⟩ <;> rw [e1, e2, e3, e4]
  · have h := two_point_real (hψ (dist_le_dist_sphereReflect hx hy)) (f x) (f (sphereReflect v x))
      (g y)
      (g (sphereReflect v y))
    linarith
  · have h1 := dist_le_dist_sphereReflect hx hy
    rw [sphereReflect_sphereReflect] at h1
    have h := two_point_real (hψ h1) (f x) (f (sphereReflect v x)) (g (sphereReflect v y)) (g y)
    rw [max_comm (g (sphereReflect v y)), min_comm (g (sphereReflect v y))] at h
    linarith
  · have h1 := dist_le_dist_sphereReflect hx hy
    rw [hd, dist_sphereReflect] at h1
    have h := two_point_real (hψ h1) (f (sphereReflect v x)) (f x) (g y) (g (sphereReflect v y))
    rw [max_comm (f (sphereReflect v x)), min_comm (f (sphereReflect v x))] at h
    linarith
  · have h1 := dist_le_dist_sphereReflect hx hy
    rw [sphereReflect_sphereReflect, dist_sphereReflect, hd] at h1
    have h := two_point_real (hψ h1) (f (sphereReflect v x)) (f x) (g (sphereReflect v y)) (g y)
    rw [max_comm (f (sphereReflect v x)), min_comm (f (sphereReflect v x)),
      max_comm (g (sphereReflect v y)),
      min_comm (g (sphereReflect v y))] at h
    linarith

/-- A measure preserving map does not change the integral of an almost everywhere strongly
measurable function. Unlike in `MeasurePreserving.integral_comp`, the map need not be a measurable
embedding. -/
theorem integral_comp_self {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : α → α}
    (hT : MeasurePreserving T ν ν) {F : α → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ z, F (T z) ∂ν = ∫ z, F z ∂ν := by
  have h := integral_map (f := F) hT.aemeasurable (by rwa [hT.map_eq])
  rw [hT.map_eq] at h
  exact h.symm

/-- The sum of an integrable function over the four reflections has four times its integral. -/
private theorem integral_four_sphereReflect (v : Sph d) {F : Sph d × Sph d → ℝ}
    (hF : Integrable F ((normSphereMeasure d).prod (normSphereMeasure d))) :
    Integrable (fun p ↦ F p + F (sphereReflect v p.1, p.2) + F (p.1, sphereReflect v p.2) +
        F (sphereReflect v p.1, sphereReflect v p.2))
        ((normSphereMeasure d).prod (normSphereMeasure d)) ∧
      ∫ p, F p + F (sphereReflect v p.1, p.2) + F (p.1, sphereReflect v p.2) +
          F (sphereReflect v p.1, sphereReflect v p.2)
          ∂(normSphereMeasure d).prod (normSphereMeasure d) =
        4 * ∫ p, F p ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  have hR := measurePreserving_sphereReflect v
  have hI := MeasurePreserving.id (normSphereMeasure d)
  have h1 := hR.prod hI
  have h2 := hI.prod hR
  have h3 := hR.prod hR
  have i1 : Integrable (fun p : Sph d × Sph d ↦ F (sphereReflect v p.1, p.2))
      ((normSphereMeasure d).prod (normSphereMeasure d)) := h1.integrable_comp_of_integrable hF
  have i2 : Integrable (fun p : Sph d × Sph d ↦ F (p.1, sphereReflect v p.2))
      ((normSphereMeasure d).prod (normSphereMeasure d)) := h2.integrable_comp_of_integrable hF
  have i3 : Integrable (fun p : Sph d × Sph d ↦ F (sphereReflect v p.1, sphereReflect v p.2))
      ((normSphereMeasure d).prod (normSphereMeasure d)) := h3.integrable_comp_of_integrable hF
  have j1 : ∫ p : Sph d × Sph d, F (sphereReflect v p.1, p.2)
      ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫ p, F p ∂(normSphereMeasure d).prod (normSphereMeasure d) := integral_comp_self h1 hF.1
  have j2 : ∫ p : Sph d × Sph d, F (p.1, sphereReflect v p.2)
      ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫ p, F p ∂(normSphereMeasure d).prod (normSphereMeasure d) := integral_comp_self h2 hF.1
  have j3 : ∫ p : Sph d × Sph d, F (sphereReflect v p.1, sphereReflect v p.2)
      ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫ p, F p ∂(normSphereMeasure d).prod (normSphereMeasure d) := integral_comp_self h3 hF.1
  have k1 : Integrable (fun p : Sph d × Sph d ↦ F p + F (sphereReflect v p.1, p.2))
      ((normSphereMeasure d).prod (normSphereMeasure d)) := hF.add i1
  have k2 : Integrable (fun p : Sph d × Sph d ↦
      F p + F (sphereReflect v p.1, p.2) + F (p.1, sphereReflect v p.2))
      ((normSphereMeasure d).prod (normSphereMeasure d)) := k1.add i2
  refine ⟨k2.add i3, ?_⟩
  rw [integral_add k2 i3, integral_add k1 i2, integral_add hF i1, j1, j2, j3]
  ring

/-- Two-point inequality for the Riesz functional. -/
theorem integral_le_integral_spherePolarize (v : Sph d) {f g : Sph d → ℝ} (hf : Continuous f)
    (hg : Continuous g) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∫ x, ∫ y, f x * g y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d ≤
      ∫ x, ∫ y, spherePolarize v f x * spherePolarize v g y * φ (dist x y)
        ∂normSphereMeasure d ∂normSphereMeasure d := by
  -- replace `φ` by an antitone function on `ℝ`
  set ψ : ℝ → ℝ := fun t ↦ φ (max t 0) with hψ
  have hψa : Antitone ψ := fun a b hab ↦
    hφ (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hφψ : ∀ x y : Sph d, φ (dist x y) = ψ (dist x y) := fun x y ↦ by
    simp only [hψ, max_eq_left dist_nonneg]
  simp only [hφψ]
  have hψb : ∀ x y : Sph d, ‖ψ (dist x y)‖ ≤ max ‖ψ 2‖ ‖ψ 0‖ := fun x y ↦
    abs_le_max_abs_abs (hψa (sphere_dist_le_two x y)) (hψa dist_nonneg)
  have hint : ∀ a b : Sph d → ℝ, Measurable a → Measurable b → (∃ A, ∀ x, ‖a x‖ ≤ A) →
      (∃ B, ∀ x, ‖b x‖ ≤ B) → Integrable (fun p : Sph d × Sph d ↦
        a p.1 * b p.2 * ψ (dist p.1 p.2)) ((normSphereMeasure d).prod (normSphereMeasure d)) :=
    fun a b ha hb ⟨_, hA⟩ ⟨_, hB⟩ ↦
      integrable_pairing (hψa.measurable.comp measurable_dist) ha hb (fun p ↦ hψb p.1 p.2) hA hB
  obtain ⟨hfm, hfb⟩ := measurable_spherePolarize v hf
  obtain ⟨hgm, hgb⟩ := measurable_spherePolarize v hg
  have hfb' := hf.bounded_above_of_compact_support (.of_compactSpace f)
  have hgb' := hg.bounded_above_of_compact_support (.of_compactSpace g)
  have hF := hint f g hf.measurable hg.measurable hfb' hgb'
  have hG := hint _ _ hfm hgm hfb hgb
  rw [integral_integral hF, integral_integral hG]
  have h1 := integral_four_sphereReflect v hF
  have h2 := integral_four_sphereReflect v hG
  have h := integral_mono h1.1 h2.1 fun p ↦ two_point v f g hψa p.1 p.2
  rw [h1.2, h2.2] at h
  linarith

end AnalysisToolkit.SphereRiesz
