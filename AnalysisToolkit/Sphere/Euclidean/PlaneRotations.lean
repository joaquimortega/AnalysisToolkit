/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Geodesic
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Rotations in a plane

`planeRotation h t` is the linear isometry that rotates by the angle `t` in the plane of the
orthonormal pair `![a, b]`, from `a` towards `b`, and is the identity on the orthogonal complement.
It acts on the unit sphere by `planeRotation h t • x`, so that the invariance of the surface
measure and of the polynomials under linear isometries applies to it.

Tau Ceti has `TauCeti.LinearIsometry.planeRotation`, indexed by `Circle` and by an isometric
embedding of `ℂ`; its module (`Analysis.InnerProductSpace.PlaneRotation`) is not compiled in the
package store, so the rotations are built here.

**Provenance.** `EquivalentNorms/SpherePoly.lean` of MR2418285 and
`HarmonicEnsemble/Sphere/SpherePoly.lean` of MR3550366 (same author, Apache-2.0), now in any real
inner product space.
-/

public noncomputable section

open Metric Set

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : E}

/-- The vector `x` after a rotation by the angle `t` in the plane of `a` and `b`, from `a` towards
`b`. A rotation only if `![a, b]` is orthonormal. -/
@[expose] def planeRotationFun (a b : E) (t : ℝ) (x : E) : E :=
  x + Real.sin t • (inner ℝ x a • b - inner ℝ x b • a) +
    (Real.cos t - 1) • (inner ℝ x a • a + inner ℝ x b • b)

private theorem norm_fst (h : Orthonormal ℝ ![a, b]) : ‖a‖ = 1 := by simpa using h.1 0

private theorem norm_snd (h : Orthonormal ℝ ![a, b]) : ‖b‖ = 1 := by simpa using h.1 1

private theorem inner_fst_snd (h : Orthonormal ℝ ![a, b]) : inner ℝ a b = 0 := by
  simpa using h.2 (show (0 : Fin 2) ≠ 1 by decide)

/-- A rotation only changes the components along `a` and `b`. -/
private theorem planeRotationFun_eq (a b : E) (t : ℝ) (x : E) :
    planeRotationFun a b t x =
      x + ((Real.cos t - 1) * inner ℝ x a - Real.sin t * inner ℝ x b) • a +
        (Real.sin t * inner ℝ x a + (Real.cos t - 1) * inner ℝ x b) • b := by
  rw [planeRotationFun]
  module

/-- The component along `a` of the rotated vector. -/
theorem inner_planeRotationFun_left {a b : E} (h : Orthonormal ℝ ![a, b]) (t : ℝ) (x : E) :
    inner ℝ (planeRotationFun a b t x) a = Real.cos t * inner ℝ x a - Real.sin t * inner ℝ x b := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact inner_fst_snd h
  rw [planeRotationFun_eq, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hba,
    real_inner_self_eq_norm_sq, norm_fst h]
  ring

/-- The component along `b` of the rotated vector. -/
theorem inner_planeRotationFun_right {a b : E} (h : Orthonormal ℝ ![a, b]) (t : ℝ) (x : E) :
    inner ℝ (planeRotationFun a b t x) b = Real.sin t * inner ℝ x a + Real.cos t * inner ℝ x b := by
  rw [planeRotationFun_eq, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left,
    inner_fst_snd h, real_inner_self_eq_norm_sq, norm_snd h]
  ring

/-- The square of the norm of a vector of the plane of `a` and `b`. -/
private theorem norm_sq_smul_add_smul {a b : E} (h : Orthonormal ℝ ![a, b]) (p q : ℝ) :
    ‖p • a + q • b‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    inner_fst_snd h, norm_fst h, norm_snd h]
  simp

/-- A rotation in the plane of an orthonormal pair preserves the norm. -/
theorem norm_planeRotationFun {a b : E} (h : Orthonormal ℝ ![a, b]) (t : ℝ) (x : E) :
    ‖planeRotationFun a b t x‖ = ‖x‖ := by
  have hsq : ‖planeRotationFun a b t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [planeRotationFun_eq, add_assoc, norm_add_sq_real, norm_sq_smul_add_smul h, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    linear_combination (inner ℝ x a ^ 2 + inner ℝ x b ^ 2) * Real.sin_sq_add_cos_sq t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The rotations of one plane compose: the angles add. -/
theorem planeRotationFun_add (h : Orthonormal ℝ ![a, b]) (s t : ℝ) (x : E) :
    planeRotationFun a b (s + t) x = planeRotationFun a b s (planeRotationFun a b t x) := by
  rw [planeRotationFun_eq a b s (planeRotationFun a b t x), inner_planeRotationFun_left h,
    inner_planeRotationFun_right h, planeRotationFun_eq, planeRotationFun_eq, Real.cos_add,
    Real.sin_add]
  module

/-- The rotation by the angle `0` is the identity. -/
@[simp]
theorem planeRotationFun_zero (a b x : E) : planeRotationFun a b 0 x = x := by
  simp [planeRotationFun]

/-- The linear isometry that rotates by the angle `t` in the plane of the orthonormal pair
`![a, b]`, from `a` towards `b`. -/
@[expose] def planeRotation (h : Orthonormal ℝ ![a, b]) (t : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun := planeRotationFun a b t
  invFun := planeRotationFun a b (-t)
  map_add' x y := by
    simp only [planeRotationFun, inner_add_left]
    module
  map_smul' c x := by
    simp only [planeRotationFun, real_inner_smul_left, RingHom.id_apply]
    module
  left_inv x := by
    rw [← planeRotationFun_add h, neg_add_cancel, planeRotationFun_zero]
  right_inv x := by
    rw [← planeRotationFun_add h, add_neg_cancel, planeRotationFun_zero]
  norm_map' := norm_planeRotationFun h t

/-- The value of `planeRotation`. -/
theorem planeRotation_apply (h : Orthonormal ℝ ![a, b]) (t : ℝ) (x : E) :
    planeRotation h t x = planeRotationFun a b t x :=
  rfl

/-- The action of `planeRotation` on the unit sphere. -/
theorem coe_planeRotation_smul (h : Orthonormal ℝ ![a, b]) (t : ℝ) (x : sphere (0 : E) 1) :
    ((planeRotation h t • x : sphere (0 : E) 1) : E) = planeRotationFun a b t x := by
  rw [LinearIsometryEquiv.coe_smul_unitSphere, planeRotation_apply]

/-- The rotation by the angle `0` is the identity. -/
@[simp]
theorem planeRotation_zero_smul (h : Orthonormal ℝ ![a, b]) (x : sphere (0 : E) 1) :
    planeRotation h 0 • x = x :=
  Subtype.ext (by rw [coe_planeRotation_smul, planeRotationFun_zero])

/-- The rotation moves `a` along the great circle of `a` and `b`. -/
theorem coe_planeRotation_smul_of_eq (h : Orthonormal ℝ ![a, b]) (t : ℝ) {x : sphere (0 : E) 1}
    (hx : (x : E) = a) :
    ((planeRotation h t • x : sphere (0 : E) 1) : E) = Real.cos t • a + Real.sin t • b := by
  rw [coe_planeRotation_smul, planeRotationFun_eq, hx, real_inner_self_eq_norm_sq, norm_fst h,
    inner_fst_snd h]
  module

/-- A rotation by the angle `t` moves no point of the sphere more than `|t|`. -/
theorem dist_planeRotation_smul_le (h : Orthonormal ℝ ![a, b]) (t : ℝ) (x : sphere (0 : E) 1) :
    dist (planeRotation h t • x) x ≤ |t| := by
  have hx : ‖(x : E)‖ = 1 := by simp
  set α := inner ℝ (x : E) a with hα
  set β := inner ℝ (x : E) b with hβ
  have hbessel : α ^ 2 + β ^ 2 ≤ 1 := by
    have h0 := sq_nonneg ‖(x : E) - (α • a + β • b)‖
    rw [norm_sub_sq_real, norm_sq_smul_add_smul h, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← hα, ← hβ, hx] at h0
    linarith
  have hsub : planeRotationFun a b t x - (x : E) =
      ((Real.cos t - 1) * α - Real.sin t * β) • a +
        (Real.sin t * α + (Real.cos t - 1) * β) • b := by
    rw [planeRotationFun_eq, ← hα, ← hβ]
    module
  have hsq : dist (planeRotation h t • x) x ^ 2 = (2 - 2 * Real.cos t) * (α ^ 2 + β ^ 2) := by
    rw [Subtype.dist_eq, coe_planeRotation_smul, dist_eq_norm, hsub, norm_sq_smul_add_smul h]
    linear_combination (α ^ 2 + β ^ 2) * Real.sin_sq_add_cos_sq t
  refine (sq_le_sq₀ dist_nonneg (abs_nonneg t)).1 ?_
  rw [sq_abs, hsq]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 := Real.cos_le_one t
  exact (mul_le_of_le_one_right (by linarith) hbessel).trans (by linarith)

end AnalysisToolkit
