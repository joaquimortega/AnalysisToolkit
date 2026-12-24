/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Polynomials
public import AnalysisToolkit.Sphere.Euclidean.PlaneRotations

/-!
# Derivatives of polynomials along rotations

The derivative of `restrictSphere d q` along the rotations of the plane of an orthonormal pair
`![a, b]` is the restriction of the polynomial `rotDeriv a b q = ∑_{i,j} a_i b_j (X_i ∂_j - X_j
∂_i) q`, whose degree is not larger. This replaces covariant derivatives on the sphere.

**Provenance.** `HarmonicEnsemble/Sphere/SpherePoly.lean` of MR3550366 and
`EquivalentNorms/SpherePoly.lean` of MR2418285 (same author, Apache-2.0).
-/

public noncomputable section

open MeasureTheory Metric Set

namespace AnalysisToolkit

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-! ### Derivatives along rotations -/

/-- The angular derivative `X_i ∂_j - X_j ∂_i`. -/
@[expose] def angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  .X i * MvPolynomial.pderiv j q - .X j * MvPolynomial.pderiv i q

/-- The derivative along the rotations in the plane of `a` and `b`:
`∑_{i,j} a_i b_j (X_i ∂_j - X_j ∂_i)`. -/
@[expose] def rotDeriv (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ i, ∑ j, .C ((a i * b j : ℝ) : ℂ) * angDeriv i j q

/-- For `i ≠ j` the angular derivative belongs to a pair of vectors of the canonical basis. -/
theorem orthonormal_single_pair {i j : Fin (d + 1)} (hij : i ≠ j) :
    Orthonormal ℝ ![(EuclideanSpace.single i (1 : ℝ) : 𝔼 d), EuclideanSpace.single j 1] :=
  orthonormal_pair (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left, hij])

/-- For two vectors of the canonical basis the derivative along the rotations is the angular
derivative. -/
theorem rotDeriv_single (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    rotDeriv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) q = angDeriv i j q := by
  rw [rotDeriv, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The chain rule for a polynomial along a curve. -/
private theorem hasDerivAt_eval_curve {γ : Fin (d + 1) → ℝ → ℂ} {γ' : Fin (d + 1) → ℂ} {t : ℝ}
    (hγ : ∀ k, HasDerivAt (γ k) (γ' k) t) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (fun k ↦ γ k s) q)
      (∑ k, γ' k * MvPolynomial.eval (fun k ↦ γ k t) (MvPolynomial.pderiv k q)) t := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.fun_mul (hγ i)).congr_deriv ?_
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

/-- The derivative of a rotation. -/
private theorem hasDerivAt_planeRotationFun {a b : 𝔼 d} (h : Orthonormal ℝ ![a, b]) (x : 𝔼 d)
    (t : ℝ) : HasDerivAt (fun s ↦ planeRotationFun a b s x)
      (inner ℝ (planeRotationFun a b t x) a • b -
        inner ℝ (planeRotationFun a b t x) b • a) t := by
  have h1 := ((Real.hasDerivAt_sin t).smul_const
    (inner ℝ x a • b - inner ℝ x b • a)).const_add x
  have h2 := ((Real.hasDerivAt_cos t).sub_const 1).smul_const (inner ℝ x a • a + inner ℝ x b • b)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [inner_planeRotationFun_left h, inner_planeRotationFun_right h]
  module

/-- `rotDeriv`, evaluated at a point, is the directional derivative along the rotation. -/
private theorem eval_rotDeriv (a b y : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (rotDeriv a b q) =
      ∑ k, (((inner ℝ y a • b - inner ℝ y b • a) k : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (MvPolynomial.pderiv k q) := by
  set D := fun k ↦ MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (MvPolynomial.pderiv k q) with hD
  have hinner : ∀ c : 𝔼 d, ((inner ℝ y c : ℝ) : ℂ) = ∑ i, (c i : ℂ) * (y i : ℂ) := by
    intro c
    simp [PiLp.inner_apply]
  have hL : MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (rotDeriv a b q) =
      ∑ i, ∑ j, ((a i : ℂ) * (y i : ℂ) * ((b j : ℂ) * D j) -
        (b j : ℂ) * (y j : ℂ) * ((a i : ℂ) * D i)) := by
    simp only [rotDeriv, angDeriv, map_sum, map_mul, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Complex.ofReal_mul, hD]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hR : ∑ k, (((inner ℝ y a • b - inner ℝ y b • a) k : ℝ) : ℂ) * D k =
      (inner ℝ y a : ℂ) * ∑ j, (b j : ℂ) * D j - (inner ℝ y b : ℂ) * ∑ i, (a i : ℂ) * D i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  rw [hL, hR, hinner, hinner, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- The derivative of a polynomial along the rotations of the plane of `a` and `b` is the
restriction of `rotDeriv a b q`. -/
theorem hasDerivAt_restrictSphere_planeRotation {a b : 𝔼 d} (h : Orthonormal ℝ ![a, b])
    (q : MvPolynomial (Fin (d + 1)) ℂ) (x : Sph d) (t : ℝ) :
    HasDerivAt (fun s ↦ restrictSphere d q (planeRotation h s • x))
      (restrictSphere d (rotDeriv a b q) (planeRotation h t • x)) t := by
  have hγ : ∀ k, HasDerivAt (fun s ↦ ((planeRotationFun a b s x k : ℝ) : ℂ))
      (((inner ℝ (planeRotationFun a b t x) a • b -
        inner ℝ (planeRotationFun a b t x) b • a) k : ℝ) : ℂ) t :=
    fun k ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_planeRotationFun h (x : 𝔼 d) t)).ofReal_comp
  simp only [restrictSphere_apply, coe_planeRotation_smul]
  rw [eval_rotDeriv]
  exact hasDerivAt_eval_curve hγ q

/-! ### Degrees -/

private theorem totalDegree_X_mul_pderiv_le (i j : Fin (d + 1))
    (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (.X i * MvPolynomial.pderiv j q).totalDegree ≤ q.totalDegree := by
  rcases eq_or_ne (MvPolynomial.pderiv j q) 0 with h | h
  · simp [h]
  have hq : q.totalDegree ≠ 0 := fun h0 ↦ h <| by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0, MvPolynomial.pderiv_C]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := MvPolynomial.totalDegree_pderiv_le j q
  rw [MvPolynomial.totalDegree_X]
  omega

/-- An angular derivative does not increase the total degree. -/
theorem totalDegree_angDeriv_le (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (angDeriv i j q).totalDegree ≤ q.totalDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (totalDegree_X_mul_pderiv_le i j q) (totalDegree_X_mul_pderiv_le j i q))

/-- The derivative along rotations does not increase the total degree. -/
theorem totalDegree_rotDeriv_le (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (rotDeriv a b q).totalDegree ≤ q.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_angDeriv_le i j q

end AnalysisToolkit
