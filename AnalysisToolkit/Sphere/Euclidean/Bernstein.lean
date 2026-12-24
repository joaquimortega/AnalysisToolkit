/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Derivatives
public import AnalysisToolkit.CirclePolynomials.Trigonometric

/-!
# Bernstein's inequality for polynomials on the sphere

A polynomial of degree at most `L`, along the orbit of a point under the rotations of one plane, is
a trigonometric polynomial of degree at most `L`. Hence the derivatives along rotations of a
polynomial on `𝕊^d` are bounded by `L` times its maximum, and it is Lipschitz with constant
`L ‖Q‖` for the geodesic distance.

## Main results

* `norm_restrictSphere_rotDeriv_le`, `norm_restrictSphere_angDeriv_le`.
* `norm_sub_le_geoDist_of_mem_spherePolys`, `norm_sub_le_dist_of_mem_spherePolys`.
* `half_le_eval_zonal`: a zonal polynomial with values in `[0, 1]` and value `1` at its pole is at
  least `1/2` nearby.

**Provenance.** `EquivalentNorms/SpherePoly.lean` of MR2418285 and
`FeketeSphere/Sphere/LocalBound.lean` of MR2726443 (same author, Apache-2.0). The constants `9 L`
and `18 L` of the sources are now `L` and `2 L`, and `1/(36 L)` is `1/(4 L)`.
-/

public section

open MeasureTheory Metric Set
open scoped Polynomial

namespace AnalysisToolkit

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The coordinates of a rotating point are trigonometric polynomials of degree one. -/
private theorem isTrigPolyLE_planeRotationFun_apply (a b x : 𝔼 d) (k : Fin (d + 1)) :
    IsTrigPolyLE 1 fun t ↦ ((planeRotationFun a b t x k : ℝ) : ℂ) := by
  set u := inner ℝ x a * b k - inner ℝ x b * a k
  set v := inner ℝ x a * a k + inner ℝ x b * b k
  have h : (fun t ↦ ((planeRotationFun a b t x k : ℝ) : ℂ)) =
      (fun _ ↦ (x k : ℂ) - v) + (fun t ↦ (Real.sin t : ℂ)) * (fun _ ↦ (u : ℂ)) +
        (fun t ↦ (Real.cos t : ℂ)) * fun _ ↦ (v : ℂ) := by
    funext t
    simp only [planeRotationFun, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, v,
      Pi.add_apply, Pi.mul_apply]
    push_cast
    ring
  rw [h]
  exact ((IsTrigPolyLE.const 1 _).add (IsTrigPolyLE.sin.mul (IsTrigPolyLE.const 0 _))).add
    (IsTrigPolyLE.cos.mul (IsTrigPolyLE.const 0 _))

/-- A polynomial of degree at most `L`, along the orbit of a point under the rotations of one
plane, is a trigonometric polynomial of degree at most `L`. -/
theorem isTrigPolyLE_restrictSphere_planeRotation {a b : 𝔼 d} (h : Orthonormal ℝ ![a, b]) {q :
    MvPolynomial (Fin (d + 1)) ℂ}
    {L : ℕ} (hq : q.totalDegree ≤ L) (x : Sph d) : IsTrigPolyLE L fun t ↦ restrictSphere d q
      (planeRotation h t • x) := by
  simp only [restrictSphere_apply, MvPolynomial.eval_eq']
  refine IsTrigPolyLE.sum _ fun m hm ↦ ?_
  have hmon := IsTrigPolyLE.prod Finset.univ (n := fun i ↦ m i * 1)
    (F := fun i ↦ (fun t ↦ ((planeRotationFun a b t x i : ℝ) : ℂ)) ^ m i)
    fun i _ ↦ (isTrigPolyLE_planeRotationFun_apply a b x i).pow (m i)
  have hdeg : ∑ i, m i * 1 ≤ L := by
    refine le_trans (le_of_eq ?_) ((MvPolynomial.le_totalDegree hm).trans hq)
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp
  have := (IsTrigPolyLE.const 0 (q.coeff m)).mul (hmon.mono hdeg)
  rw [zero_add] at this
  convert this using 1
  funext t
  simp [planeRotation_apply]

/-- **Bernstein's inequality** on the sphere: the derivative along the rotations of one plane of a
polynomial of degree at most `L` is bounded by `L` times the maximum of the polynomial. -/
theorem norm_restrictSphere_rotDeriv_le {a b : 𝔼 d} (h : Orthonormal ℝ ![a, b])
    {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ} (hq : q.totalDegree ≤ L) :
    ‖restrictSphere d (rotDeriv a b q)‖ ≤ L * ‖restrictSphere d q‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  have hb := (isTrigPolyLE_restrictSphere_planeRotation h hq x).norm_deriv_le
    (fun t ↦ (restrictSphere d q).norm_coe_le_norm (planeRotation h t • x)) 0
  rwa [(hasDerivAt_restrictSphere_planeRotation h q x 0).deriv, planeRotation_zero_smul] at hb

/-- Bernstein's inequality for the angular derivatives. -/
theorem norm_restrictSphere_angDeriv_le (i j : Fin (d + 1)) {q : MvPolynomial (Fin (d + 1)) ℂ}
    {L : ℕ} (hq : q.totalDegree ≤ L) :
    ‖restrictSphere d (angDeriv i j q)‖ ≤ L * ‖restrictSphere d q‖ := by
  by_cases hij : i = j
  · subst hij
    rw [angDeriv, sub_self, map_zero, norm_zero]
    positivity
  rw [← rotDeriv_single]
  exact norm_restrictSphere_rotDeriv_le (orthonormal_single_pair hij) hq

/-- The case `d ≥ 1` of `norm_sub_le_geoDist_of_mem_spherePolys`. -/
private theorem norm_sub_le_geoDist_of_one_le (hd : 1 ≤ d) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ spherePolys d L) (u v : Sph d) : ‖Q u - Q v‖ ≤ L * ‖Q‖ * geoDist u v := by
  obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
  have hrank : 1 < Module.rank ℝ (𝔼 d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hd
  obtain ⟨b, h, hv⟩ := exists_orthonormal_geodesic hrank u v
  have hrot : planeRotation h (geoDist u v) • u = v :=
    Subtype.ext ((coe_planeRotation_smul_of_eq h _ rfl).trans hv.symm)
  set f : ℝ → ℂ := fun t ↦ restrictSphere d q (planeRotation h t • u) with hf
  have htrig : IsTrigPolyLE L f := isTrigPolyLE_restrictSphere_planeRotation h hq u
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f)
    (C := L * ‖restrictSphere d q‖) (fun t _ ↦ htrig.differentiable t)
    (fun t _ ↦ htrig.norm_deriv_le
      (fun s ↦ (restrictSphere d q).norm_coe_le_norm (planeRotation h s • u)) t)
    (mem_univ (geoDist u v)) (mem_univ 0)
  simpa only [hf, planeRotation_zero_smul, hrot, zero_sub, norm_neg,
    Real.norm_of_nonneg (geoDist_nonneg u v)] using hmv

/-- A polynomial of degree at most `L` on `𝕊^d` is Lipschitz with constant `L ‖Q‖` for the
geodesic distance. -/
theorem norm_sub_le_geoDist_of_mem_spherePolys {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ spherePolys d L) (u v : Sph d) : ‖Q u - Q v‖ ≤ L * ‖Q‖ * geoDist u v := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  swap
  · exact norm_sub_le_geoDist_of_one_le hd hQ u v
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨c, hc⟩ := exists_eq_const_of_mem_spherePolys_zero hQ
    simp [hc]
  rcases eq_or_ne u v with rfl | huv
  · simp
  -- the sphere `𝕊^0` has two points, at distance `π`
  have hsq (w : Sph 0) : (w : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 = 1 := by
    have := norm_eq_of_mem_sphere w
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa using this
  have h0 : (u : EuclideanSpace ℝ (Fin 1)) 0 ≠ (v : EuclideanSpace ℝ (Fin 1)) 0 := fun h ↦ by
    refine huv (Subtype.ext ?_)
    ext i
    fin_cases i
    exact h
  have h1 : v = -u := by
    have h2 := (sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq v).trans (hsq u).symm)).resolve_left h0.symm
    refine Subtype.ext ?_
    ext i
    fin_cases i
    exact h2
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  calc ‖Q u - Q v‖ ≤ ‖Q‖ + ‖Q‖ :=
        (norm_sub_le _ _).trans (add_le_add (Q.norm_coe_le_norm u) (Q.norm_coe_le_norm v))
    _ ≤ 1 * ‖Q‖ * Real.pi := by nlinarith [norm_nonneg Q, Real.pi_gt_three]
    _ ≤ L * ‖Q‖ * geoDist u v := by
        rw [h1, geoDist_neg_self_right]
        gcongr

/-- A polynomial of degree at most `L` on `𝕊^d` is Lipschitz with constant `2 L ‖Q‖` for the
chordal distance `‖u - v‖`. -/
theorem norm_sub_le_dist_of_mem_spherePolys {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ spherePolys d L) (u v : Sph d) : ‖Q u - Q v‖ ≤ 2 * L * ‖Q‖ * dist u v := by
  refine (norm_sub_le_geoDist_of_mem_spherePolys hQ u v).trans ?_
  have := mul_le_mul_of_nonneg_left (geoDist_le_two_mul_dist u v)
    (by positivity : (0 : ℝ) ≤ L * ‖Q‖)
  linarith

/-- A zonal polynomial of degree at most `L` with `G 1 = 1` and `0 ≤ G ≤ 1` on `[-1, 1]` is at
least `1/2` on the chordal ball of radius `1/(4 L)` around its pole. -/
theorem half_le_eval_zonal {L : ℕ} (hL : 1 ≤ L) {G : ℝ[X]}
    (hG : G.natDegree ≤ L) (hG1 : G.eval 1 = 1)
    (hG01 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) {u v : Sph d}
    (hv : dist u v ≤ 1 / (4 * L)) :
    (1 : ℝ) / 2 ≤ G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) := by
  obtain ⟨Z, hZ, hZu⟩ := exists_zonal_mem_spherePolys u hG
  have hZ1 : ‖Z‖ ≤ 1 := by
    refine (Z.norm_le zero_le_one).2 fun w ↦ ?_
    have hw := hG01 (inner ℝ (w : 𝔼 d) (u : 𝔼 d))
      (real_inner_mem_Icc_of_norm_eq_one (norm_eq_of_mem_sphere w) (norm_eq_of_mem_sphere u))
    rw [hZu, Complex.norm_real, Real.norm_of_nonneg hw.1]
    exact hw.2
  have h1 := norm_sub_le_dist_of_mem_spherePolys hZ u v
  have h2 : 2 * (L : ℝ) * ‖Z‖ * dist u v ≤ 1 / 2 := by
    calc 2 * (L : ℝ) * ‖Z‖ * dist u v ≤ 2 * L * 1 * (1 / (4 * L)) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  rw [hZu, hZu, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, hG1,
    ← Complex.ofReal_sub, Complex.norm_real, real_inner_comm] at h1
  have h3 := (le_abs_self _).trans (h1.trans h2)
  linarith

end AnalysisToolkit
