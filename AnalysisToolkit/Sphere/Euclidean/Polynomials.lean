/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Caps
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Polynomials on the sphere

Basic properties of the spaces `spherePolys d L` of the restrictions to `𝕊^d` of the polynomials
of degree at most `L`: products, the zonal polynomials `u ↦ g ⟨u, z⟩`, invariance under linear
isometries.

## Main results

* `restrictSphere_eq_sphereEval`: the restriction is Tau Ceti's `MvPolynomial.sphereEval`.
* `mem_spherePolys`, `mul_mem_spherePolys`, `exists_zonal_mem_spherePolys`,
  `exists_mem_spherePolys_smul`.

**Provenance.** `HarmonicEnsemble/Sphere/{SpherePoly, CapMeasure}.lean` of MR3550366 and
`FeketeSphere/Sphere/SpherePoly.lean` of MR2726443 (same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set
open scoped Polynomial

namespace AnalysisToolkit

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The restriction to the sphere is Tau Ceti's `MvPolynomial.sphereEval`. -/
theorem restrictSphere_eq_sphereEval :
    restrictSphere d = MvPolynomial.sphereEval (σ := Fin (d + 1)) (R := ℂ) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  ext u
  simp [restrictSphere, complexSphereCoord, MvPolynomial.sphereEval_apply]

/-- The value of `restrictSphere d q` at `u` is the value of `q` at the coordinates of `u`. -/
theorem restrictSphere_apply (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) :
    restrictSphere d q u = MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) q := by
  have h : (ContinuousMap.evalAlgHom ℂ ℂ u).comp (restrictSphere d) =
      MvPolynomial.aeval fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [restrictSphere, complexSphereCoord]
  exact congr($h q)

/-- `Q ∈ spherePolys d L` if and only if `Q` is the restriction of a polynomial of total degree at
most `L`. -/
theorem mem_spherePolys {L : ℕ} {Q : C(Sph d, ℂ)} :
    Q ∈ spherePolys d L ↔
      ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ restrictSphere d q = Q := by
  simp [spherePolys, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

/-- The spaces `spherePolys d L` increase with `L`. -/
theorem spherePolys_mono {L M : ℕ} (h : L ≤ M) : spherePolys d L ≤ spherePolys d M := by
  intro Q hQ
  obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
  exact mem_spherePolys.2 ⟨q, hq.trans h, rfl⟩

/-- `spherePolys d L` is stable under complex conjugation. -/
theorem star_mem_spherePolys {L : ℕ} {Q : C(Sph d, ℂ)} (hQ : Q ∈ spherePolys d L) :
    star Q ∈ spherePolys d L := by
  obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
  refine mem_spherePolys.2 ⟨MvPolynomial.map (starRingEnd ℂ) q,
    (MvPolynomial.totalDegree_le_of_support_subset (MvPolynomial.support_map_subset _ _)).trans hq,
    ?_⟩
  rw [restrictSphere_eq_sphereEval]
  exact (MvPolynomial.star_sphereEval q).symm

/-- The constant function `1` belongs to every `spherePolys d L`. -/
theorem one_mem_spherePolys (L : ℕ) : (1 : C(Sph d, ℂ)) ∈ spherePolys d L :=
  mem_spherePolys.2 ⟨1, by simp, map_one _⟩

/-- The product of elements of `spherePolys d L` and `spherePolys d M` belongs to
`spherePolys d (L + M)`. -/
theorem mul_mem_spherePolys {L M : ℕ} {P Q : C(Sph d, ℂ)} (hP : P ∈ spherePolys d L)
    (hQ : Q ∈ spherePolys d M) : P * Q ∈ spherePolys d (L + M) := by
  obtain ⟨p, hp, rfl⟩ := mem_spherePolys.1 hP
  obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
  exact mem_spherePolys.2
    ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (add_le_add hp hq), map_mul _ _ _⟩

/-- The `k`-th power of an element of `spherePolys d L` belongs to `spherePolys d (k * L)`. -/
theorem pow_mem_spherePolys {L : ℕ} {P : C(Sph d, ℂ)} (hP : P ∈ spherePolys d L) (k : ℕ) :
    P ^ k ∈ spherePolys d (k * L) := by
  induction k with
  | zero => simpa using one_mem_spherePolys (d := d) 0
  | succ k ih =>
    rw [pow_succ, add_one_mul]
    exact mul_mem_spherePolys ih hP

/-- The elements of `spherePolys d 0` are the constants. -/
theorem exists_eq_const_of_mem_spherePolys_zero {Q : C(Sph d, ℂ)} (hQ : Q ∈ spherePolys d 0) :
    ∃ c : ℂ, ∀ u, Q u = c := by
  obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
  have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq)
  refine ⟨q.coeff 0, fun u ↦ ?_⟩
  rw [restrictSphere_apply]
  conv_lhs => rw [h]
  rw [MvPolynomial.eval_C]

/-- A polynomial in `⟨u, z⟩` is an element of `spherePolys d L`. -/
theorem exists_zonal_mem_spherePolys (z : Sph d) {L : ℕ} {g : ℝ[X]} (hg : g.natDegree ≤ L) :
    ∃ Q ∈ spherePolys d L, ∀ u : Sph d,
      Q u = ((g.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) : ℝ) : ℂ) := by
  set l : MvPolynomial (Fin (d + 1)) ℂ :=
    ∑ i, MvPolynomial.C (((z : 𝔼 d) i : ℝ) : ℂ) * MvPolynomial.X i with hl
  have hldeg : l.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨restrictSphere d (Polynomial.aeval l (g.map Complex.ofRealHom)),
    mem_spherePolys.2 ⟨_, ?_, rfl⟩, fun u ↦ ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [Finset.mem_range, Polynomial.natDegree_map] at hk
    exact (Nat.mul_le_mul_left k hldeg).trans (by omega)
  · have hlu : MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) l =
        ((inner ℝ (u : 𝔼 d) (z : 𝔼 d) : ℝ) : ℂ) := by
      simp [hl, PiLp.inner_apply]
    rw [restrictSphere_apply, ← MvPolynomial.coe_aeval_eq_eval]
    -- evaluation as an algebra map, so that it commutes with `Polynomial.aeval`
    change (MvPolynomial.aeval fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ))
      (Polynomial.aeval l (g.map Complex.ofRealHom)) = _
    rw [← Polynomial.aeval_algHom_apply]
    -- the `aeval` of `l` at the coordinates is its evaluation, computed in `hlu`
    change Polynomial.aeval (MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) l)
      (g.map Complex.ofRealHom) = _
    rw [hlu, Polynomial.coe_aeval_eq_eval]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) _

/-- The sup norm is attained. -/
theorem exists_norm_apply_eq_norm (Q : C(Sph d, ℂ)) : ∃ u, ‖Q u‖ = ‖Q‖ := by
  have : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (map_continuous Q).norm.continuousOn
  exact ⟨u, le_antisymm (Q.norm_coe_le_norm u)
    ((Q.norm_le (norm_nonneg _)).2 fun v ↦ hu (mem_univ v))⟩

/-- `spherePolys d L` is invariant under isometries: if `Q ∈ spherePolys d L` then so is `Q ∘ T`. -/
theorem exists_mem_spherePolys_smul
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {L : ℕ}
    {Q : C(Sph d, ℂ)} (hQ : Q ∈ spherePolys d L) :
    ∃ R ∈ spherePolys d L, ∀ u : Sph d, R u = Q (T • u) := by
  obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
  set f : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℂ := fun i ↦
    ∑ j, MvPolynomial.C ((T (EuclideanSpace.single j 1) i : ℝ) : ℂ) * MvPolynomial.X j with hf
  have hdeg : ∀ i, (f i).totalDegree ≤ 1 := fun i ↦ by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨restrictSphere d (MvPolynomial.aeval f q), mem_spherePolys.2 ⟨_, ?_, rfl⟩, fun u ↦ ?_⟩
  · exact (MvPolynomial.totalDegree_aeval_le q fun i _ ↦ hdeg i).trans (by simpa using hq)
  set x : Fin (d + 1) → ℂ := fun i ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ) with hx
  have hT : ∀ i, MvPolynomial.aeval x (f i) =
      (((T (u : EuclideanSpace ℝ (Fin (d + 1)))) i : ℝ) : ℂ) := fun i ↦ by
    have hu : (u : EuclideanSpace ℝ (Fin (d + 1))) =
        ∑ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j • EuclideanSpace.single j (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr
        (u : EuclideanSpace ℝ (Fin (d + 1)))
      simpa using this.symm
    have h : T u = ∑ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j •
        T (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul]
    rw [h]
    simp [hf, hx, mul_comm]
  rw [restrictSphere_apply, restrictSphere_apply, ← MvPolynomial.coe_aeval_eq_eval]
  -- both evaluations written with `aeval`, the form that `comp_aeval` rewrites
  change MvPolynomial.aeval x (MvPolynomial.aeval f q) = MvPolynomial.aeval _ q
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [hT, LinearIsometryEquiv.coe_smul_unitSphere]

end AnalysisToolkit
