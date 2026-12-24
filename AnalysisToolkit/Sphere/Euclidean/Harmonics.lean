/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Derivatives
public import TauCeti.MeasureTheory.Integral.ContinuousMap
public import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Spherical harmonics

`spherePolys d L` is the sum of the spaces `sphericalHarmonics d l`, `l ≤ L`
(`spherePolys_eq_iSup`), and these spaces are orthogonal for the bilinear form `∫ p q dσ`
(`integral_restrictSphere_mul_eq_zero`). The orthogonality comes from the angular derivatives, which
are skew-adjoint, and `∑_{i,j} (X_i ∂_j - X_j ∂_i)²` is `-2 l (l + d - 1)` on the harmonic
homogeneous polynomials of degree `l`.

Tau Ceti's harmonic polynomials are `MvPolynomial.harmonicSubmodule`
(`sphericalHarmonics_eq_map`), and `sphericalHarmonics d l` is the range of
`MvPolynomial.harmonicSphereRestriction` (`sphericalHarmonics_eq_range`), for which Tau Ceti has
dimension formulas, injectivity and invariance. It also proves that the spherical harmonics are
dense in `C(𝕊^d)` and in `L²`
(`MvPolynomial.topologicalClosure_iSup_range_harmonicSphereRestriction`).

**Provenance.** `HarmonicEnsemble/Sphere/Harmonics.lean` of MR3550366 (same author, Apache-2.0).
`integral_mul_eq_zero` of the source is `integral_restrictSphere_mul_eq_zero`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {d : ℕ}

/-- `sphericalHarmonics` in terms of the harmonic polynomials of Tau Ceti. -/
theorem sphericalHarmonics_eq_map (d l : ℕ) : sphericalHarmonics d l =
    (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l).map (restrictSphere d).toLinearMap := by
  unfold sphericalHarmonics
  congr 1
  ext p
  simp [MvPolynomial.mem_harmonicSubmodule_iff, MvPolynomial.laplacian_apply]

/-- `sphericalHarmonics d l` is the range of Tau Ceti's restriction of harmonic polynomials to
the sphere. -/
theorem sphericalHarmonics_eq_range (d l : ℕ) : sphericalHarmonics d l =
    LinearMap.range (MvPolynomial.harmonicSphereRestriction (R := ℂ) (Fin (d + 1)) l) := by
  rw [sphericalHarmonics_eq_map, restrictSphere_eq_sphereEval]
  ext f
  simp [MvPolynomial.harmonicSphereRestriction_coe]

/-- `spherePolys d L` is the span of the spherical harmonics of degree at most `L`. -/
theorem spherePolys_eq_iSup (d L : ℕ) : spherePolys d L = ⨆ l ≤ L, sphericalHarmonics d l := by
  refine le_antisymm (fun Q hQ ↦ ?_) (iSup₂_le fun l hl Q hQ ↦ ?_)
  · obtain ⟨q, hq, rfl⟩ := mem_spherePolys.1 hQ
    rw [← MvPolynomial.sum_homogeneousComponent q, map_sum]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have heL : e ≤ L := by
      rw [Finset.mem_range] at he
      omega
    obtain ⟨h, hh, -⟩ := MvPolynomial.existsUnique_sum_normSq_pow_mul_eq
      (MvPolynomial.homogeneousComponent_isHomogeneous e q)
    rw [← hh, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_mul, map_pow, restrictSphere_eq_sphereEval, MvPolynomial.sphereEval_normSq, one_pow,
      one_mul, ← restrictSphere_eq_sphereEval]
    refine Submodule.mem_iSup_of_mem (e - 2 * (k : ℕ)) (Submodule.mem_iSup_of_mem (by omega) ?_)
    rw [sphericalHarmonics_eq_map]
    exact Submodule.mem_map_of_mem (h k).property
  · rw [sphericalHarmonics_eq_map] at hQ
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hQ
    exact mem_spherePolys.2 ⟨q, (MvPolynomial.mem_harmonicSubmodule_iff.1 hq).1.totalDegree_le.trans
      hl, rfl⟩

/-- The square of an angular derivative, expanded. -/
private theorem angDeriv_angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    angDeriv i j (angDeriv i j q) =
      .X i ^ 2 * MvPolynomial.pderiv j (MvPolynomial.pderiv j q) +
        .X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) -
        2 * (.X i * (.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j q))) -
        .X i * MvPolynomial.pderiv i q - .X j * MvPolynomial.pderiv j q +
        (if i = j then .X i * MvPolynomial.pderiv j q + .X j * MvPolynomial.pderiv i q
          else 0) := by
  split_ifs with h
  · subst h
    simp only [angDeriv, sub_self, mul_zero, map_zero]
    ring
  · simp only [angDeriv, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
    rw [MvPolynomial.pderiv_comm j i q]
    ring

/-- The angular Laplacian on harmonic homogeneous polynomials. -/
private theorem sum_angDeriv_angDeriv {l : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) :
    ∑ i, ∑ j, angDeriv i j (angDeriv i j q) =
      MvPolynomial.C (-(2 * l * (l + d - 1)) : ℂ) * q := by
  obtain ⟨hom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 hq
  rw [MvPolynomial.laplacian_apply] at hlap
  have heuler : ∑ i, .X i * MvPolynomial.pderiv i q = (l : MvPolynomial (Fin (d + 1)) ℂ) * q := by
    rw [hom.sum_X_mul_pderiv, nsmul_eq_mul]
  have h1 : ∑ i : Fin (d + 1), ∑ j, .X i ^ 2 * MvPolynomial.pderiv j (MvPolynomial.pderiv j q)
      = 0 := by
    simp only [← Finset.mul_sum, hlap, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      .X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) = 0 := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : ∀ i, ∑ j, .X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j q) =
      (l : MvPolynomial (Fin (d + 1)) ℂ) * MvPolynomial.pderiv i q -
        MvPolynomial.pderiv i q := by
    intro i
    have h := congr(MvPolynomial.pderiv i $heuler)
    simp only [map_sum, MvPolynomial.pderiv_mul, Finset.sum_add_distrib, MvPolynomial.pderiv_X,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Derivation.map_natCast, zero_add] at h
    exact eq_sub_of_add_eq' h
  have h4 : ∑ i, ∑ j, .X i * (.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j q)) =
      (l : MvPolynomial (Fin (d + 1)) ℂ) * (l * q) - l * q := by
    simp only [← Finset.mul_sum, h3, mul_sub, Finset.sum_sub_distrib, mul_left_comm _
      (l : MvPolynomial (Fin (d + 1)) ℂ), heuler]
  simp only [angDeriv_angDeriv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum
    Finset.univ _ (2 : MvPolynomial (Fin (d + 1)) ℂ), h1, h2, h4, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    heuler]
  simp only [map_neg, map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one]
  push_cast
  ring

/-- The restriction of a polynomial to the sphere is integrable. -/
private theorem integrable_restrictSphere (p : MvPolynomial (Fin (d + 1)) ℂ) :
    Integrable (restrictSphere d p) (sphereMeasure d) :=
  (map_continuous (restrictSphere d p)).integrable_of_compactSpace

/-- The integral of an angular derivative is zero. -/
private theorem integral_restrictSphere_angDeriv (i j : Fin (d + 1)) (q :
    MvPolynomial (Fin (d + 1)) ℂ) :
    ∫ u, restrictSphere d (angDeriv i j q) u ∂(sphereMeasure d) = 0 := by
  by_cases hij : i = j
  · subst hij
    simp [angDeriv]
  have h := orthonormal_single_pair hij
  have hmeas : ∀ (t : ℝ) (p : MvPolynomial (Fin (d + 1)) ℂ),
      AEStronglyMeasurable (fun u ↦ restrictSphere d p (planeRotation h t • u)) (sphereMeasure d)
        := fun t p ↦
    ((map_continuous (restrictSphere d p)).measurable.comp
      (measurePreserving_sphereMeasure_smul (planeRotation h t)).measurable).aestronglyMeasurable
  have hconst : ∀ t : ℝ, ∫ u, restrictSphere d q (planeRotation h t • u) ∂(sphereMeasure d) =
      ∫ u, restrictSphere d q u ∂(sphereMeasure d) := by
    intro t
    conv_rhs => rw [← (measurePreserving_sphereMeasure_smul (planeRotation h t)).map_eq]
    rw [integral_map (measurePreserving_sphereMeasure_smul (planeRotation h
      t)).measurable.aemeasurable
      (map_continuous (restrictSphere d q)).aestronglyMeasurable]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereMeasure d) (x₀ := (0 : ℝ)) (s := univ)
    (F := fun t u ↦ restrictSphere d q (planeRotation h t • u))
    (F' := fun t u ↦ restrictSphere d (angDeriv i j q) (planeRotation h t • u))
    (bound := fun _ ↦ ‖restrictSphere d (angDeriv i j q)‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ hmeas t q)
    (by simpa only [planeRotation_zero_smul] using integrable_restrictSphere q)
    (hmeas 0 _)
    (Filter.Eventually.of_forall fun u t _ ↦ (restrictSphere d _).norm_coe_le_norm _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun u t _ ↦ by
      rw [← rotDeriv_single]
      exact hasDerivAt_restrictSphere_planeRotation h q u t)).2
  simp only [hconst, planeRotation_zero_smul] at hderiv
  exact hderiv.unique (hasDerivAt_const _ _)

/-- Complex conjugation of the coefficients is complex conjugation on the sphere. -/
theorem restrictSphere_map_conj (q : MvPolynomial (Fin (d + 1)) ℂ) :
    restrictSphere d (MvPolynomial.map (starRingEnd ℂ) q) = star (restrictSphere d q) := by
  ext u
  rw [ContinuousMap.star_apply, restrictSphere_apply, restrictSphere_apply, MvPolynomial.eval_map,
    ← starRingEnd_apply, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  simp

/-- The angular derivatives are skew-adjoint for the bilinear form `∫ p q dσ`. -/
private theorem integral_angDeriv_mul (i j : Fin (d + 1)) (p q : MvPolynomial (Fin (d + 1)) ℂ) :
    ∫ u, restrictSphere d (angDeriv i j p * q) u ∂(sphereMeasure d) =
      -∫ u, restrictSphere d (p * angDeriv i j q) u ∂(sphereMeasure d) := by
  have hleib : angDeriv i j (p * q) = angDeriv i j p * q + p * angDeriv i j q := by
    simp only [angDeriv, MvPolynomial.pderiv_mul]
    ring
  have h := integral_restrictSphere_angDeriv i j (p * q)
  rw [hleib, map_add] at h
  simp only [add_apply] at h
  rw [integral_add (integrable_restrictSphere _) (integrable_restrictSphere _)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Harmonic homogeneous polynomials of different degrees are orthogonal for `∫ p q dσ`. -/
theorem integral_restrictSphere_mul_eq_zero (hd : 1 ≤ d) {l m : ℕ} (hlm : l ≠ m)
    {p q : MvPolynomial (Fin (d + 1)) ℂ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l)
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ m) :
    ∫ u, restrictSphere d (p * q) u ∂(sphereMeasure d) = 0 := by
  have hsum : ∑ i, ∑ j, ∫ u, restrictSphere d (angDeriv i j (angDeriv i j p) * q) u ∂(sphereMeasure
    d) =
      ∑ i, ∑ j, ∫ u, restrictSphere d (p * angDeriv i j (angDeriv i j q)) u ∂(sphereMeasure d) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_angDeriv_mul, integral_angDeriv_mul i j p, neg_neg]
  have hpull : ∀ F : Fin (d + 1) → Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℂ,
      ∑ i, ∑ j, ∫ u, restrictSphere d (F i j) u ∂(sphereMeasure d) =
        ∫ u, restrictSphere d (∑ i, ∑ j, F i j) u ∂(sphereMeasure d) := by
    intro F
    simp only [map_sum, sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_restrictSphere _]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ integrable_restrictSphere _).symm
  have hC : ∀ (c : ℂ) (r : MvPolynomial (Fin (d + 1)) ℂ),
      ∫ u, restrictSphere d (.C c * r) u ∂(sphereMeasure d) = c * ∫ u,
        restrictSphere d r u ∂(sphereMeasure d) := by
    intro c r
    rw [← integral_const_mul]
    congr 1
    funext u
    rw [map_mul, mul_apply, restrictSphere_apply, MvPolynomial.eval_C]
  rw [hpull, hpull] at hsum
  simp only [← Finset.sum_mul, ← Finset.mul_sum] at hsum
  rw [sum_angDeriv_angDeriv hp, sum_angDeriv_angDeriv hq, mul_assoc, mul_left_comm p, hC, hC]
    at hsum
  have hne : (-(2 * l * (l + d - 1)) : ℂ) ≠ -(2 * m * (m + d - 1)) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    intro h
    push_cast at h
    have h' : ((l * (l + e) : ℕ) : ℂ) = (m * (m + e) : ℕ) := by
      push_cast
      linear_combination (-1 / 2 : ℂ) * h
    have h'' : l * (l + e) = m * (m + e) := by exact_mod_cast h'
    rcases lt_or_gt_of_ne hlm with h0 | h0
    · exact (Nat.mul_lt_mul_of_lt_of_le h0 (by omega) (by omega)).ne h''
    · exact (Nat.mul_lt_mul_of_lt_of_le h0 (by omega) (by omega)).ne' h''
  by_contra h0
  exact hne (mul_right_cancel₀ h0 hsum)

end AnalysisToolkit
