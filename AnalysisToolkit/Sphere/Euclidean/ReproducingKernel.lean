/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Kernels.FiniteDimensional
public import AnalysisToolkit.Kernels.Projection
public import AnalysisToolkit.Sphere.Euclidean.Defs
public import AnalysisToolkit.Sphere.Euclidean.Geodesic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import AnalysisToolkit.Sphere.Euclidean.Caps
import AnalysisToolkit.Sphere.Euclidean.Dimension
import AnalysisToolkit.Sphere.Euclidean.Harmonics
import AnalysisToolkit.Sphere.Euclidean.Polynomials
import AnalysisToolkit.Sphere.Euclidean.Surface
import AnalysisToolkit.Sphere.Euclidean.Zonal
import AnalysisToolkit.Sphere.Euclidean.ZonalPolynomials
import AnalysisToolkit.Sphere.Jacobi.Gegenbauer
import AnalysisToolkit.Sphere.Jacobi.Maximum
import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure

/-!
# The reproducing kernels of polynomials and of spherical harmonics on `𝕊^d`

The spaces `spherePolys d L` and `sphericalHarmonics d l`, as spaces of functions in
`L²(normSphereMeasure d)`, have zonal reproducing kernels in the sense of
`AnalysisToolkit.IsReproducingKernel`.

## Main results

* `isReproducingKernel_spherePolys` (`d ≥ 1`): the kernel of the polynomials of degree at most `L`
  is `(dim / P_L(1)) P_L(⟨x, y⟩)`, with `P_L = P_L^{(d/2, d/2-1)}`.
* `isReproducingKernel_sphericalHarmonics` (`d ≥ 1`): the kernel of the harmonics of degree `l` is
  `(dim / P_l(1)) P_l(⟨x, y⟩)`, with `P_l = P_l^{(d/2-1, d/2-1)}`; in Gegenbauer form
  `(2l+d-1)/(d-1) C_l^{(d-1)/2}(⟨x, y⟩)` for `d ≥ 2`, and `2 cos (l θ)` on the circle.
* `sum_eval_gegenbauer_eq_eval_jacobi`: the first is the sum of the second.
* `isProjectionKernel_spherePolys`, `isProjectionKernel_sphericalHarmonics`.

For `Q ∈ spherePolys d L` use
`(isReproducingKernel_spherePolys hd L).integral_eq Q (Submodule.mem_map_of_mem hQ) x`.
The kernel is unique (`AnalysisToolkit.IsReproducingKernel.unique`, with
`AnalysisToolkit.isL2Subspace_map_coeFn`).

The kernel of an invariant space is invariant under isometries, so `K(·, e)` is a polynomial in
`⟨·, e⟩`; testing shows that it is orthogonal to the lower degrees for the weight of `P_L`.

**Provenance.** `HarmonicEnsemble/Kernel/{Reproducing, Gegenbauer}.lean` of MR3550366 (same
author, Apache-2.0); its predicate of reproducing kernel is `AnalysisToolkit.IsReproducingKernel`.
-/

public section

open MeasureTheory Set Module Polynomial
open scoped ComplexConjugate

namespace AnalysisToolkit

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The space of functions of a space of continuous functions. -/
local notation "𝔉" V => Submodule.map (FunLike.coeLinearMap ℂ C(Sph _, ℂ)) V

/-- `P_n^{(d/2, d/2-1)}`. -/
local notation "𝔓[" d ", " n "]" =>
  Polynomial.jacobi (((d : ℕ) : ℝ) / 2) (((d : ℕ) : ℝ) / 2 - 1) n

/-- `C_l^{(d-1)/2}`. -/
local notation "ℭ[" d ", " l "]" => Polynomial.gegenbauer ((((d : ℕ) : ℝ) - 1) / 2) l

/-- The dimension of the space of functions is that of the space of continuous functions. -/
private lemma finrank_map_coeFn (V : Submodule ℂ C(Sph d, ℂ)) : finrank ℂ (𝔉 V) = finrank ℂ V :=
  (Submodule.equivMapOfInjective _ (fun _ _ h ↦ DFunLike.coe_injective h) V).finrank_eq.symm

/-- Membership in the space of functions. -/
private lemma mem_map_coeFn {V : Submodule ℂ C(Sph d, ℂ)} {f : Sph d → ℂ} :
    f ∈ (𝔉 V) ↔ ∃ Q ∈ V, ∀ x, Q x = f x := by
  rw [Submodule.mem_map]
  exact exists_congr fun Q ↦ and_congr_right' funext_iff

/-- Two points of the sphere can be exchanged by an isometry that fixes the points that have the
same scalar product with both. -/
private lemma exists_isometry_swap (x y : Sph d) : ∃ T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d),
    T • x = y ∧ T • y = x ∧ ∀ e : Sph d,
      inner ℝ (x : 𝔼 d) (e : 𝔼 d) = inner ℝ (y : 𝔼 d) (e : 𝔼 d) → T • e = e := by
  set T := (ℝ ∙ ((x : 𝔼 d) - y))ᗮ.reflection with hT
  have h1 : T x = (y : 𝔼 d) := Submodule.reflection_sub (by simp)
  refine ⟨T, Subtype.ext ?_, Subtype.ext ?_, fun e he ↦ Subtype.ext ?_⟩
  · rw [LinearIsometryEquiv.coe_smul_unitSphere]
    exact h1
  · rw [LinearIsometryEquiv.coe_smul_unitSphere, ← h1, hT, Submodule.reflection_reflection]
  · rw [LinearIsometryEquiv.coe_smul_unitSphere]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero]
    exact he

/-- The reproducing kernel of an invariant space is invariant under the isometries. -/
private lemma apply_smul_eq {V : Submodule ℂ C(Sph d, ℂ)} [FiniteDimensional ℂ V]
    {k : Sph d → Sph d → ℂ} (hk : IsReproducingKernel (𝔉 V) (normSphereMeasure d) k)
    (hV : ∀ T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d), ∀ Q ∈ V, ∃ R ∈ V, ∀ u : Sph d, R u = Q (T • u))
    (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (x y : Sph d) : k (T • x) (T • y) = k x y := by
  have h : IsReproducingKernel (𝔉 V) (normSphereMeasure d) fun x y ↦ k (T • x) (T • y) := by
    refine ⟨fun x ↦ ?_, fun f hf x ↦ ?_⟩
    · obtain ⟨Q, hQ, hQk⟩ := mem_map_coeFn.1 (hk.mem_conj (T • x))
      obtain ⟨R, hR, hRQ⟩ := hV T Q hQ
      exact mem_map_coeFn.2 ⟨R, hR, fun u ↦ (hRQ u).trans (hQk _)⟩
    · obtain ⟨R, hR, hRf⟩ := mem_map_coeFn.1 hf
      obtain ⟨P, hP, hPR⟩ := hV T⁻¹ R hR
      have hmp := measurePreserving_normSphereMeasure_smul (d := d) T
      have hPT : ∀ u : Sph d, P (T • u) = R u := fun u ↦ by rw [hPR, inv_smul_smul]
      have hcont : Continuous fun y ↦ k (T • x) y := by
        obtain ⟨Q, -, hQk⟩ := mem_map_coeFn.1 (hk.mem_conj (T • x))
        have : (fun y ↦ k (T • x) y) = fun y ↦ conj (Q y) :=
          funext fun y ↦ by rw [hQk, Complex.conj_conj]
        rw [this]
        exact Complex.continuous_conj.comp (map_continuous Q)
      simp only [← hRf, ← hPT]
      rw [← hk.integral_eq P (mem_map_coeFn.2 ⟨P, hP, fun _ ↦ rfl⟩) (T • x)]
      conv_rhs => rw [← hmp.map_eq]
      have hm : AEStronglyMeasurable (fun y ↦ k (T • x) y * P y)
          (Measure.map (fun u : Sph d ↦ T • u) (normSphereMeasure d)) :=
        (hcont.mul (map_continuous P)).aestronglyMeasurable
      rw [integral_map hmp.measurable.aemeasurable hm]
  exact congrFun (congrFun (h.unique (isL2Subspace_map_coeFn _ V) hk) x) y

/-! ### The kernel of the polynomials -/

/-- The integral of a polynomial in `⟨u, e⟩`. -/
private lemma integral_eval_inner (hd : 1 ≤ d) (e : Sph d) (p : ℝ[X]) :
    ∫ u : Sph d, p.eval (inner ℝ (u : 𝔼 d) (e : 𝔼 d)) ∂normSphereMeasure d =
      sphereArea (d - 1) / sphereArea d *
        ∫ t, p.eval t ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) := by
  have hm : Measurable fun u : Sph d ↦ inner ℝ (u : 𝔼 d) (e : 𝔼 d) := by fun_prop
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [← integral_map hm.aemeasurable p.continuous.aestronglyMeasurable,
    map_inner_normSphereMeasure hd e, integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul]

/-- The polynomial of the kernel of `spherePolys d L`. -/
private noncomputable def kernelPoly (d L : ℕ) : ℝ[X] :=
  Polynomial.C (spherePolysDim d L / (𝔓[d, L]).eval 1) * 𝔓[d, L]

private lemma natDegree_kernelPoly_le (d L : ℕ) : (kernelPoly d L).natDegree ≤ L :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_jacobi_le _ _ _)

private lemma eval_one_kernelPoly (d L : ℕ) : (kernelPoly d L).eval 1 = spherePolysDim d L := by
  rw [kernelPoly, Polynomial.eval_C_mul, div_mul_cancel₀ _ (eval_one_jacobi_half_pos d L).ne']

/-- A zonal polynomial whose values at `⟨·, e⟩` reproduce the value at `e` is orthogonal to the
lower degrees for the weight of `P^{(d/2, d/2-1)}`. -/
private lemma integral_mul_eq_zero_of_reproducing (hd : 1 ≤ d) {L : ℕ} (e : Sph d) (g : ℝ[X])
    (h : ∀ R ∈ spherePolys d L, ∫ y : Sph d,
      ((g.eval (inner ℝ (y : 𝔼 d) (e : 𝔼 d)) : ℝ) : ℂ) * R y ∂normSphereMeasure d = R e)
    (r : ℝ[X]) (hr : r.degree < L) :
    ∫ t, g.eval t * r.eval t ∂Polynomial.jacobiMeasure ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hrL : r.natDegree < L := (Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr
  set q := (1 - Polynomial.X) * r with hq
  have hqL : q.natDegree ≤ L := by
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have := Polynomial.natDegree_mul_le_of_le h1 (le_refl r.natDegree)
    rw [← hq] at this
    omega
  obtain ⟨R, hR, hRq⟩ := exists_zonal_mem_spherePolys e hqL
  have h' := h R hR
  have h0 : R e = 0 := by
    rw [hRq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    simp [hq]
  have h1 : ∀ y : Sph d, ((g.eval (inner ℝ (y : 𝔼 d) (e : 𝔼 d)) : ℝ) : ℂ) * R y =
      (((g * q).eval (inner ℝ (y : 𝔼 d) (e : 𝔼 d)) : ℝ) : ℂ) := fun y ↦ by
    rw [hRq, ← Complex.ofReal_mul, ← Polynomial.eval_mul]
  simp only [h0, h1, integral_complex_ofReal] at h'
  have h2 := integral_eval_inner hd e (g * q)
  rw [show ∫ u : Sph d, (g * q).eval (inner ℝ (u : 𝔼 d) (e : 𝔼 d)) ∂normSphereMeasure d = 0 by
    exact_mod_cast h'] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_left
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
  rw [Polynomial.integral_jacobiMeasure] at h3 ⊢
  rw [← h3]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hpow : (1 - t) ^ ((d : ℝ) / 2) = (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) := by
    nth_rewrite 3 [← Real.rpow_one (1 - t)]
    rw [← Real.rpow_add h1t, sub_add_cancel]
  simp only [hq, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, hpow]
  ring

/-- The kernel of `spherePolys d L` on the diagonal is the dimension. -/
private lemma apply_self_eq {L : ℕ} {k : Sph d → Sph d → ℂ}
    (hk : IsReproducingKernel (𝔉(spherePolys d L)) (normSphereMeasure d) k) (e : Sph d) :
    k e e = spherePolysDim d L := by
  have hinv := apply_smul_eq hk fun T Q hQ ↦ exists_mem_spherePolys_smul T hQ
  have h : ∀ x, k x x = k e e := fun x ↦ by
    obtain ⟨T, hT⟩ := exists_smul_sphere_eq x e
    rw [← hinv T, hT]
  have htr := hk.integral_re_diag (isL2Subspace_map_coeFn _ _)
  simp only [h, integral_const, probReal_univ, one_smul, finrank_map_coeFn] at htr
  rw [← hk.ofReal_re_diag, htr]
  rfl

private theorem isReproducingKernel_kernelPoly (hd : 1 ≤ d) (L : ℕ) :
    IsReproducingKernel (𝔉(spherePolys d L)) (normSphereMeasure d) fun x y : Sph d ↦
      (((kernelPoly d L).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ) : ℂ) := by
  have hV := isL2Subspace_map_coeFn (normSphereMeasure d) (spherePolys d L)
  obtain ⟨k, hk⟩ := hV.exists_isReproducingKernel
  suffices k = fun x y : Sph d ↦
      (((kernelPoly d L).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ) : ℂ) from this ▸ hk
  have hinv := apply_smul_eq hk fun T Q hQ ↦ exists_mem_spherePolys_smul T hQ
  have hsymm : ∀ x y, k x y = k y x := fun x y ↦ by
    obtain ⟨T, h1, h2, -⟩ := exists_isometry_swap x y
    rw [← hinv T, h1, h2]
  have hreal : ∀ x y, conj (k x y) = k x y := fun x y ↦ by
    rw [hk.conj_symm hV, hsymm]
  funext x e
  obtain ⟨Q, hQ, hQk⟩ := mem_map_coeFn.1 (hk.mem_left hV e)
  obtain ⟨g, hg, hQg⟩ := exists_eq_eval_inner_of_mem_spherePolys_of_real e hQ
    (fun x x' h ↦ by
      obtain ⟨T, h1, -, h3⟩ := exists_isometry_swap x x'
      rw [hQk, hQk, ← hinv T x e, h1, h3 e h])
    fun x ↦ by rw [hQk, hreal]
  have hkg : ∀ y : Sph d, k y e = ((g.eval (inner ℝ (y : 𝔼 d) (e : 𝔼 d)) : ℝ) : ℂ) :=
    fun y ↦ by rw [← hQk, hQg]
  have hg1 : g.eval 1 = spherePolysDim d L := by
    have h := hkg e
    rw [apply_self_eq hk, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at h
    exact_mod_cast h.symm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  have horth := integral_mul_eq_zero_of_reproducing hd (L := L) e g fun R hR ↦ by
    have h := hk.integral_eq R (mem_map_coeFn.2 ⟨R, hR, fun _ ↦ rfl⟩) e
    simpa only [hsymm e, hkg] using h
  obtain ⟨c, hc⟩ := exists_eq_C_mul_jacobi_of_orthogonal ha hb hg horth
  have hP : (𝔓[d, L]).eval 1 ≠ 0 := (eval_one_jacobi_half_pos d L).ne'
  have hcv : c = spherePolysDim d L / (𝔓[d, L]).eval 1 := by
    rw [eq_div_iff hP, ← hg1, hc, Polynomial.eval_C_mul]
  rw [hkg, kernelPoly, ← hcv, hc]

/-- **The reproducing kernel of the polynomials** of degree at most `L` on `𝕊^d`, `d ≥ 1`:
`K(x, y) = (dim / P_L(1)) P_L(⟨x, y⟩)` with `P_L = P_L^{(d/2, d/2-1)}`. -/
theorem isReproducingKernel_spherePolys (hd : 1 ≤ d) (L : ℕ) :
    IsReproducingKernel (𝔉(spherePolys d L)) (normSphereMeasure d) fun x y : Sph d ↦
      (((spherePolysDim d L / (𝔓[d, L]).eval 1 *
        (𝔓[d, L]).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ)) : ℂ) := by
  simpa only [kernelPoly, Polynomial.eval_C_mul] using isReproducingKernel_kernelPoly hd L

/-- The harmonics of degree `l` are orthogonal to the polynomials of degree `m < l`. -/
private lemma integral_mul_eq_zero_of_lt (hd : 1 ≤ d) {l m : ℕ} (hml : m < l)
    {Q R : C(Sph d, ℂ)} (hQ : Q ∈ sphericalHarmonics d l) (hR : R ∈ spherePolys d m) :
    ∫ u, Q u * R u ∂normSphereMeasure d = 0 := by
  have hint : ∀ g : C(Sph d, ℂ), Integrable g (sphereMeasure d) := fun g ↦
    (map_continuous g).integrable_of_compactSpace (μ := sphereMeasure d)
  let φ : C(Sph d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ ∫ u, (Q * P) u ∂(sphereMeasure d)
      map_add' := fun P P' ↦ by
        rw [mul_add]
        exact integral_add (hint _) (hint _)
      map_smul' := fun c P ↦ by
        rw [mul_smul_comm]
        exact integral_smul c _ }
  have hle : spherePolys d m ≤ LinearMap.ker φ := by
    rw [spherePolys_eq_iSup]
    refine iSup₂_le fun j hj P hP ↦ ?_
    have h := integral_mul_star_eq_zero_of_mem_sphericalHarmonics hd (show l ≠ j by omega) hQ
      (star_mem_sphericalHarmonics hP)
    rw [LinearMap.mem_ker]
    change ∫ u, (Q * P) u ∂(sphereMeasure d) = 0 -- unfold `φ`, the integral of `Q * ·`
    simpa only [ContinuousMap.star_apply, star_star, mul_apply] using h
  have h0 : ∫ u, (Q * R) u ∂(sphereMeasure d) = 0 := hle hR
  rw [normSphereMeasure, integral_smul_measure]
  simp only [mul_apply] at h0
  rw [h0, smul_zero]

/-- The polynomials of degree at most `m + 1` are those of degree at most `m` plus the harmonics of
degree `m + 1`. -/
private lemma spherePolys_succ (d m : ℕ) :
    spherePolys d (m + 1) = spherePolys d m ⊔ sphericalHarmonics d (m + 1) := by
  rw [spherePolys_eq_iSup, spherePolys_eq_iSup, Nat.iSup_le_succ]

/-- The reproducing kernels of the harmonics of degree `m + 1` and of the polynomials of degree at
most `m` add up to the one of the polynomials of degree at most `m + 1`: the spaces are
orthogonal. -/
private lemma isReproducingKernel_add_succ (hd : 1 ≤ d) (m : ℕ) {k Km : Sph d → Sph d → ℂ}
    (hk : IsReproducingKernel (𝔉(sphericalHarmonics d (m + 1))) (normSphereMeasure d) k)
    (hKm : IsReproducingKernel (𝔉(spherePolys d m)) (normSphereMeasure d) Km) :
    IsReproducingKernel (𝔉(spherePolys d (m + 1))) (normSphereMeasure d)
      fun x y ↦ k x y + Km x y := by
  refine ⟨fun x ↦ ?_, fun f hf x ↦ ?_⟩
  · obtain ⟨Q, hQ, hQk⟩ := mem_map_coeFn.1 (hk.mem_conj x)
    obtain ⟨R, hR, hRk⟩ := mem_map_coeFn.1 (hKm.mem_conj x)
    refine mem_map_coeFn.2 ⟨R + Q, ?_, fun y ↦ by simp [hQk, hRk, add_comm]⟩
    rw [spherePolys_succ]
    exact Submodule.add_mem_sup hR hQ
  · obtain ⟨P, hP, hPf⟩ := mem_map_coeFn.1 hf
    rw [spherePolys_succ] at hP
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := Submodule.mem_sup.1 hP
    obtain ⟨Q, hQ, hQk⟩ := mem_map_coeFn.1 (hk.mem_conj x)
    obtain ⟨R, hR, hRk⟩ := mem_map_coeFn.1 (hKm.mem_conj x)
    have hkx : ∀ y, k x y = (star Q) y := fun y ↦ by
      rw [ContinuousMap.star_apply, hQk, ← starRingEnd_apply, Complex.conj_conj]
    have hKx : ∀ y, Km x y = (star R) y := fun y ↦ by
      rw [ContinuousMap.star_apply, hRk, ← starRingEnd_apply, Complex.conj_conj]
    have hi : ∀ A B : C(Sph d, ℂ), Integrable (fun y ↦ A y * B y) (normSphereMeasure d) :=
      fun A B ↦ (map_continuous (A * B)).integrable_of_compactSpace (μ := normSphereMeasure d)
    have h1 := hk.integral_eq P2 (mem_map_coeFn.2 ⟨P2, hP2, fun _ ↦ rfl⟩) x
    have h2 := hKm.integral_eq P1 (mem_map_coeFn.2 ⟨P1, hP1, fun _ ↦ rfl⟩) x
    simp only [hkx] at h1
    simp only [hKx] at h2
    have h3 : ∫ y, (star Q) y * P1 y ∂normSphereMeasure d = 0 :=
      integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) (star_mem_sphericalHarmonics hQ) hP1
    have h4 : ∫ y, (star R) y * P2 y ∂normSphereMeasure d = 0 := by
      simp only [mul_comm ((star R) _)]
      exact integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) hP2 (star_mem_spherePolys hR)
    have e : ∀ y, (k x y + Km x y) * f y =
        ((star Q) y * P1 y + (star Q) y * P2 y) + ((star R) y * P1 y + (star R) y * P2 y) :=
      fun y ↦ by
      rw [hkx, hKx, ← hPf, add_apply]
      ring
    simp only [e]
    rw [integral_add ((hi _ _).fun_add (hi _ _)) ((hi _ _).fun_add (hi _ _)),
      integral_add (hi _ _) (hi _ _), integral_add (hi _ _) (hi _ _), h3, h4, h1, h2,
      ← hPf, add_apply]
    ring

/-- The difference of the kernels of the polynomials of degrees `m + 1` and `m` is the kernel of the
harmonics of degree `m + 1`. -/
private theorem isReproducingKernel_sub (hd : 1 ≤ d) (m : ℕ) :
    IsReproducingKernel (𝔉(sphericalHarmonics d (m + 1))) (normSphereMeasure d) fun x y : Sph d ↦
      (((kernelPoly d (m + 1) - kernelPoly d m).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ) : ℂ) := by
  have hH := isL2Subspace_map_coeFn (normSphereMeasure d) (sphericalHarmonics d (m + 1))
  obtain ⟨k, hk⟩ := hH.exists_isReproducingKernel
  have hsum := isReproducingKernel_add_succ hd m hk (isReproducingKernel_kernelPoly hd m)
  have h := hsum.unique (isL2Subspace_map_coeFn _ _) (isReproducingKernel_kernelPoly hd (m + 1))
  have hk' : k = fun x y : Sph d ↦
      (((kernelPoly d (m + 1) - kernelPoly d m).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ) : ℂ) := by
    funext x y
    rw [Polynomial.eval_sub, Complex.ofReal_sub]
    exact eq_sub_of_add_eq (congrFun (congrFun h x) y)
  exact hk' ▸ hk

/-- `C_k^{(d-1)/2}(1) = binom(d+k-2, k)`. -/
private theorem eval_one_gegenbauerPoly (hd : 2 ≤ d) (k : ℕ) :
    (ℭ[d, k]).eval 1 = ((d + k - 2).choose k : ℝ) := by
  have h2 : 2 * (((d : ℝ) - 1) / 2) = ((d - 2 + 1 : ℕ) : ℝ) := by
    rw [show d - 2 + 1 = d - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, h2,
    ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, show d - 2 + k = d + k - 2 by omega, Rat.smul_def]
  push_cast
  field_simp

/-- The difference of the kernel polynomials of degrees `m + 1` and `m` is a multiple of
`P_{m+1}^{(d/2-1, d/2-1)}`. -/
private lemma kernelPoly_succ_sub (hd : 1 ≤ d) (m : ℕ) :
    ∃ c : ℝ, kernelPoly d (m + 1) - kernelPoly d m =
      Polynomial.C c * Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) (m + 1) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  set g := kernelPoly d (m + 1) - kernelPoly d m
  obtain ⟨e⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hker := isReproducingKernel_sub hd m
  have hdeg : g.natDegree ≤ m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_kernelPoly_le _ _)
      ((natDegree_kernelPoly_le _ _).trans (Nat.le_succ m)))
  have horth : ∀ r : ℝ[X], r.degree < (m + 1 : ℕ) → ∫ t, g.eval t * r.eval t
      ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) = 0 := by
    intro r hr
    have hrm : r.natDegree ≤ m := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      exact Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr)
    obtain ⟨R, hR, hRr⟩ := exists_zonal_mem_spherePolys e hrm
    obtain ⟨Q, hQ, hQk⟩ := mem_map_coeFn.1
      (hker.mem_left (isL2Subspace_map_coeFn _ _) e)
    have h := integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) hQ hR
    have h1 : ∀ y : Sph d, Q y * R y =
        (((g * r).eval (inner ℝ (y : 𝔼 d) (e : 𝔼 d)) : ℝ) : ℂ) := fun y ↦ by
      rw [hQk, hRr, ← Complex.ofReal_mul, Polynomial.eval_mul]
    simp only [h1, integral_complex_ofReal] at h
    have h2 := integral_eval_inner hd e (g * r)
    rw [show ∫ u : Sph d, (g * r).eval (inner ℝ (u : 𝔼 d) (e : 𝔼 d)) ∂normSphereMeasure d = 0 by
      exact_mod_cast h] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left
      (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
    simpa only [Polynomial.eval_mul] using h3
  exact exists_eq_C_mul_jacobi_of_orthogonal hb hb hdeg horth

/-- The value at `1` of the difference of the kernel polynomials is the dimension of the
harmonics. -/
private lemma eval_one_kernelPoly_succ_sub (hd : 1 ≤ d) (m : ℕ) :
    (kernelPoly d (m + 1) - kernelPoly d m).eval 1 =
      finrank ℂ (sphericalHarmonics d (m + 1)) := by
  have h := spherePolysDim_eq_sum hd (m + 1)
  rw [Finset.sum_range_succ, ← spherePolysDim_eq_sum hd m] at h
  rw [Polynomial.eval_sub, eval_one_kernelPoly, eval_one_kernelPoly, h]
  push_cast
  ring

/-- **The reproducing kernel of the spherical harmonics** of degree `l` on `𝕊^d`, `d ≥ 1`:
`K(x, y) = (dim / P_l(1)) P_l(⟨x, y⟩)` with `P_l = P_l^{(d/2-1, d/2-1)}`. -/
theorem isReproducingKernel_sphericalHarmonics (hd : 1 ≤ d) (l : ℕ) :
    IsReproducingKernel (𝔉(sphericalHarmonics d l)) (normSphereMeasure d) fun x y : Sph d ↦
      (((finrank ℂ (sphericalHarmonics d l) /
          (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l).eval 1 *
        (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l).eval
          (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ)) : ℂ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  cases l with
  | zero =>
    have h0 : sphericalHarmonics d 0 = spherePolys d 0 := by
      rw [spherePolys_eq_iSup]
      simp
    have hfr : finrank ℂ (spherePolys d 0) = spherePolysDim d 0 := rfl
    have h := isReproducingKernel_spherePolys hd 0
    rw [h0, hfr]
    simpa only [Polynomial.jacobi_zero] using h
  | succ m =>
    obtain ⟨c, hc⟩ := kernelPoly_succ_sub hd m
    have h1 := eval_one_kernelPoly_succ_sub hd m
    have hP := (eval_one_jacobi_pos hb ((d : ℝ) / 2 - 1) (m + 1)).ne'
    have hcv : c = finrank ℂ (sphericalHarmonics d (m + 1)) /
        (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) (m + 1)).eval 1 := by
      rw [eq_div_iff hP, ← h1, hc, Polynomial.eval_C_mul]
    simpa only [hc, hcv, Polynomial.eval_C_mul] using isReproducingKernel_sub hd m

/-- `C_k^{(d-1)/2} = (d-1)_k / (d/2)_k · P_k^{(d/2-1, d/2-1)}`. -/
private theorem gegenbauer_eq_C_mul_jacobi (hd : 1 ≤ d) (k : ℕ) : ℭ[d, k] =
    Polynomial.C ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
      Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [gegenbauer_eq_jacobi_of_neg_half_lt (by linarith) k,
    show 2 * (((d : ℝ) - 1) / 2) = d - 1 by ring,
    show ((d : ℝ) - 1) / 2 + 1 / 2 = d / 2 by ring,
    show ((d : ℝ) - 1) / 2 - 1 / 2 = d / 2 - 1 by ring]

private lemma choose_eq_div_mul_choose (hd : 2 ≤ d) (m : ℕ) :
    ((m + 1 + d - 1).choose (m + 1) : ℝ) =
      (m + 1 + d - 1) / (d - 1) * ((d + (m + 1) - 2).choose (m + 1) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := Nat.choose_mul_succ_eq (d + m - 1) (m + 1)
  rw [show d + m - 1 + 1 = d + m by omega, show d + m - (m + 1) = d - 1 by omega] at h
  rw [show m + 1 + d - 1 = d + m by omega, show d + (m + 1) - 2 = d + m - 1 by omega,
    div_mul_eq_mul_div, eq_div_iff (by linarith : (d : ℝ) - 1 ≠ 0)]
  have h' := congrArg (fun n : ℕ ↦ (n : ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_add, Nat.cast_one] at h'
  linear_combination (-1 : ℝ) * h'

/-- The zonal harmonic of degree `m + 1` is the difference of the kernel polynomials of degrees
`m + 1` and `m`. -/
private theorem C_mul_gegenbauer_eq_sub (hd : 2 ≤ d) (m : ℕ) :
    Polynomial.C ((2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1)) * ℭ[d, m + 1] =
      kernelPoly d (m + 1) - kernelPoly d m := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c, hc⟩ := kernelPoly_succ_sub hd1 m
  have h1 := eval_one_kernelPoly_succ_sub hd1 m
  set g := kernelPoly d (m + 1) - kernelPoly d m
  set q := (ascPochhammer ℝ (m + 1)).eval ((d : ℝ) - 1) /
    (ascPochhammer ℝ (m + 1)).eval ((d : ℝ) / 2) with hq
  have hq0 : q ≠ 0 := (div_pos (ascPochhammer_pos _ _ (by linarith))
    (ascPochhammer_pos _ _ (by linarith))).ne'
  have hgC : g = Polynomial.C (c / q) * ℭ[d, m + 1] := by
    rw [gegenbauer_eq_C_mul_jacobi hd1, ← hq, ← mul_assoc, ← Polynomial.C_mul,
      div_mul_cancel₀ _ hq0]
    exact hc
  have hch := choose_eq_div_mul_choose hd m
  have hC1 : (0 : ℝ) < ((d + (m + 1) - 2).choose (m + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hcq : c / q = (2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1) := by
    rw [hgC, Polynomial.eval_C_mul, eval_one_gegenbauerPoly hd,
      finrank_sphericalHarmonics_eq_choose d _ (by omega), hch] at h1
    have h2 : ((m + 1 : ℕ) : ℝ) + d - 1 ≠ 0 := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + d - 1 := by
        have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      positivity
    have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
    refine mul_right_cancel₀ hC1.ne' (h1.trans ?_)
    push_cast at h2 ⊢
    field_simp
  rw [← hcq, ← hgC]

private lemma C_mul_gegenbauer_zero (hd : 2 ≤ d) :
    Polynomial.C ((2 * ((0 : ℕ) : ℝ) + d - 1) / (d - 1)) * ℭ[d, 0] = kernelPoly d 0 := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp [kernelPoly, h1, Polynomial.jacobi_zero, Polynomial.gegenbauer_zero, spherePolysDim_zero]

/-- **The reproducing kernel of the spherical harmonics** of degree `l` on `𝕊^d`, `d ≥ 2`, is the
zonal harmonic `(2l+d-1)/(d-1) C_l^{(d-1)/2}(⟨x, y⟩)`. -/
theorem isReproducingKernel_sphericalHarmonics_gegenbauer (hd : 2 ≤ d) (l : ℕ) :
    IsReproducingKernel (𝔉(sphericalHarmonics d l)) (normSphereMeasure d) fun x y : Sph d ↦
      (((2 * l + d - 1) / (d - 1) *
        (ℭ[d, l]).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ) : ℂ) := by
  have hd1 : 1 ≤ d := by omega
  simp only [← Polynomial.eval_C_mul]
  cases l with
  | zero =>
    have h0 : sphericalHarmonics d 0 = spherePolys d 0 := by
      rw [spherePolys_eq_iSup]
      simp
    rw [h0, C_mul_gegenbauer_zero hd]
    exact isReproducingKernel_kernelPoly hd1 0
  | succ m =>
    rw [C_mul_gegenbauer_eq_sub hd]
    exact isReproducingKernel_sub hd1 m

/-- **The kernel of the polynomials is the sum of the zonal harmonics**, `d ≥ 2`. -/
theorem sum_eval_gegenbauer_eq_eval_jacobi (hd : 2 ≤ d) (L : ℕ) (t : ℝ) :
    ∑ l ∈ Finset.range (L + 1), (2 * l + d - 1) / (d - 1) * (ℭ[d, l]).eval t =
      spherePolysDim d L / (𝔓[d, L]).eval 1 * (𝔓[d, L]).eval t := by
  rw [← Polynomial.eval_C_mul, ← kernelPoly]
  induction L with
  | zero => rw [Finset.sum_range_one, ← Polynomial.eval_C_mul, C_mul_gegenbauer_zero hd]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Polynomial.eval_C_mul, C_mul_gegenbauer_eq_sub hd,
      Polynomial.eval_sub]
    ring

/-- `P_l^{(-1/2,-1/2)}(cos t) = P_l(1) cos (l t)`. -/
private lemma eval_cos_jacobi_neg_half (l : ℕ) (t : ℝ) :
    (Polynomial.jacobi (-(1 / 2) : ℝ) (-(1 / 2)) l).eval (Real.cos t) =
      (Polynomial.jacobi (-(1 / 2) : ℝ) (-(1 / 2)) l).eval 1 * Real.cos (l * t) := by
  have h := Polynomial.eq_C_mul_jacobi_of_ode_real (α := -(1 / 2)) (β := -(1 / 2)) (by norm_num)
    (n := l) (p := Polynomial.Chebyshev.T ℝ l) (by rw [Polynomial.Chebyshev.natDegree_T]; simp) (by
      have h := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T
        (R := ℝ) (l : ℤ)
      have e1 : (-(1 / 2) - -(1 / 2) : ℝ) = 0 := by norm_num
      have e2 : (-(1 / 2) + -(1 / 2) + 2 : ℝ) = 1 := by norm_num
      have e3 : ((l : ℝ) * (l + -(1 / 2) + -(1 / 2) + 1) : ℝ) = (l : ℝ) ^ 2 := by ring
      rw [e1, e2, e3]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        Int.cast_natCast, map_zero, map_one, map_pow, map_natCast] at h ⊢
      linear_combination h)
  have h1 := congrArg (Polynomial.eval 1) h
  have h2 := congrArg (Polynomial.eval (Real.cos t)) h
  rw [Polynomial.eval_C_mul] at h1 h2
  rw [Polynomial.Chebyshev.T_real_cos] at h2
  simp only [Polynomial.Chebyshev.T_eval_one] at h1
  push_cast at h2
  rw [h2]
  linear_combination (-(Polynomial.jacobi (-(1 / 2) : ℝ) (-(1 / 2)) l).eval (Real.cos t)) * (-h1)

/-- On the circle the reproducing kernel of the harmonics of degree `l ≥ 1` is `2 cos (l θ)`, where
`θ` is the geodesic distance. -/
theorem isReproducingKernel_sphericalHarmonics_circle {l : ℕ} (hl : 1 ≤ l) :
    IsReproducingKernel (𝔉(sphericalHarmonics 1 l)) (normSphereMeasure 1) fun x y : Sph 1 ↦
      ((2 * Real.cos (l * geoDist x y) : ℝ) : ℂ) := by
  have h := isReproducingKernel_sphericalHarmonics le_rfl l
  have hf : (finrank ℂ (sphericalHarmonics 1 l) : ℝ) = 2 := by
    rw [finrank_sphericalHarmonics,
      MvPolynomial.finrank_harmonicSubmodule_of_card_eq_two (by simp) (by omega)]
    norm_num
  have e : (((1 : ℕ) : ℝ) / 2 - 1) = -(1 / 2) := by norm_num
  rw [hf, e] at h
  have hP : (Polynomial.jacobi (-(1 / 2) : ℝ) (-(1 / 2)) l).eval 1 ≠ 0 :=
    (eval_one_jacobi_pos (by norm_num) _ l).ne'
  have key : ∀ x y : Sph 1, 2 * Real.cos (l * geoDist x y) =
      2 / (Polynomial.jacobi (-(1 / 2) : ℝ) (-(1 / 2)) l).eval 1 *
        (Polynomial.jacobi (-(1 / 2) : ℝ) (-(1 / 2)) l).eval
          (inner ℝ (x : 𝔼 1) (y : 𝔼 1)) := fun x y ↦ by
    rw [← cos_geoDist, eval_cos_jacobi_neg_half]
    field_simp
  simpa only [key] using h

/-- The kernel of `spherePolys d L` is a projection kernel, `d ≥ 1`. -/
theorem isProjectionKernel_spherePolys (hd : 1 ≤ d) (L : ℕ) :
    IsProjectionKernel (normSphereMeasure d) fun x y : Sph d ↦
      (((spherePolysDim d L / (𝔓[d, L]).eval 1 *
        (𝔓[d, L]).eval (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ)) : ℂ) :=
  (isReproducingKernel_spherePolys hd L).isProjectionKernel (isL2Subspace_map_coeFn _ _) (by
    simp only [Function.uncurry_def]
    fun_prop)

/-- The kernel of `sphericalHarmonics d l` is a projection kernel, `d ≥ 1`. -/
theorem isProjectionKernel_sphericalHarmonics (hd : 1 ≤ d) (l : ℕ) :
    IsProjectionKernel (normSphereMeasure d) fun x y : Sph d ↦
      (((finrank ℂ (sphericalHarmonics d l) /
          (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l).eval 1 *
        (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l).eval
          (inner ℝ (x : 𝔼 d) (y : 𝔼 d)) : ℝ)) : ℂ) :=
  (isReproducingKernel_sphericalHarmonics hd l).isProjectionKernel (isL2Subspace_map_coeFn _ _) (by
    simp only [Function.uncurry_def]
    fun_prop)

end AnalysisToolkit
