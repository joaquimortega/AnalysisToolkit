/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Defs
import AnalysisToolkit.FinitePerimeter.Sphere.Calculus
import AnalysisToolkit.Isoperimetry.SphereTwo
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# The Hopf map and the isoperimetric inequality of the complex projective line

## Main definitions

* `hopfSphere`: the Hopf map `(z, w) ↦ (2 Re(z̄ w), 2 Im(z̄ w), |z|² - |w|²)` from the unit sphere
  of `ℂ²` to `𝕊²`; `hopfQuadMap`: the same formula from `ℂ²` to `ℝ³`.

## Main results

* `map_hopfSphere`: the image of the uniform measure of the unit sphere of `ℂ²` is the one of `𝕊²`.
* `hopfSphere_eq_hopfSphere_iff`, `hopfSphere_surjective`: the fibres are the circles
  `{c ζ : |c| = 1}`, and the map is onto.
* `two_mul_spherePerimeter_le_preimage_hopfSphere`: the perimeter of the preimage of `B` is at least
  twice the perimeter of `B`.
* `two_mul_sqrt_le_spherePerimeter_of_circle`: a measurable subset of the unit sphere of `ℂ²` that
  is invariant under the circle and has normalized measure `a` has perimeter at least
  `2 √(a (1 - a))`.
  The subsets of the complex projective line are the circle invariant subsets of the sphere.

Tau Ceti has the same map, `TauCeti.hopfMap`, with its fibres and that it is onto
(`TauCeti.Geometry.Manifold.Instances.Sphere.Hopf`, not compiled in the package store); the results
on the measure and the perimeter are not there.

The factor `2` appears because the Hopf map doubles the length of the vectors orthogonal to the
fibres. A tangent field `φ` of `𝕊²` is lifted to `ζ ↦ (∑ φ_j(π(ζ)) σ_j) ζ`, with the Pauli matrices
`σ_j`; the lift is tangent, has the same norm, and its divergence is `2 (div φ) ∘ π`.

**Provenance.** New in this library.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace AnalysisToolkit

/-! ### The Hopf map and the Pauli matrices -/

/-- The quadratic map `ℂ² → ℝ³`, `(z, w) ↦ (2 Re(z̄ w), 2 Im(z̄ w), |z|² - |w|²)`, whose restriction
to the unit sphere is the Hopf map `hopfSphere`. -/
def hopfQuadMap (ζ : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (conj (ζ 0) * ζ 1).re, 2 * (conj (ζ 0) * ζ 1).im, ‖ζ 0‖ ^ 2 - ‖ζ 1‖ ^ 2]

private lemma inner_C2 (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℝ = (x 0).re * (y 0).re + (x 0).im * (y 0).im +
      ((x 1).re * (y 1).re + (x 1).im * (y 1).im) := by
  change (inner ℂ x y).re = _ -- the real inner product of `ℂ²` is the real part of the complex one
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma norm_sq_C2 (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0).re ^ 2 + (x 0).im ^ 2 + ((x 1).re ^ 2 + (x 1).im ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_C2]
  ring

private lemma inner_R3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma norm_sq_R3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R3]
  ring

/-- `(∑ v_j σ_j) ζ`, with the Pauli matrices `σ_j`, as a bilinear map. -/
private def pauliLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mk₂ ℝ (fun v ζ ↦ !₂[v 2 * ζ 0 + (v 0 - Complex.I * v 1) * ζ 1,
      (v 0 + Complex.I * v 1) * ζ 0 - v 2 * ζ 1])
    (fun v v' ζ ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun c v ζ ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun v ζ ζ' ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun c v ζ ↦ by ext j; fin_cases j <;> simp <;> ring)

private lemma pauliLin_zero (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    pauliLin v ζ 0 = v 2 * ζ 0 + (v 0 - Complex.I * v 1) * ζ 1 := rfl

private lemma pauliLin_one (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    pauliLin v ζ 1 = (v 0 + Complex.I * v 1) * ζ 0 - v 2 * ζ 1 := rfl

/-- The symmetric bilinear map with `hopfLin ζ ζ = hopfQuadMap ζ`. -/
private def hopfLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun ζ η ↦ !₂[(conj (ζ 0) * η 1 + conj (η 0) * ζ 1).re,
      (conj (ζ 0) * η 1 + conj (η 0) * ζ 1).im, (conj (ζ 0) * η 0 - conj (ζ 1) * η 1).re])
    (fun ζ ζ' η ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun c ζ η ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun ζ η η' ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun c ζ η ↦ by ext j; fin_cases j <;> simp <;> ring)

private lemma hopfLin_zero (ζ η : EuclideanSpace ℂ (Fin 2)) :
    hopfLin ζ η 0 = (conj (ζ 0) * η 1 + conj (η 0) * ζ 1).re := rfl

private lemma hopfLin_one (ζ η : EuclideanSpace ℂ (Fin 2)) :
    hopfLin ζ η 1 = (conj (ζ 0) * η 1 + conj (η 0) * ζ 1).im := rfl

private lemma hopfLin_two (ζ η : EuclideanSpace ℂ (Fin 2)) :
    hopfLin ζ η 2 = (conj (ζ 0) * η 0 - conj (ζ 1) * η 1).re := rfl

private lemma hopfLin_self (ζ : EuclideanSpace ℂ (Fin 2)) : hopfLin ζ ζ = hopfQuadMap ζ := by
  ext j
  fin_cases j <;>
    simp [hopfLin_zero, hopfLin_one, hopfLin_two, hopfQuadMap, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] <;> ring

private lemma hopfLin_comm (ζ η : EuclideanSpace ℂ (Fin 2)) : hopfLin ζ η = hopfLin η ζ := by
  ext j
  fin_cases j <;> simp [hopfLin_zero, hopfLin_one, hopfLin_two] <;> ring

/-- `⟨(v·σ)ζ, ζ⟩ = ⟨v, π(ζ)⟩`. -/
private lemma inner_pauliLin_self (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    ⟪pauliLin v ζ, ζ⟫_ℝ = ⟪v, hopfQuadMap ζ⟫_ℝ := by
  rw [← hopfLin_self, inner_C2, inner_R3, pauliLin_zero, pauliLin_one, hopfLin_zero, hopfLin_one,
    hopfLin_two]
  simp
  ring

/-- `|(v·σ)ζ| = |v| |ζ|`. -/
private lemma norm_pauliLin (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    ‖pauliLin v ζ‖ = ‖v‖ * ‖ζ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_C2, norm_sq_C2, norm_sq_R3,
    pauliLin_zero, pauliLin_one]
  simp
  ring

/-- `|π(ζ)| = |ζ|²`, for `π = hopfQuadMap`. -/
theorem norm_hopfQuadMap (ζ : EuclideanSpace ℂ (Fin 2)) : ‖hopfQuadMap ζ‖ = ‖ζ‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← hopfLin_self, norm_sq_R3, norm_sq_C2,
    hopfLin_zero, hopfLin_one, hopfLin_two]
  simp
  ring

/-- The derivative of the Hopf map in the direction `(v·σ)ζ` is `2|ζ|² v`. -/
private lemma hopfLin_pauliLin (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    hopfLin ζ (pauliLin v ζ) = ‖ζ‖ ^ 2 • v := by
  rw [norm_sq_C2]
  ext j
  fin_cases j <;>
    simp [hopfLin_zero, hopfLin_one, hopfLin_two, pauliLin_zero, pauliLin_one] <;> ring

/-- `π((v·σ)ζ) = 2⟨v, π(ζ)⟩v - |v|² π(ζ)`. -/
private lemma hopfQuadMap_pauliLin (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    hopfQuadMap (pauliLin v ζ) = (2 * ⟪v, hopfQuadMap ζ⟫_ℝ) • v - ‖v‖ ^ 2 • hopfQuadMap ζ := by
  rw [← hopfLin_self, ← hopfLin_self, inner_R3, norm_sq_R3]
  ext j
  fin_cases j <;>
    simp [hopfLin_zero, hopfLin_one, hopfLin_two, pauliLin_zero, pauliLin_one] <;> ring

/-- The quaternionic structure `(z, w) ↦ (-w̄, z̄)` of `ℂ²`. -/
private def quatLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun ζ := !₂[-conj (ζ 1), conj (ζ 0)]
  map_add' ζ η := by
    ext j
    fin_cases j
    · simp; ring
    · simp
  map_smul' c ζ := by ext j; fin_cases j <;> simp

private lemma quatLin_zero (ζ : EuclideanSpace ℂ (Fin 2)) : quatLin ζ 0 = -conj (ζ 1) := rfl

private lemma quatLin_one (ζ : EuclideanSpace ℂ (Fin 2)) : quatLin ζ 1 = conj (ζ 0) := rfl

private lemma quatLin_quatLin (ζ : EuclideanSpace ℂ (Fin 2)) : quatLin (quatLin ζ) = -ζ := by
  ext j
  fin_cases j <;> simp [quatLin_zero, quatLin_one]

private lemma norm_quatLin (ζ : EuclideanSpace ℂ (Fin 2)) : ‖quatLin ζ‖ = ‖ζ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_C2, norm_sq_C2, quatLin_zero,
    quatLin_one]
  simp
  ring

/-- The quaternionic structure anticommutes with the Pauli matrices. -/
private lemma pauliLin_quatLin (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    pauliLin v (quatLin ζ) = -quatLin (pauliLin v ζ) := by
  ext j
  fin_cases j <;> simp [quatLin_zero, quatLin_one, pauliLin_zero, pauliLin_one] <;> ring

private lemma hopfQuadMap_quatLin (ζ : EuclideanSpace ℂ (Fin 2)) :
    hopfQuadMap (quatLin ζ) = -hopfQuadMap ζ := by
  rw [← hopfLin_self, ← hopfLin_self]
  ext j
  fin_cases j <;>
    simp [hopfLin_zero, hopfLin_one, hopfLin_two, quatLin_zero, quatLin_one] <;> ring

private lemma pauliLin_pauliLin (v : EuclideanSpace ℝ (Fin 3)) (ζ : EuclideanSpace ℂ (Fin 2)) :
    pauliLin v (pauliLin v ζ) = ‖v‖ ^ 2 • ζ := by
  rw [norm_sq_R3]
  ext j
  fin_cases j <;> simp [pauliLin_zero, pauliLin_one] <;> ring_nf <;> simp

/-- The real trace of `v·σ` is zero. -/
private lemma trace_pauliLin (v : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ _ (pauliLin v) = 0 := by
  have h1 : (pauliLin v ∘ₗ quatLin) ∘ₗ quatLin = -pauliLin v :=
    LinearMap.ext fun ζ ↦ by simp [quatLin_quatLin]
  have h2 : quatLin ∘ₗ (pauliLin v ∘ₗ quatLin) = pauliLin v :=
    LinearMap.ext fun ζ ↦ by simp [pauliLin_quatLin, quatLin_quatLin]
  have h3 := LinearMap.trace_comp_comm' (R := ℝ) (pauliLin v ∘ₗ quatLin) quatLin
  rw [h1, h2, map_neg] at h3
  linarith

/-! ### The fibres -/

private lemma two_mul_norm_inner_sq (ζ η : EuclideanSpace ℂ (Fin 2)) :
    2 * ‖inner ℂ ζ η‖ ^ 2 = ‖ζ‖ ^ 2 * ‖η‖ ^ 2 + ⟪hopfQuadMap ζ, hopfQuadMap η⟫_ℝ := by
  rw [← hopfLin_self, ← hopfLin_self, inner_R3, norm_sq_C2, norm_sq_C2, hopfLin_zero, hopfLin_one,
    hopfLin_two, hopfLin_zero, hopfLin_one, hopfLin_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Two unit vectors with the same image differ by a factor of modulus one. -/
private lemma exists_eq_smul_of_hopfQuadMap_eq {ζ η : EuclideanSpace ℂ (Fin 2)} (hζ : ‖ζ‖ = 1)
    (hη : ‖η‖ = 1) (h : hopfQuadMap ζ = hopfQuadMap η) : ∃ c : ℂ, ‖c‖ = 1 ∧ η = c • ζ := by
  have h1 : ‖(inner ℂ ζ η : ℂ)‖ ^ 2 = 1 := by
    have := two_mul_norm_inner_sq ζ η
    rw [h, real_inner_self_eq_norm_sq, norm_hopfQuadMap, hζ, hη] at this
    linarith
  refine ⟨inner ℂ ζ η, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, ?_⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq (𝕜 := ℂ), inner_smul_right,
    norm_smul, mul_pow, h1, hζ, hη]
  have h2 : (inner ℂ ζ η : ℂ) * inner ℂ η ζ = 1 := by
    rw [← inner_conj_symm η ζ, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, Complex.ofReal_one]
  rw [h2]
  norm_num

/-- `π(c ζ) = |c|² π(ζ)`, for `π = hopfQuadMap`. -/
theorem hopfQuadMap_smul (c : ℂ) (ζ : EuclideanSpace ℂ (Fin 2)) :
    hopfQuadMap (c • ζ) = ‖c‖ ^ 2 • hopfQuadMap ζ := by
  ext j
  fin_cases j <;>
    simp [hopfQuadMap, Complex.sq_norm, Complex.normSq_apply, mul_pow] <;> ring

/-- **The Hopf map** `(z, w) ↦ (2 Re(z̄ w), 2 Im(z̄ w), |z|² - |w|²)` from the unit sphere of `ℂ²`
to `𝕊²`. Tau Ceti has the same map with the name `TauCeti.hopfMap`. -/
def hopfSphere (ζ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : Sph 2 :=
  ⟨hopfQuadMap ζ, by
    rw [mem_sphere_zero_iff_norm, norm_hopfQuadMap, norm_eq_of_mem_sphere, one_pow]⟩

private lemma contDiff_hopfQuadMap : ContDiff ℝ ∞ hopfQuadMap := by
  have h : hopfQuadMap = fun ζ ↦ hopfLin.toContinuousBilinearMap ζ ζ := funext fun ζ ↦ by
    rw [LinearMap.toContinuousBilinearMap_apply, hopfLin_self]
  rw [h]
  exact hopfLin.toContinuousBilinearMap.contDiff.clm_apply contDiff_id

/-- **The fibres of the Hopf map** are the circles `{c ζ : |c| = 1}`. Tau Ceti has
`TauCeti.hopfMap_eq_hopfMap_iff`. -/
theorem hopfSphere_eq_hopfSphere_iff {ζ η : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} :
    hopfSphere ζ = hopfSphere η ↔ ∃ c : ℂ, ‖c‖ = 1 ∧
      (η : EuclideanSpace ℂ (Fin 2)) = c • (ζ : EuclideanSpace ℂ (Fin 2)) := by
  refine ⟨fun h ↦ exists_eq_smul_of_hopfQuadMap_eq (norm_eq_of_mem_sphere ζ)
    (norm_eq_of_mem_sphere η) (congrArg Subtype.val h), fun ⟨c, hc, h⟩ ↦ Subtype.ext ?_⟩
  change hopfQuadMap ζ = hopfQuadMap η -- the value of `hopfSphere ζ` is `hopfQuadMap ζ`
  rw [h, hopfQuadMap_smul, hc, one_pow, one_smul]

/-- The Hopf map is continuous. -/
theorem continuous_hopfSphere : Continuous hopfSphere :=
  (contDiff_hopfQuadMap.continuous.comp continuous_subtypeVal).subtype_mk _

/-! ### The image of the measure -/

/-- For `|v| = 1`, the involutive isometry `ζ ↦ (v·σ)Jζ`; it lifts the reflection in `vᗮ`. -/
private def liftReflection (v : Sph 2) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toLinearEquiv := LinearEquiv.ofInvolutive (pauliLin v ∘ₗ quatLin) fun ζ ↦ by
    simp [pauliLin_quatLin, quatLin_quatLin, pauliLin_pauliLin]
  norm_map' ζ := by
    change ‖pauliLin v (quatLin ζ)‖ = ‖ζ‖ -- `liftReflection v` is `pauliLin v` after `quatLin`
    rw [norm_pauliLin, norm_quatLin, norm_eq_of_mem_sphere, one_mul]

private lemma hopfQuadMap_liftReflection (v : Sph 2) (ζ : EuclideanSpace ℂ (Fin 2)) :
    hopfQuadMap (liftReflection v ζ) =
      (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection (hopfQuadMap ζ) := by
  -- `liftReflection v` is `pauliLin v` after `quatLin`
  change hopfQuadMap (pauliLin v (quatLin ζ)) = _
  rw [hopfQuadMap_pauliLin, hopfQuadMap_quatLin, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere]
  simp only [inner_neg_right, one_pow, one_smul, RCLike.ofReal_real_eq_id, id, div_one]
  module

/-- The image of the uniform measure of `𝕊³` under the Hopf map is invariant under the
reflections. -/
private lemma map_reflection_map_hopfSphere (v : EuclideanSpace ℝ (Fin 3)) :
    ((uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).map hopfSphere).map
        (fun x : Sph 2 ↦ (ℝ ∙ v)ᗮ.reflection • x) =
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).map hopfSphere := by
  have hπ : Measurable hopfSphere := continuous_hopfSphere.measurable
  rcases eq_or_ne v 0 with rfl | hv
  · have h : (fun x : Sph 2 ↦ (ℝ ∙ (0 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection • x) = id := by
      ext1 x
      refine Subtype.ext ?_
      rw [LinearIsometryEquiv.coe_smul_unitSphere]
      exact Submodule.reflection_mem_subspace_eq_self (by simp)
    rw [h, Measure.map_id]
  set u : Sph 2 := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
  have hspan : (ℝ ∙ v) = ℝ ∙ (u : EuclideanSpace ℝ (Fin 3)) :=
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simpa using hv)) v).symm
  have hcomm : (fun x : Sph 2 ↦ (ℝ ∙ v)ᗮ.reflection • x) ∘ hopfSphere =
      hopfSphere ∘ Subtype.map (liftReflection u) fun x hx ↦ by simpa using hx := by
    ext1 ζ
    refine Subtype.ext ?_
    -- both sides as points of `ℝ³`
    change (((ℝ ∙ v)ᗮ.reflection • hopfSphere ζ : Sph 2) : EuclideanSpace ℝ (Fin 3)) =
      hopfQuadMap (liftReflection u ζ)
    rw [LinearIsometryEquiv.coe_smul_unitSphere]
    -- the point of the sphere `hopfSphere ζ` is `hopfQuadMap ζ`
    change (ℝ ∙ v)ᗮ.reflection (hopfQuadMap ζ) = hopfQuadMap (liftReflection u ζ)
    rw [hopfQuadMap_liftReflection]
    simp only [hspan]
  have hs : Measurable fun x : Sph 2 ↦ (ℝ ∙ v)ᗮ.reflection • x :=
    (continuous_const_smul _).measurable
  rw [Measure.map_map hs hπ, hcomm, ← Measure.map_map hπ
    ((liftReflection u).continuous.measurable.subtype_map _),
    LinearIsometryEquiv.map_uniformSphereMeasure]

/-- The Hopf map sends the uniform measure of `𝕊³` to the one of `𝕊²`. -/
theorem map_hopfSphere : (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).map hopfSphere =
    normSphereMeasure 2 := by
  set μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))
  set ν := μ.map hopfSphere with hν
  have hπ : Measurable hopfSphere := continuous_hopfSphere.measurable
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.map_apply hπ .univ, preimage_univ, measure_univ]⟩
  -- invariance under reflections
  have hrefl (v : EuclideanSpace ℝ (Fin 3)) :
      ν.map (fun x : Sph 2 ↦ (ℝ ∙ v)ᗮ.reflection • x) = ν :=
    map_reflection_map_hopfSphere v
  -- invariance under all isometries
  have hall (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
      ν.map (fun x : Sph 2 ↦ A • x) = ν := by
    obtain ⟨l, -, rfl⟩ := A.reflections_generate_dim
    induction l with
    | nil => simp
    | cons v l ih =>
      have h : (fun x : Sph 2 ↦ ((v :: l).map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod • x) =
          (fun x ↦ (ℝ ∙ v)ᗮ.reflection • x) ∘
            fun x ↦ (l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod • x := by
        ext1 x
        simp [mul_smul]
      rw [h, ← Measure.map_map (continuous_const_smul _).measurable
        (continuous_const_smul _).measurable, ih, hrefl]
  have hinv : SMulInvariantMeasure
      (unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) (Sph 2) ν := by
    refine ⟨fun U s hs ↦ ?_⟩
    have hU : (U • · : Sph 2 → Sph 2) = fun x ↦ Unitary.linearIsometryEquiv U • x :=
      funext fun x ↦ (Unitary.linearIsometryEquiv_smul_unitSphere U x).symm
    rw [hU, ← Measure.map_apply (continuous_const_smul _).measurable hs, hall]
  have h := eq_measure_univ_smul_uniformSphereMeasure ν
  rw [measure_univ, one_smul] at h
  rw [h, normSphereMeasure_eq_uniformSphereMeasure]

/-- The Hopf map is onto. Tau Ceti has `TauCeti.hopfMap_surjective`. -/
theorem hopfSphere_surjective : Function.Surjective hopfSphere := by
  have hK : IsClosed (range hopfSphere) := (isCompact_range continuous_hopfSphere).isClosed
  have h0 : normSphereMeasure 2 (range hopfSphere)ᶜ = 0 := by
    rw [← map_hopfSphere, Measure.map_apply continuous_hopfSphere.measurable hK.measurableSet.compl]
    have : hopfSphere ⁻¹' (range hopfSphere)ᶜ = ∅ := by
      ext ζ
      simp
    rw [this, measure_empty]
  have h1 : sphereMeasure 2 (range hopfSphere)ᶜ = 0 := by
    rw [normSphereMeasure, smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have h2 := (hK.isOpen_compl.measure_eq_zero_iff (μ := sphereMeasure 2)).1 h1
  rwa [compl_empty_iff, range_eq_univ] at h2

/-! ### The horizontal lift of a tangent field -/

/-- The field `Ψ(ζ) = (∑ φ_j(π(ζ)) σ_j) ζ`, twice the horizontal lift of `φ`. -/
private def hopfLift (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  pauliLin.toContinuousBilinearMap (φ (hopfQuadMap ζ)) ζ

private lemma hopfLift_apply (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℂ (Fin 2)) : hopfLift φ ζ = pauliLin (φ (hopfQuadMap ζ)) ζ :=
  LinearMap.toContinuousBilinearMap_apply _ _ _

private lemma contDiff_hopfLift {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (hopfLift φ) :=
  (pauliLin.toContinuousBilinearMap.contDiff.comp (hφ.comp contDiff_hopfQuadMap)).clm_apply
    contDiff_id

/-- `div Ψ = 2 (div φ) ∘ π`. -/
private lemma sphereDiv_hopfLift {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) (ht : IsSphereTangent φ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphereDiv (hopfLift φ) ζ = 2 * sphereDiv φ (hopfSphere ζ) := by
  set P := pauliLin.toContinuousBilinearMap
  set H := hopfLin.toContinuousBilinearMap
  set L := fderiv ℝ φ (hopfQuadMap ζ)
  have hH : HasFDerivAt hopfQuadMap ((2 : ℝ) • H ζ) ζ := by
    have h1 := H.hasFDerivAt_of_bilinear (hasFDerivAt_id (ζ : EuclideanSpace ℂ (Fin 2)))
      (hasFDerivAt_id (ζ : EuclideanSpace ℂ (Fin 2)))
    have h2 : hopfQuadMap = fun ζ ↦ H (id ζ) (id ζ) := funext fun ζ ↦ (hopfLin_self ζ).symm
    rw [h2]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun η ↦ ?_)
    -- evaluate the derivative of the bilinear map: one term for each argument of `hopfLin`
    change hopfLin ζ η + hopfLin η ζ = (2 : ℝ) • hopfLin ζ η
    rw [hopfLin_comm η, two_smul]
  have hg : HasFDerivAt (fun ζ ↦ φ (hopfQuadMap ζ)) (L ∘L ((2 : ℝ) • H ζ)) ζ :=
    ((hφ.differentiable (by simp) _).hasFDerivAt).comp _ hH
  have hD : fderiv ℝ (hopfLift φ) ζ =
      P (φ (hopfQuadMap ζ)) + P.flip ζ ∘L (L ∘L ((2 : ℝ) • H ζ)) := by
    refine ((P.hasFDerivAt_of_bilinear hg (hasFDerivAt_id _)).congr_fderiv ?_).fderiv
    exact ContinuousLinearMap.ext fun η ↦ rfl
  have htr : LinearMap.trace ℝ _ ((P.flip ζ ∘L (L ∘L ((2 : ℝ) • H ζ)) :
      EuclideanSpace ℂ (Fin 2) →L[ℝ] _) : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] _) =
        2 * LinearMap.trace ℝ _ (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
    have h1 := LinearMap.trace_comp_comm' (R := ℝ)
      (P.flip ζ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2))
      ((L ∘L ((2 : ℝ) • H ζ) : EuclideanSpace ℂ (Fin 2) →L[ℝ] _) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    have h2 : ((L ∘L ((2 : ℝ) • H ζ) : EuclideanSpace ℂ (Fin 2) →L[ℝ] _) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
          (P.flip ζ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2)) =
        (2 : ℝ) • (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
      refine LinearMap.ext fun v ↦ ?_
      -- evaluate the composition: `P.flip ζ` sends `v` to `pauliLin v ζ`
      change L ((2 : ℝ) • hopfLin ζ (pauliLin v ζ)) = (2 : ℝ) • L v
      rw [hopfLin_pauliLin, norm_eq_of_mem_sphere, one_pow, one_smul, map_smul]
    rw [h2, map_smul, smul_eq_mul] at h1
    exact h1.symm
  have hP : LinearMap.trace ℝ _ (P (φ (hopfQuadMap ζ)) : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] _) = 0 :=
    trace_pauliLin _
  have hn : fderiv ℝ (hopfLift φ) ζ ζ = pauliLin (φ (hopfQuadMap ζ)) ζ +
      pauliLin ((2 : ℝ) • L (hopfQuadMap ζ)) ζ := by
    rw [hD]
    -- evaluate the sum of linear maps: `P a ζ` is `pauliLin a ζ`
    change pauliLin (φ (hopfQuadMap ζ)) ζ + pauliLin (L ((2 : ℝ) • hopfLin ζ ζ)) ζ = _
    rw [hopfLin_self, map_smul]
  have ht' : ⟪φ (hopfQuadMap ζ), hopfQuadMap ζ⟫_ℝ = 0 := ht (hopfSphere ζ)
  rw [sphereDiv, hn, inner_add_left, inner_pauliLin_self, inner_pauliLin_self, ht', hD,
    ContinuousLinearMap.toLinearMap_add, map_add, hP, htr, real_inner_smul_left, sphereDiv]
  -- the two traces and inner products, with the vanishing terms written as `0`
  change 0 + 2 * LinearMap.trace ℝ _ (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) -
    (0 + 2 * ⟪L (hopfQuadMap ζ), hopfQuadMap ζ⟫_ℝ) = 2 * (LinearMap.trace ℝ _
      (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) - ⟪L (hopfQuadMap ζ), hopfQuadMap ζ⟫_ℝ)
  ring

/-! ### The inequality on the projective line -/

/-- The perimeter of the preimage of `B ⊆ 𝕊²` by the Hopf map is at least twice the one of `B`.
The two are in fact equal for measurable `B`, which is not proved here. If `B` is not measurable,
the perimeters have no geometric meaning: in their definition an integral that does not exist counts
as `0`. -/
theorem two_mul_spherePerimeter_le_preimage_hopfSphere (B : Set (Sph 2)) :
    2 * spherePerimeter B ≤ spherePerimeter (hopfSphere ⁻¹' B) := by
  rw [spherePerimeter, sphereTotalVariation_eq]
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun φ hφ ↦ iSup₂_le fun ht h1 ↦ ?_
  -- an integrand that is not measurable has integral zero
  by_cases hm : AEStronglyMeasurable (fun x : Sph 2 ↦ B.indicator (1 : Sph 2 → ℝ) x * sphereDiv φ x)
    (normSphereMeasure 2)
  swap
  · simp [integral_non_aestronglyMeasurable hm]
  have key : ∫ ζ, (hopfSphere ⁻¹' B).indicator 1 ζ * sphereDiv (hopfLift φ) ζ
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) =
        2 * ∫ x, B.indicator 1 x * sphereDiv φ x ∂normSphereMeasure 2 := by
    have h3 := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)))
      continuous_hopfSphere.measurable.aemeasurable (by rwa [map_hopfSphere])
    rw [map_hopfSphere] at h3
    rw [h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have h2 : (hopfSphere ⁻¹' B).indicator (1 : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ℝ) ζ =
        B.indicator 1 (hopfSphere ζ) := rfl
    simp only [sphereDiv_hopfLift hφ ht, h2]
    ring
  have h2 (t : ℝ) : 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  rw [h2, ← key]
  refine le_iSup₂_of_le (hopfLift φ) (contDiff_hopfLift hφ) (le_iSup₂_of_le ?_ ?_ le_rfl)
  · intro ζ
    rw [hopfLift_apply, inner_pauliLin_self]
    exact ht (hopfSphere ζ)
  · intro ζ
    rw [hopfLift_apply, norm_pauliLin, norm_eq_of_mem_sphere, mul_one]
    exact h1 (hopfSphere ζ)

/-- The image under the Hopf map of a set that is a union of fibres has at most the measure of the
set, which need not be measurable. -/
private lemma measure_image_hopfSphere_le {A : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (hA : hopfSphere ⁻¹' (hopfSphere '' A) = A) :
    normSphereMeasure 2 (hopfSphere '' A) ≤ uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) A := by
  rw [A.measure_eq_iInf_isOpen]
  refine le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ ?_
  -- the points whose whole fibre lies in `U`
  have hK : IsClosed (hopfSphere '' Uᶜ) :=
    (hU.isClosed_compl.isCompact.image continuous_hopfSphere).isClosed
  have hsub : hopfSphere '' A ⊆ (hopfSphere '' Uᶜ)ᶜ := by
    rintro _ hx ⟨ζ, hζ, rfl⟩
    exact hζ (hAU (hA ▸ hx : ζ ∈ A))
  refine (measure_mono hsub).trans ?_
  rw [← map_hopfSphere, Measure.map_apply continuous_hopfSphere.measurable hK.measurableSet.compl]
  exact measure_mono fun ζ hζ ↦ by_contra fun h ↦ hζ ⟨ζ, h, rfl⟩

/-- The image under the Hopf map of a null measurable union of fibres is null measurable. -/
private lemma nullMeasurableSet_image_hopfSphere
    {A : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (hA : NullMeasurableSet A (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))))
    (hsat : hopfSphere ⁻¹' (hopfSphere '' A) = A) :
    NullMeasurableSet (hopfSphere '' A) (normSphereMeasure 2) := by
  set B := hopfSphere '' A
  have hB' : hopfSphere '' Aᶜ = Bᶜ := by
    rw [← hsat, ← preimage_compl, image_preimage_eq _ hopfSphere_surjective]
  have h1 := measure_image_hopfSphere_le hsat
  have h2 := measure_image_hopfSphere_le (A := Aᶜ) (by rw [hB', preimage_compl, hsat])
  rw [hB'] at h2
  -- the measurable hulls of `B` and `Bᶜ` meet in a null set
  set t := toMeasurable (normSphereMeasure 2) B
  set u := toMeasurable (normSphereMeasure 2) Bᶜ
  have hu : MeasurableSet u := measurableSet_toMeasurable _ _
  have htu : t ∪ u = univ := eq_univ_of_forall fun x ↦ (em (x ∈ B)).imp
    (fun h ↦ subset_toMeasurable _ _ h) fun h ↦ subset_toMeasurable _ _ h
  have h3 := measure_union_add_inter (μ := normSphereMeasure 2) t hu
  rw [htu, measure_univ, measure_toMeasurable, measure_toMeasurable] at h3
  have h4 : normSphereMeasure 2 (t ∩ u) = 0 := by
    have h5 := h3.le.trans (add_le_add h1 h2)
    rw [measure_add_measure_compl₀ hA, measure_univ] at h5
    simpa using ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (h5.trans (add_zero 1).ge)
  have hsub : t \ B ⊆ t ∩ u := fun _ hx ↦ ⟨hx.1, subset_toMeasurable _ _ hx.2⟩
  have h5 : normSphereMeasure 2 (t \ B) = 0 := measure_mono_null hsub h4
  exact (measurableSet_toMeasurable _ _).nullMeasurableSet.congr
    ((ae_subset.2 h5).antisymm (.of_forall fun _ hx ↦ subset_toMeasurable _ _ hx))

/-- **The isoperimetric inequality of the complex projective line**: if `A ⊆ 𝕊³ ⊆ ℂ²` is measurable
and invariant under the multiplication by complex numbers of modulus one, and `a` is its normalized
measure, then its perimeter is at least `2 √(a (1 - a))`. -/
theorem two_mul_sqrt_le_spherePerimeter_of_circle
    {A : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (hA : NullMeasurableSet A (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))))
    (hinv : ∀ (c : ℂ) (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1), ‖c‖ = 1 →
      (y : EuclideanSpace ℂ (Fin 2)) = c • (x : EuclideanSpace ℂ (Fin 2)) → x ∈ A → y ∈ A) :
    ENNReal.ofReal (2 * √((uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).real A *
      (1 - (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).real A))) ≤ spherePerimeter A := by
  have hsat : hopfSphere ⁻¹' (hopfSphere '' A) = A := by
    refine Subset.antisymm (fun η hη ↦ ?_) (subset_preimage_image _ _)
    obtain ⟨ζ, hζ, h⟩ := hη
    obtain ⟨c, hc, h'⟩ := hopfSphere_eq_hopfSphere_iff.1 h
    exact hinv c ζ η hc h' hζ
  have hB := nullMeasurableSet_image_hopfSphere hA hsat
  have hm : (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).real A =
      (normSphereMeasure 2).real (hopfSphere '' A) := by
    rw [measureReal_def, measureReal_def, ← map_hopfSphere,
      Measure.map_apply₀ continuous_hopfSphere.measurable.aemeasurable (by rwa [map_hopfSphere]),
      hsat]
  calc _ = 2 * ENNReal.ofReal √((normSphereMeasure 2).real (hopfSphere '' A) *
        (1 - (normSphereMeasure 2).real (hopfSphere '' A))) := by
        rw [hm, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    _ ≤ 2 * spherePerimeter (hopfSphere '' A) := by
        gcongr
        exact sqrt_le_spherePerimeter_two hB
    _ ≤ spherePerimeter (hopfSphere ⁻¹' (hopfSphere '' A)) :=
        two_mul_spherePerimeter_le_preimage_hopfSphere _
    _ = _ := by rw [hsat]

end AnalysisToolkit
