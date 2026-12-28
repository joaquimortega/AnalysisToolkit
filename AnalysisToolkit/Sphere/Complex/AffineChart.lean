/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Complex.Measure
public import TauCeti.Analysis.Normed.Module.Normalize
import AnalysisToolkit.Sphere.Euclidean.Polar
import AnalysisToolkit.Sphere.Complex.Monomials
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The affine chart of the unit sphere of `ℂ^{d+1}` and the Fubini–Study density

The point `z` of `ℂᵈ` corresponds to the point `(1, z) / √(1 + ‖z‖²)` of the unit sphere of
`ℂ^{d+1}`. Functions on the sphere that are invariant under the circle are functions on the
complex projective space, and their integrals against the uniform probability measure are integrals
on `ℂᵈ` against the Fubini–Study probability measure.

## Main definitions and results

* `affineUnitVector z`: the point `(1, z) / √(1 + ‖z‖²)` of the sphere, with its coordinates.
* `fubiniStudyMeasure d`: the measure `d!/πᵈ (1 + ‖z‖²)^(-(d+1)) dz` on `ℂᵈ`.
* `lintegral_uniformSphereMeasure_eq_lintegral_fubiniStudyMeasure`: the change of variables for
  functions on the sphere invariant under the circle.
* `isProbabilityMeasure_fubiniStudyMeasure`: `fubiniStudyMeasure d` is a probability measure.
* `integral_fubiniStudyMeasure`: integrals against it as integrals against the Lebesgue measure.

In Tau Ceti's `TauCeti.Topology.ComplexProjectiveSpace.Charts` (not compiled in the package store)
`affineChart k` is the chart of `ℂℙⁿ`, `affineParam k` its inverse and `affineUnitVector k z` the
unit vector with `1` in place `k`; `affineUnitVector` here is the case `k = 0`, on
`EuclideanSpace ℂ (Fin d)`.

**Provenance.** arXiv 2603.14568, `{Sphere, Sphere/Polar, Defs}.lean` (there `affPoint`
and `fsMeasure`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal

namespace AnalysisToolkit

variable {d : ℕ}

/-- `‖(a, z)‖² = ‖a‖² + ‖z‖²`. -/
private theorem norm_toLp_cons_sq (a : ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    ‖WithLp.toLp 2 (Fin.cons a z.ofLp : Fin (d + 1) → ℂ)‖ ^ 2 = ‖a‖ ^ 2 + ‖z‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

private theorem norm_toLp_cons_one (z : EuclideanSpace ℂ (Fin d)) :
    ‖WithLp.toLp 2 (Fin.cons 1 z.ofLp : Fin (d + 1) → ℂ)‖ = √(1 + ‖z‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (Fin.cons 1 z.ofLp : Fin (d + 1) → ℂ))),
    norm_toLp_cons_sq, norm_one, one_pow]

/-- The point `(1, z) / √(1 + ‖z‖²)` of the unit sphere of `ℂ^{d+1}`: the unit vector with positive
first coordinate on the complex line of `(1, z)`. -/
def affineUnitVector (z : EuclideanSpace ℂ (Fin d)) :
    sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 :=
  ⟨(√(1 + ‖z‖ ^ 2))⁻¹ • WithLp.toLp 2 (Fin.cons 1 z.ofLp : Fin (d + 1) → ℂ), by
    have h0 : 0 < √(1 + ‖z‖ ^ 2) := by positivity
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_toLp_cons_one, norm_inv,
      Real.norm_of_nonneg h0.le, inv_mul_cancel₀ h0.ne']⟩

/-- The vector of `affineUnitVector z` is `(1, z) / √(1 + ‖z‖²)`. -/
theorem coe_affineUnitVector (z : EuclideanSpace ℂ (Fin d)) :
    (affineUnitVector z : EuclideanSpace ℂ (Fin (d + 1))) =
      (√(1 + ‖z‖ ^ 2))⁻¹ • WithLp.toLp 2 (Fin.cons 1 z.ofLp : Fin (d + 1) → ℂ) :=
  rfl

private theorem continuous_toLp_cons {X : Type*} [TopologicalSpace X] {a : X → ℂ}
    {z : X → EuclideanSpace ℂ (Fin d)} (ha : Continuous a) (hz : Continuous z) :
    Continuous fun x ↦ WithLp.toLp 2 (Fin.cons (a x) (z x).ofLp : Fin (d + 1) → ℂ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using ha
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) j).comp hz

/-- The coordinate `0` of `affineUnitVector z` is `1 / √(1 + ‖z‖²)`. -/
@[simp]
theorem affineUnitVector_zero (z : EuclideanSpace ℂ (Fin d)) :
    (affineUnitVector z : EuclideanSpace ℂ (Fin (d + 1))) 0 = ((√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) := by
  simp [coe_affineUnitVector]

/-- The coordinate `i + 1` of `affineUnitVector z` is `z i / √(1 + ‖z‖²)`. -/
@[simp]
theorem affineUnitVector_succ (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (affineUnitVector z : EuclideanSpace ℂ (Fin (d + 1))) i.succ =
      ((√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) * z i := by
  simp [coe_affineUnitVector]

/-- The map `affineUnitVector` is continuous. -/
@[fun_prop]
theorem continuous_affineUnitVector :
    Continuous (affineUnitVector : EuclideanSpace ℂ (Fin d) → _) := by
  have h : ∀ z : EuclideanSpace ℂ (Fin d), √(1 + ‖z‖ ^ 2) ≠ 0 := fun z ↦ by positivity
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) h) ?_) _
  exact continuous_toLp_cons continuous_const continuous_id

/-- The **Fubini–Study measure** of the affine chart: the measure
`d!/πᵈ (1 + ‖z‖²)^(-(d+1)) dz` on `ℂᵈ`, where `dz` is the Lebesgue measure. It is normalized to be
a probability measure; the volume of `ℂℙᵈ` for the Fubini–Study metric of holomorphic sectional
curvature `4` is `πᵈ/d!`. For `d = 0` it is the Dirac mass at the only point. -/
def fubiniStudyMeasure (d : ℕ) : Measure (EuclideanSpace ℂ (Fin d)) :=
  volume.withDensity fun z ↦ ENNReal.ofReal
    (d.factorial / Real.pi ^ d * ((1 + ‖z‖ ^ 2) ^ (d + 1))⁻¹)

/-- Integrals against the Fubini–Study measure as integrals against the Lebesgue measure. -/
theorem integral_fubiniStudyMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℂ (Fin d) → F) :
    ∫ z, g z ∂fubiniStudyMeasure d =
      ∫ z, (d.factorial / Real.pi ^ d * ((1 + ‖z‖ ^ 2) ^ (d + 1))⁻¹) • g z := by
  rw [fubiniStudyMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have := Real.pi_pos
  simp only
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The map `(a, z) ↦ (a, z)` from `ℂ × ℂᵈ` to `ℂ^{d+1}` preserves the Lebesgue measure. -/
private theorem measurePreserving_toLp_cons (d : ℕ) :
    MeasurePreserving (fun p : ℂ × EuclideanSpace ℂ (Fin d) ↦
      WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp : Fin (d + 1) → ℂ)) := by
  have h1 := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin d ↦ ℂ)
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm
  have h3 := (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin (d + 1) ↦ ℂ)).symm
  have h := h3.comp (h2.comp ((MeasurePreserving.id (volume : Measure ℂ)).prod h1))
  convert h using 1
  funext p
  simp only [Function.comp_apply, Prod.map, id_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
    MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- The dilation of `ℂᵈ` by a nonzero complex number `a` multiplies the volume by `|a|^{2d}`. -/
private theorem lintegral_eq_mul_lintegral_complex_smul {a : ℂ} (ha : a ≠ 0)
    {h : EuclideanSpace ℂ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z = ENNReal.ofReal (‖a‖ ^ (2 * d)) * ∫⁻ z, h (a • z) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
    have h := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h
    exact h.symm
  have hr : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  set u : ℂ := (‖a‖ : ℂ)⁻¹ * a with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hr]
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  let U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    ⟨(LinearEquiv.smulOfUnit (R := ℂ) (M := EuclideanSpace ℂ (Fin d))
      (Units.mk0 u hu0)).restrictScalars ℝ, fun z ↦ by
        change ‖u • z‖ = ‖z‖
        rw [norm_smul, hu1, one_mul]⟩
  have hU : ∀ z, a • z = ‖a‖ • U z := fun z ↦ by
    change a • z = ‖a‖ • (u • z)
    rw [← Complex.coe_smul, smul_smul, hu, mul_inv_cancel_left₀ (by exact_mod_cast hr)]
  have h1 : ∫⁻ z, h (a • z) = ∫⁻ z, h (‖a‖ • z) := by
    simp_rw [hU]
    exact U.measurePreserving.lintegral_comp (f := fun z ↦ h (‖a‖ • z)) (by fun_prop)
  have h2 : ∫⁻ z, h (‖a‖ • z) = ENNReal.ofReal (‖a‖ ^ (2 * d))⁻¹ * ∫⁻ z, h z := by
    rw [← lintegral_map hh (measurable_const_smul ‖a‖),
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℂ (Fin d))) hr,
      lintegral_smul_measure, hfin, abs_of_nonneg (by positivity), smul_eq_mul]
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_ne_zero _ hr), ENNReal.ofReal_one, one_mul]

/-- The Gaussian `e^{-π|x|²}` has integral one on `ℂ^{d+1}`. -/
private theorem lintegral_gaussian_eq_one (d : ℕ) :
    ∫⁻ x : EuclideanSpace ℂ (Fin (d + 1)), ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2)) =
      1 := by
  have h : ∫ x : EuclideanSpace ℂ (Fin (d + 1)), Real.exp (-Real.pi * ‖x‖ ^ 2) = 1 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos, div_self Real.pi_ne_zero,
      Real.one_rpow]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero))
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le), h, ENNReal.ofReal_one]

/-- The integral in `a` that gives the density of the Fubini–Study measure. -/
private theorem lintegral_chart_fiber (z : EuclideanSpace ℂ (Fin d)) :
    ∫⁻ a : ℂ, ENNReal.ofReal (‖a‖ ^ (2 * d)) * ENNReal.ofReal (Real.exp
        (-Real.pi * ‖WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ)‖ ^ 2)) =
      ENNReal.ofReal (d.factorial / Real.pi ^ d * ((1 + ‖z‖ ^ 2) ^ (d + 1))⁻¹) := by
  have hb : 0 < Real.pi * (1 + ‖z‖ ^ 2) := mul_pos Real.pi_pos (by positivity)
  have h : ∀ a : ℂ, ENNReal.ofReal (‖a‖ ^ (2 * d)) * ENNReal.ofReal (Real.exp
      (-Real.pi * ‖WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ)‖ ^ 2)) =
      ENNReal.ofReal (‖a‖ ^ (2 * d) * Real.exp (-(Real.pi * (1 + ‖z‖ ^ 2)) * ‖a‖ ^ 2)) := by
    intro a
    rw [← ENNReal.ofReal_mul (by positivity), norm_toLp_cons_sq, norm_smul]
    congr 3
    ring
  have hval := integral_complex_norm_pow_mul_exp_neg_mul_sq d hb
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (by
      rw [hval]
      have := Real.pi_pos
      have : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
      positivity))
    (ae_of_all _ fun a ↦ by positivity), hval]
  congr 1
  have := Real.pi_ne_zero
  rw [mul_pow, pow_succ Real.pi d]
  field_simp

/-- The direction of `(a, a z)` is on the circle through `affineUnitVector z`. -/
private theorem apply_sphereDirection_toLp_cons
    {f : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 → ℝ≥0∞}
    (hinv : ∀ (c : Circle) ζ, f (c • ζ) = f ζ)
    (e : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) {a : ℂ} (ha : a ≠ 0)
    (z : EuclideanSpace ℂ (Fin d)) :
    f (sphereDirection e (WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ))) =
      f (affineUnitVector z) := by
  have hr : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h0 : √(1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  have hsmul : WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ) =
      a • WithLp.toLp 2 (Fin.cons 1 z.ofLp : Fin (d + 1) → ℂ) := by
    rw [← WithLp.toLp_smul]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hne : WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hsmul, norm_smul, norm_toLp_cons_one]
    exact mul_ne_zero hr h0
  have hc : ‖(‖a‖ : ℂ)⁻¹ * a‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hr]
  let c : Circle := ⟨(‖a‖ : ℂ)⁻¹ * a, mem_sphere_zero_iff_norm.2 hc⟩
  rw [← hinv c (affineUnitVector z)]
  congr 1
  apply Subtype.ext
  rw [coe_sphereDirection_of_ne_zero e hne]
  change ‖_‖⁻¹ • _ = ((‖a‖ : ℂ)⁻¹ * a) •
    ((√(1 + ‖z‖ ^ 2))⁻¹ • WithLp.toLp 2 (Fin.cons 1 z.ofLp : Fin (d + 1) → ℂ))
  rw [hsmul, norm_smul, norm_toLp_cons_one, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **The change of variables to the affine chart**: for a function `f` on the unit sphere of
`ℂ^{d+1}` that is invariant under the circle,
`∫ f dσ = ∫ f((1, z) / √(1 + ‖z‖²)) dfubiniStudyMeasure(z)`. -/
theorem lintegral_uniformSphereMeasure_eq_lintegral_fubiniStudyMeasure
    {f : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ (c : Circle) ζ, f (c • ζ) = f ζ) :
    ∫⁻ ζ, f ζ ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1))) =
      ∫⁻ z, f (affineUnitVector z) ∂fubiniStudyMeasure d := by
  let e : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 := affineUnitVector (d := d) 0
  set G : EuclideanSpace ℂ (Fin (d + 1)) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2))
  have hGm : Measurable G := by fun_prop
  set H : EuclideanSpace ℂ (Fin (d + 1)) → ℝ≥0∞ :=
    fun x ↦ f (sphereDirection e x) * G x with hH
  have hHm : Measurable H := (hf.comp (measurable_sphereDirection e)).mul hGm
  -- the integral of `H` in polar coordinates is the integral of `f`
  have h1 : ∫⁻ x, H x =
      ∫⁻ ζ, f ζ ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1))) := by
    have h := lintegral_comp_norm_mul_comp_direction (E := EuclideanSpace ℂ (Fin (d + 1)))
      (g := fun r ↦ ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2))) (by fun_prop)
      (F := fun x ↦ f (sphereDirection e x)) (hf.comp (measurable_sphereDirection e))
    simp only [sphereDirection_coe, lintegral_gaussian_eq_one, one_mul] at h
    rw [← h]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℂ (Fin (d + 1)))] with x hx
    have hd : sphereDirection e (‖x‖⁻¹ • x) = sphereDirection e x := by
      apply Subtype.ext
      rw [coe_sphereDirection_of_ne_zero e hx, coe_sphereDirection_of_ne_zero e
        (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hx)) hx),
        NormedSpace.normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hx))]
    rw [hH, hd, mul_comm]
  have hcons : Measurable fun p : ℂ × EuclideanSpace ℂ (Fin d) ↦
      WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp : Fin (d + 1) → ℂ) :=
    (continuous_toLp_cons continuous_fst continuous_snd).measurable
  -- and in the coordinates `(a, a z)` it is the integral on the chart
  have h2 : ∫⁻ x, H x = ∫⁻ a : ℂ, ∫⁻ z : EuclideanSpace ℂ (Fin d),
      H (WithLp.toLp 2 (Fin.cons a z.ofLp : Fin (d + 1) → ℂ)) := by
    rw [← (measurePreserving_toLp_cons d).lintegral_comp hHm, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℂ × EuclideanSpace ℂ (Fin d) ↦
        H (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp : Fin (d + 1) → ℂ)))
        (hHm.comp hcons).aemeasurable]
  set K : ℂ → EuclideanSpace ℂ (Fin d) → ℝ≥0∞ := fun a z ↦ ENNReal.ofReal (‖a‖ ^ (2 * d)) *
    G (WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ)) with hK
  have hKm : Measurable fun p : ℂ × EuclideanSpace ℂ (Fin d) ↦ K p.1 p.2 := by
    refine Measurable.mul (by fun_prop) (hGm.comp ?_)
    exact (continuous_toLp_cons continuous_fst (continuous_fst.smul continuous_snd)).measurable
  have h3 : ∀ᵐ a : ℂ, ∫⁻ z : EuclideanSpace ℂ (Fin d),
      H (WithLp.toLp 2 (Fin.cons a z.ofLp : Fin (d + 1) → ℂ)) =
      ∫⁻ z, f (affineUnitVector z) * K a z := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with a ha
    have hm : Measurable fun z : EuclideanSpace ℂ (Fin d) ↦
        H (WithLp.toLp 2 (Fin.cons a z.ofLp : Fin (d + 1) → ℂ)) :=
      hHm.comp (continuous_toLp_cons continuous_const continuous_id).measurable
    have hm' : Measurable fun z : EuclideanSpace ℂ (Fin d) ↦
        H (WithLp.toLp 2 (Fin.cons a (a • z).ofLp : Fin (d + 1) → ℂ)) :=
      hm.comp (measurable_const_smul a)
    rw [lintegral_eq_mul_lintegral_complex_smul ha hm, ← lintegral_const_mul _ hm']
    refine lintegral_congr fun z ↦ ?_
    simp only [hH, hK, apply_sphereDirection_toLp_cons hinv e ha]
    ring
  have hfm : Measurable fun z : EuclideanSpace ℂ (Fin d) ↦ f (affineUnitVector z) :=
    hf.comp continuous_affineUnitVector.measurable
  rw [← h1, h2, lintegral_congr_ae h3,
    lintegral_lintegral_swap ((hfm.comp measurable_snd).mul hKm).aemeasurable, fubiniStudyMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfm]
  refine lintegral_congr fun z ↦ ?_
  have hKz : Measurable fun a ↦ K a z := hKm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ hKz, Pi.mul_apply, mul_comm]
  congr 1
  exact lintegral_chart_fiber z

/-- The Fubini–Study measure of `ℂᵈ` is a probability measure. -/
instance isProbabilityMeasure_fubiniStudyMeasure (d : ℕ) :
    IsProbabilityMeasure (fubiniStudyMeasure d) := by
  refine ⟨?_⟩
  have h := lintegral_uniformSphereMeasure_eq_lintegral_fubiniStudyMeasure (d := d)
    (f := fun _ ↦ 1) measurable_const fun _ _ ↦ rfl
  simpa using h.symm

end AnalysisToolkit
