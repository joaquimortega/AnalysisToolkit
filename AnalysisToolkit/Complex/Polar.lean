/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polar coordinates and radial integrals in `ℂ`

Polar coordinates centred at an arbitrary point `c`, written with `circleMap` and
`Real.circleAverage`, and integrals of functions of `‖z - a‖` and `‖z - a‖ ^ 2`.

## Main results

* `lintegral_eq_lintegral_circleMap`, `setLIntegral_ball_eq_lintegral_circleMap`: the lower
  integral over `ℂ` or over a disc as an iterated integral over circles.
* `integral_eq_integral_circleAverage`, `setIntegral_ball_eq_intervalIntegral_circleAverage`:
  `∫ f = ∫ s, 2 π s • circleAverage f c s` over `(0, ∞)`, resp. `(0, r)`.
* `lintegral_comp_norm_sub`, `setLIntegral_ball_comp_norm_sub`:
  `∫⁻ F ‖z - a‖ = 2 π ∫⁻ s F s`.
* `lintegral_comp_norm_sub_sq`, `integral_comp_norm_sub_sq`, `integrable_comp_norm_sub_sq_iff`,
  `map_norm_sub_sq_volume`: the push-forward of Lebesgue measure under `z ↦ ‖z - a‖ ^ 2` is `π`
  times Lebesgue measure on `(0, ∞)`.

For the powers `‖z - a‖ ^ s` (integrals over discs, local integrability, divergence) see
`TauCeti.MeasureTheory.Integral.NormRpow`, and for the Cauchy kernel `(z - a)⁻¹` see
`TauCeti.Analysis.Complex.CauchyKernel`.

**Provenance.** `BerndtssonOrtegaCerda/Calculus/Polar.lean` of MR1340337, with the copies
`Foundations/Polar.lean` of MR1949832 and MR1682065 (same author, Apache-2.0). Proofs shortened with
`TauCeti.MeasureTheory.Integral.PolarCoord` and `TauCeti.lintegral_fun_norm_addHaar`;
`integral_comp_norm_sub_sq` now holds for every function with values in a normed space.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal Real

namespace AnalysisToolkit

/-! ### Integrals over circles -/

/-- Polar coordinates centred at `c`, for the lower integral. -/
theorem lintegral_eq_lintegral_circleMap (c : ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * π), f (circleMap c s θ) := by
  have : Measurable fun p : ℝ × ℝ ↦ f (circleMap c p.1 p.2) :=
    hf.comp (by unfold circleMap; fun_prop)
  rw [← lintegral_add_left_eq_self f c, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  simp_rw [TauCeti.add_polarCoord_symm_eq_circleMap]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hper : Function.Periodic (fun θ ↦ f (circleMap c s θ)) (2 * π) :=
    fun θ ↦ by simp only [periodic_circleMap c s θ]
  -- the angles `(-π, π)` of the polar chart may be replaced by `(0, 2π]`
  have key := (isAddFundamentalDomain_Ioc Real.two_pi_pos (-π)).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos 0)
    (fun θ ↦ f (circleMap c s θ)) hper.map_vadd_zmultiples
  rw [zero_add, show -π + 2 * π = π by ring] at key
  simp only [smul_eq_mul]
  rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc, key]

/-- Polar coordinates on the disc `ball c r`, for the lower integral. -/
theorem setLIntegral_ball_eq_lintegral_circleMap (c : ℂ) (r : ℝ) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z in ball c r, f z = ∫⁻ s in Ioo (0 : ℝ) r,
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * π), f (circleMap c s θ) := by
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_eq_lintegral_circleMap c (hf.indicator measurableSet_ball), ← Iio_inter_Ioi,
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hmem (θ : ℝ) : circleMap c s θ ∈ ball c r ↔ s < r := by
    rw [mem_ball_iff_norm, TauCeti.norm_circleMap_sub_center c hs.le]
  by_cases hsr : s < r
  · simp [indicator_of_mem (show s ∈ Iio r from hsr), indicator_of_mem ((hmem _).2 hsr)]
  · simp [indicator_of_notMem (show s ∉ Iio r from hsr), indicator_of_notMem (mt (hmem _).1 hsr)]

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_circleMap_neg_pi_pi (f : ℂ → E) (c : ℂ) (s : ℝ) :
    ∫ θ in -π..π, f (circleMap c s θ) = (2 * π) • Real.circleAverage f c s := by
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap c s θ)),
    smul_inv_smul₀ Real.two_pi_pos.ne', zero_add, show 2 * π + -π = π by ring]

/-- Polar coordinates centred at `c`: the integral of `f` is the integral over `s > 0` of
`2 π s` times the average of `f` on the circle of radius `s`. -/
theorem integral_eq_integral_circleAverage (c : ℂ) {f : ℂ → E} (hf : Integrable f) :
    ∫ z, f z = ∫ s in Ioi (0 : ℝ), (2 * π * s) • Real.circleAverage f c s := by
  rw [hf.integral_eq_integral_circleMap c]
  simp_rw [integral_circleMap_neg_pi_pi, smul_smul, mul_comm]

/-- Polar coordinates on the disc `ball c r`, with circle averages. -/
theorem setIntegral_ball_eq_intervalIntegral_circleAverage (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    {f : ℂ → E} (hf : IntegrableOn f (ball c r)) :
    ∫ z in ball c r, f z = ∫ s in (0 : ℝ)..r, (2 * π * s) • Real.circleAverage f c s := by
  have hset : {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} = closedBall c r := by
    ext z
    simp [dist_eq_norm]
  have hres := volume.restrict_closedBall_eq_restrict_ball c r
  have h := TauCeti.integral_annulus_eq_integral_circleMap (f := f) (z₀ := c) le_rfl hr
    (by rwa [hset, IntegrableOn, hres])
  rw [hset, hres] at h
  simp_rw [h, integral_circleMap_neg_pi_pi, smul_smul, mul_comm]

end Bochner

/-! ### Functions of `‖z - a‖` -/

/-- The lower integral of a function of the distance to `a`. -/
theorem lintegral_comp_norm_sub (a : ℂ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F ‖z - a‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * F s := by
  rw [lintegral_sub_right_eq_self (fun z ↦ F ‖z‖) a,
    TauCeti.lintegral_fun_norm_addHaar (μ := volume) hF,
    Complex.finrank_real_complex, Complex.volume_ball, ENNReal.ofReal_mul zero_le_two]
  simp [← NNReal.coe_real_pi]

/-- The lower integral of a function of the distance to `a`, over a disc centred at `a`. -/
theorem setLIntegral_ball_comp_norm_sub (a : ℂ) (R : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in ball a R, F ‖z - a‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal s * F s := by
  have h : (ball a R).indicator (fun z ↦ F ‖z - a‖) = fun z ↦ (Iio R).indicator F ‖z - a‖ := by
    ext z
    by_cases hz : ‖z - a‖ < R <;> simp [indicator, dist_eq_norm, hz]
  have h' : (fun s ↦ ENNReal.ofReal s * (Iio R).indicator F s) =
      (Iio R).indicator fun s ↦ ENNReal.ofReal s * F s := by
    ext s
    exact (indicator_mul_right (Iio R) (fun s ↦ ENNReal.ofReal s) F).symm
  rw [← lintegral_indicator measurableSet_ball, h,
    lintegral_comp_norm_sub a (hF.indicator measurableSet_Iio), h',
    setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi]

/-! ### Functions of `‖z - a‖ ^ 2` -/

/-- The lower integral of a function of the squared distance to `a`. -/
theorem lintegral_comp_norm_sub_sq (a : ℂ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F (‖z - a‖ ^ 2) = ENNReal.ofReal π * ∫⁻ t in Ioi (0 : ℝ), F t := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    refine ⟨?_, fun ht ↦ ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt (le_of_lt ht)⟩⟩
    rintro ⟨x, hx : 0 < x, rfl⟩
    exact pow_pos hx 2
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) measurableSet_Ioi
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    ((pow_left_strictMonoOn₀ two_ne_zero).injOn.mono Ioi_subset_Ici_self) F
  rw [himg] at hsub
  rw [lintegral_comp_norm_sub a (F := fun s ↦ F (s ^ 2)) (by fun_prop), hsub,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [abs_of_pos (by positivity), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 2
  ring

/-- The push-forward of Lebesgue measure on `ℂ` under `z ↦ ‖z - a‖ ^ 2` is `π` times Lebesgue
measure on `(0, ∞)`. -/
theorem map_norm_sub_sq_volume (a : ℂ) :
    Measure.map (fun z : ℂ ↦ ‖z - a‖ ^ 2) volume =
      ENNReal.ofReal π • volume.restrict (Ioi (0 : ℝ)) := by
  have hφ : Measurable fun z : ℂ ↦ ‖z - a‖ ^ 2 := by fun_prop
  ext s hs
  have h := lintegral_comp_norm_sub_sq a (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  rw [Measure.map_apply hφ hs, smul_apply, smul_eq_mul, ← h,
    ← lintegral_indicator_one (hφ hs)]
  rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- The integral of a function of the squared distance to `a`. No integrability is assumed: if one
side is not integrable, both integrals are `0`. -/
theorem integral_comp_norm_sub_sq [NormedSpace ℝ E] (a : ℂ) (F : ℝ → E) :
    ∫ z : ℂ, F (‖z - a‖ ^ 2) = π • ∫ t in Ioi (0 : ℝ), F t := by
  rw [integral_sub_right_eq_self (fun z ↦ F (‖z‖ ^ 2)) a,
    TauCeti.integral_fun_norm_complex fun r ↦ F (r ^ 2),
    ← integral_comp_rpow_Ioi F two_ne_zero, mul_comm, mul_smul, ← integral_smul 2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  norm_num [smul_smul]

/-- A function of the squared distance to `a` is integrable on `ℂ` if and only if the function is
integrable on `(0, ∞)`. -/
theorem integrable_comp_norm_sub_sq_iff [NormedSpace ℝ E] (a : ℂ) {F : ℝ → E} :
    Integrable (fun z : ℂ ↦ F (‖z - a‖ ^ 2)) ↔ IntegrableOn F (Ioi 0) := by
  have h₁ : Integrable (fun z : ℂ ↦ F (‖z - a‖ ^ 2)) ↔ Integrable fun z : ℂ ↦ F (‖z‖ ^ 2) :=
    ⟨fun h ↦ by simpa using h.comp_add_right a, fun h ↦ h.comp_sub_right a⟩
  rw [h₁, integrable_fun_norm_addHaar volume (f := fun r ↦ F (r ^ 2)),
    ← integrableOn_Ioi_comp_rpow_iff F two_ne_zero, Complex.finrank_real_complex]
  have h₂ : IntegrableOn (fun x : ℝ ↦ (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • F (x ^ (2 : ℝ))) (Ioi 0) ↔
      IntegrableOn (fun x : ℝ ↦ (2 : ℝ) • x ^ (2 - 1) • F (x ^ 2)) (Ioi 0) :=
    integrableOn_congr_fun (fun x _ ↦ by norm_num [smul_smul]) measurableSet_Ioi
  rw [h₂]
  exact (integrable_smul_iff two_ne_zero _).symm

end AnalysisToolkit
