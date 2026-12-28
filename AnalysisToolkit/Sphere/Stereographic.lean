/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Rotations
public import AnalysisToolkit.Sphere.SphericalCoordinates
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The unit sphere of `ℝ³` and the stereographic projection

The sphere is `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, with the euclidean distance of `ℝ³`,
and `volume.toSphere` is its area measure, of total mass `4π`. The normalized area is
`(ENNReal.ofReal (4 * π))⁻¹ • volume.toSphere`.

## Main definitions

* `sphereOfComplex z = (2 Re z, 2 Im z, |z|² - 1) / (1 + |z|²)`: the inverse of the stereographic
  projection from the north pole `(0, 0, 1)` to the plane through the equator. In terms of
  Mathlib's `stereoInvFunAux` it is evaluated at `2 z` (`coe_sphereOfComplex_eq_stereoInvFunAux`).

## Main results

* `dist_sphereOfComplex`: `‖P - Q‖ = 2 chordalDist z w`.
* `range_sphereOfComplex`: the sphere without the north pole.
* `map_sphereOfComplex_chordalMeasure`: the image of `chordalMeasure` is the normalized area.
* `lintegral_toSphere_height`: Archimedes' theorem.
* `smul_toSphere_closedBall`: the cap of euclidean radius `r ∈ [0, 2]` has normalized
  area `r² / 4`.

For a sphere of radius `1 / (2√π)` (area `1`), multiply `sphereOfComplex` by `1 / (2√π)`: the
euclidean distance of the images is then `chordalDist z w / √π`.

**Provenance.** `BetaEnsembles/Sphere/Stereographic.lean` and `Defs.lean` (`invStereo`) of
MR3831027 (same author, Apache-2.0). Names changed; `range_sphereOfComplex` and the comparison with
Mathlib are new.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace AnalysisToolkit

/-- The unit sphere of `ℝ³` (local notation). -/
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The inverse of the stereographic projection from the north pole, as a map of the plane into the
unit sphere of `ℝ³`: `z ↦ (2 Re z, 2 Im z, |z|² - 1) / (1 + |z|²)`. -/
def sphereOfComplex (z : ℂ) : Sphere2 :=
  ⟨!₂[2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], by
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    field_simp
    rw [h2]
    ring⟩

/-- The inverse of the stereographic projection is continuous. -/
theorem continuous_sphereOfComplex : Continuous sphereOfComplex := by
  have h : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  all_goals
    exact Continuous.div (by fun_prop) (by fun_prop) h

/-- The euclidean distance of two images is twice the chordal distance of the points. -/
theorem dist_sphereOfComplex (z w : ℂ) :
    dist (sphereOfComplex z) (sphereOfComplex w) = 2 * chordalDist z w := by
  have h : ∀ z : ℂ, 0 < 1 + ‖z‖ ^ 2 := fun z ↦ by positivity
  have h2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two (chordalDist_nonneg _ _))).1 ?_
  rw [chordalDist, Subtype.dist_eq, EuclideanSpace.dist_sq_eq, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (h z).le, Real.sq_sqrt (h w).le]
  have hzw : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := h2 z ▸ (h z).ne'
  have hww : 1 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := h2 w ▸ (h w).ne'
  simp only [sphereOfComplex, Fin.sum_univ_three, Matrix.cons_val, Real.dist_eq, sq_abs, h2,
    Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- The inverse of the stereographic projection is injective. -/
theorem injective_sphereOfComplex : Function.Injective sphereOfComplex := by
  intro z w h
  have h1 := dist_sphereOfComplex z w
  rw [h, dist_self] at h1
  exact chordalDist_eq_zero_iff.1 (by linarith)

/-- The relation with the stereographic projection of Mathlib, which is scaled by `2`. -/
theorem coe_sphereOfComplex_eq_stereoInvFunAux (z : ℂ) :
    (sphereOfComplex z : EuclideanSpace ℝ (Fin 3)) =
      stereoInvFunAux (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[2 * z.re, 2 * z.im, 0] := by
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : ‖(!₂[2 * z.re, 2 * z.im, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h2]
    simp only [Matrix.cons_val]
    ring
  have h0 : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := by positivity
  have : (z.re ^ 2 + z.im ^ 2) * 4 + 4 ≠ 0 := by positivity
  rw [stereoInvFunAux_apply, hn, h2]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [sphereOfComplex, h2] <;> field_simp <;> ring

/-- The coordinates of a point of the sphere satisfy its equation. -/
private lemma sum_sq_coord (P : Sphere2) :
    (P : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (P : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq (P : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, one_pow] at this
  exact this.symm

/-- The points of the form `sphereOfComplex z` are those of the sphere other than the north
pole. -/
theorem range_sphereOfComplex :
    range sphereOfComplex = {P : Sphere2 | (P : EuclideanSpace ℝ (Fin 3)) ≠ !₂[0, 0, 1]} := by
  ext P
  have hs := sum_sq_coord P
  constructor
  · rintro ⟨z, rfl⟩ h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [sphereOfComplex, Matrix.cons_val] at h3
    rw [div_eq_one_iff_eq (by positivity)] at h3
    linarith
  · intro hP
    have h2 : (P : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h2 ↦ by
      refine hP (PiLp.ext fun i ↦ ?_)
      have h0 : (P : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (P : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 :=
        by
        rw [h2] at hs; linarith
      obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
    have h3 : 1 - (P : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := sub_ne_zero.2 h2.symm
    set z : ℂ := ⟨(P : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (P : EuclideanSpace ℝ (Fin 3)) 2),
      (P : EuclideanSpace ℝ (Fin 3)) 1 / (1 - (P : EuclideanSpace ℝ (Fin 3)) 2)⟩ with hz
    have hn : ‖z‖ ^ 2 = (1 + (P : EuclideanSpace ℝ (Fin 3)) 2) /
        (1 - (P : EuclideanSpace ℝ (Fin 3)) 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz]
      field_simp
      linear_combination hs
    have : 1 + (1 + (P : EuclideanSpace ℝ (Fin 3)) 2) / (1 - (P : EuclideanSpace ℝ (Fin 3)) 2) =
        2 / (1 - (P : EuclideanSpace ℝ (Fin 3)) 2) := by
      field_simp
      ring
    refine ⟨z, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    fin_cases i
    -- coordinate `0` of `sphereOfComplex z`, by its definition
    · change 2 * z.re / (1 + ‖z‖ ^ 2) = (P : EuclideanSpace ℝ (Fin 3)) 0
      rw [hn, this, hz]
      field_simp
    · change 2 * z.im / (1 + ‖z‖ ^ 2) = (P : EuclideanSpace ℝ (Fin 3)) 1 -- coordinate `1`
      rw [hn, this, hz]
      field_simp
    · change (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = (P : EuclideanSpace ℝ (Fin 3)) 2 -- coordinate `2`
      rw [hn, this]
      field_simp
      ring

/-! ## Area and stereographic projection -/

/-- The area of the unit sphere is `4π`. -/
theorem toSphere_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- The normalized area in spherical coordinates. -/
private theorem lintegral_smul_toSphere {g : Sphere2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ P, g P ∂((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin
      3))).toSphere) = (ENNReal.ofReal (4 * Real.pi))⁻¹ *
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
        g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  rw [lintegral_smul_measure, lintegral_toSphere_sphPt hg, smul_eq_mul]

/-- The change of variables `h = cos θ`. -/
private theorem lintegral_sin_comp_cos (G : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 Real.pi, G (Real.cos θ) * ENNReal.ofReal (Real.sin θ) =
      ∫⁻ h in Ioo (-1) 1, G h := by
  have himg : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
    ext h
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := Real.sin_pos_of_mem_Ioo hθ
      have h2 := Real.sin_sq_add_cos_sq θ
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hh
      refine ⟨Real.arccos h, ⟨Real.arccos_pos.2 hh.2, Real.arccos_lt_pi.2 hh.1⟩, ?_⟩
      exact Real.cos_arccos hh.1.le hh.2.le
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_mem_Ioo hθ), mul_comm]

/-- Archimedes: the height of a uniform point is uniformly distributed on `[-1, 1]`. -/
private theorem lintegral_smul_toSphere_height {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ P, G ((P : EuclideanSpace ℝ (Fin 3)) 2) ∂((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume :
      Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      2⁻¹ * ∫⁻ h in Ioo (-1) 1, G h := by
  have hm : Measurable fun P : Sphere2 ↦ G ((P : EuclideanSpace ℝ (Fin 3)) 2) :=
    hG.comp (by fun_prop)
  have h : ∀ φ θ : ℝ, (sphPt φ θ : EuclideanSpace ℝ (Fin 3)) 2 = Real.cos θ := fun _ _ ↦ by
    simp [sphPt]
  rw [lintegral_smul_toSphere hm]
  simp only [h, lintegral_sin_comp_cos, setLIntegral_const, Real.volume_Ioo]
  rw [mul_comm (∫⁻ h in Ioo (-1) 1, G h), ← mul_assoc]
  congr 1
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    mul_one]

/-- **Archimedes' theorem**: the image of the area of the sphere by the third coordinate is `2π`
times the length on `(-1, 1)`. -/
theorem lintegral_toSphere_height {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ P, G ((P : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ h in Ioo (-1) 1, G h := by
  have h := lintegral_smul_toSphere_height hG
  rw [lintegral_smul_measure, smul_eq_mul] at h
  have h4 : ENNReal.ofReal (4 * Real.pi) = ENNReal.ofReal (2 * Real.pi) * 2 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h0 : ENNReal.ofReal (4 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc _ = ENNReal.ofReal (4 * Real.pi) * ((ENNReal.ofReal (4 * Real.pi))⁻¹ *
        ∫⁻ P, G ((P : EuclideanSpace ℝ (Fin 3)) 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by
        rw [h, h4, mul_assoc, ← mul_assoc 2, ENNReal.mul_inv_cancel two_ne_zero
          ENNReal.ofNat_ne_top, one_mul]

/-- `sin (θ / 2) > 0` for `0 < θ < π`. -/
private theorem sin_half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩

/-- `cos (θ / 2) > 0` for `0 < θ < π`. -/
private theorem cos_half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

/-- `1 + cot² = 1 / sin²`. -/
private theorem one_add_cot_sq {t : ℝ} (ht : 0 < Real.sin t) :
    1 + (Real.cos t / Real.sin t) ^ 2 = 1 / Real.sin t ^ 2 := by
  field_simp
  exact Real.sin_sq_add_cos_sq _

/-- The sine as a function of the half angle. -/
private theorem sin_eq_two_mul_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]

/-- The function `r = cot (θ / 2)` maps `(0, π)` onto `(0, ∞)`. -/
private theorem image_cot_half :
    (fun θ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) '' Ioo 0 Real.pi = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact div_pos (cos_half_pos hθ) (sin_half_pos hθ)
  · intro (hr : 0 < r)
    refine ⟨2 * Real.arctan r⁻¹, ⟨?_, ?_⟩, ?_⟩
    · have := Real.arctan_pos.2 (inv_pos.2 hr)
      positivity
    · have := Real.arctan_lt_pi_div_two r⁻¹
      linarith
    · have h : (2 : ℝ) * Real.arctan r⁻¹ / 2 = Real.arctan r⁻¹ := by ring
      have := Real.cos_arctan_pos r⁻¹
      have ht := Real.tan_arctan r⁻¹
      rw [Real.tan_eq_sin_div_cos] at ht
      simp only [h]
      rw [← inv_div, ht, inv_inv]

/-- The derivative of `cot (θ / 2)`. -/
private theorem hasDerivAt_cot_half {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    HasDerivAt (fun θ ↦ Real.cos (θ / 2) / Real.sin (θ / 2))
      (-(1 / (2 * Real.sin (θ / 2) ^ 2))) θ := by
  have h2 : HasDerivAt (fun θ : ℝ ↦ θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  refine (h2.cos.div h2.sin hθ).congr_deriv ?_
  field_simp
  linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq (θ / 2)

/-- The function `cot (θ / 2)` is injective on `(0, π)`. -/
private theorem injOn_cot_half :
    InjOn (fun θ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) (Ioo 0 Real.pi) := by
  refine StrictAntiOn.injOn (strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_)
  · exact fun θ hθ ↦ (hasDerivAt_cot_half (sin_half_pos hθ).ne').continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    have := sin_half_pos hθ
    rw [(hasDerivAt_cot_half this.ne').deriv, neg_lt_zero]
    positivity

/-- The stereographic coordinate of the point with spherical coordinates `(θ, φ)` is
`cot (θ / 2) e^{iφ}`. -/
private theorem sphereOfComplex_polar (φ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    sphereOfComplex (Complex.polarCoord.symm (Real.cos (θ / 2) / Real.sin (θ / 2), φ)) =
      sphPt φ θ := by
  have hs := sin_half_pos hθ
  have hc := cos_half_pos hθ
  have hn : ‖Complex.polarCoord.symm (Real.cos (θ / 2) / Real.sin (θ / 2), φ)‖ ^ 2 =
      (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.norm_polarCoord_symm, sq_abs]
  have h1 := one_add_cot_sq hs
  have hsin := sin_eq_two_mul_half θ
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ θ two_ne_zero]
  have hre : ∀ R : ℝ, (Complex.polarCoord.symm (R, φ)).re = R * Real.cos φ := fun R ↦ by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : ∀ R : ℝ, (Complex.polarCoord.symm (R, φ)).im = R * Real.sin φ := fun R ↦ by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  -- coordinate `0` of `sphereOfComplex`, by its definition
  · change 2 * (Complex.polarCoord.symm _).re / (1 + ‖Complex.polarCoord.symm _‖ ^ 2) =
      Real.sin θ * Real.cos φ
    rw [hn, h1, hre, hsin]
    field_simp
  -- coordinate `1`
  · change 2 * (Complex.polarCoord.symm _).im / (1 + ‖Complex.polarCoord.symm _‖ ^ 2) =
      Real.sin θ * Real.sin φ
    rw [hn, h1, him, hsin]
    field_simp
  -- coordinate `2`
  · change (‖Complex.polarCoord.symm _‖ ^ 2 - 1) / (1 + ‖Complex.polarCoord.symm _‖ ^ 2) =
      Real.cos θ
    rw [hn, h1, hcos]
    field_simp

/-- The change of variables `r = cot (θ / 2)` on a ray. -/
private theorem lintegral_radial {g : Sphere2 → ℝ≥0∞} (φ : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        (ENNReal.ofReal (1 / (Real.pi * (1 + r ^ 2) ^ 2)) *
          g (sphereOfComplex (Complex.polarCoord.symm (r, φ)))) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioo 0 Real.pi, g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  rw [← image_cot_half, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ hθ ↦ (hasDerivAt_cot_half (sin_half_pos hθ).ne').hasDerivWithinAt) injOn_cot_half,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 (by positivity)).ne')]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have h := sin_half_pos hθ
  have hc := cos_half_pos hθ
  have key : |(-(1 / (2 * Real.sin (θ / 2) ^ 2)))| *
      (Real.cos (θ / 2) / Real.sin (θ / 2)) *
      (1 / (Real.pi * (1 + (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) ^ 2)) =
      (4 * Real.pi)⁻¹ * Real.sin θ := by
    rw [abs_neg, abs_of_pos (by positivity), one_add_cot_sq h, sin_eq_two_mul_half θ]
    field_simp
    ring
  simp only [sphereOfComplex_polar φ hθ]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), mul_comm (g _), ← mul_assoc
    (ENNReal.ofReal (4 * Real.pi)⁻¹), ← ENNReal.ofReal_mul (by positivity), ← key,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
  ring

/-- The image of `chordalMeasure` by the inverse of the stereographic projection is the normalized
area of the sphere. -/
theorem map_sphereOfComplex_chordalMeasure :
    chordalMeasure.map sphereOfComplex =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
    fun_prop
  have hgi : Measurable fun z ↦ g (sphereOfComplex z) :=
    hg.comp continuous_sphereOfComplex.measurable
  have hF : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
      (ENNReal.ofReal (1 / (Real.pi * (1 + p.1 ^ 2) ^ 2)) *
        g (sphereOfComplex (Complex.polarCoord.symm p))) :=
    measurable_fst.ennreal_ofReal.mul ((Measurable.ennreal_ofReal (by fun_prop)).mul
      (hgi.comp (Complex.measurableEquivRealProd.symm.measurable.comp
        continuous_polarCoord_symm.measurable)))
  rw [lintegral_map hg continuous_sphereOfComplex.measurable, chordalMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm hgi, ← Complex.lintegral_comp_polarCoord_symm,
    lintegral_smul_toSphere hg, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 (by positivity)).ne')]
  simp only [Pi.mul_apply, smul_eq_mul, Complex.norm_polarCoord_symm, sq_abs]
  rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod_symm _ hF.aemeasurable]
  exact lintegral_congr fun φ ↦ lintegral_radial φ

/-- The points of the sphere within euclidean distance `r ∈ [0, 2]` of `Q` have normalized area
`r² / 4`. -/
theorem smul_toSphere_closedBall (Q : Sphere2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2) :
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      (closedBall Q r) = ENNReal.ofReal (r ^ 2 / 4) := by
  let S : Sphere2 := ⟨!₂[0, 0, -1], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
  set U := (ℝ ∙ ((S : EuclideanSpace ℝ (Fin 3)) - Q))ᗮ.reflection
  have hUS : U S = Q := Submodule.reflection_sub (by simp)
  set f : Sphere2 → Sphere2 := Subtype.map U fun x hx ↦ by simpa using hx
  have hfi : Isometry f := Isometry.of_dist_eq fun P Q ↦ U.dist_map P.val Q.val
  have hfS : f S = Q := Subtype.ext hUS
  have hpre : f ⁻¹' closedBall Q r = closedBall S r := by
    rw [← hfS, hfi.preimage_closedBall]
  have hmap : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).map f =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [U.map_toSphere, U.measurePreserving.map_eq]
  have hball : closedBall S r =
      (fun P : Sphere2 ↦ (P : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' Iic (r ^ 2 / 2 - 1) := by
    ext P
    have hd : dist P S ^ 2 = 2 + 2 * (P : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [S, Real.dist_eq, sq_abs, Matrix.cons_val]
      linear_combination sum_sq_coord P
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg h0, hd, mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have hm : Measurable fun P : Sphere2 ↦ (P : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  conv_lhs => rw [← hmap, ← Measure.map_smul _ hfi.continuous.aemeasurable]
  rw [Measure.map_apply hfi.continuous.measurable measurableSet_closedBall, hpre,
      hball, ← lintegral_indicator_one (hm measurableSet_Iic)]
  have h2 : ∀ P : Sphere2, ((fun P : Sphere2 ↦ (P : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
      Iic (r ^ 2 / 2 - 1)).indicator (1 : Sphere2 → ℝ≥0∞) P =
      (Iic (r ^ 2 / 2 - 1)).indicator 1 ((P : EuclideanSpace ℝ (Fin 3)) 2) := fun _ ↦ rfl
  have hc : r ^ 2 / 2 - 1 ≤ 1 := by nlinarith
  simp only [h2]
  rw [lintegral_smul_toSphere_height (measurable_one.indicator measurableSet_Iic),
    lintegral_indicator_one measurableSet_Iic, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, min_eq_right hc,
    Real.volume_Ioc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end AnalysisToolkit
