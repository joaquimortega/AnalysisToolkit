/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Defs
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import AnalysisToolkit.Sphere.Euclidean.Caps
import AnalysisToolkit.Sphere.Euclidean.Geodesic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Integrals of zonal functions on the sphere `𝕊^d`

A function on `𝕊^d` is *zonal* with pole `v` if it depends only on `⟨u, v⟩`, or equivalently on the
geodesic distance `geoDist v u`. Its integral against `normSphereMeasure d` is a one dimensional
integral: for `d ≥ 1` the image of the measure under `u ↦ ⟨u, v⟩` has density
`(ω_{d-1} / ω_d) (1 - t²)^{d/2-1}` on `(-1, 1)`, where `ω_d` is the area of `𝕊^d`.

## Main definitions

* `sphereArea d = 2 π^{(d+1)/2} / Γ((d+1)/2)`: the area of the unit sphere of `ℝ^{d+1}`.

## Main results

* `sphereArea_eq_roundSphereVolume`: it is Tau Ceti's `TauCeti.roundSphereVolume d`.
* `sphereMeasure_univ`, `sphereArea_pos`, `sphereArea_div`: the area of `𝕊^d` is `sphereArea d`,
  it is positive, and `ω_{d-1} / ω_d = Γ((d+1)/2) / (√π Γ(d/2))`.
* `map_inner_normSphereMeasure`: the law of `⟨u, v⟩`.
* `lintegral_normSphereMeasure_comp_inner`, `integral_normSphereMeasure_comp_inner`,
  `integrable_normSphereMeasure_comp_inner_iff`: zonal functions of `⟨u, v⟩`.
* `lintegral_geoDist`, `integral_geoDist`, `integrable_geoDist_iff`: zonal functions of the geodesic
  distance, with the weight
  `sin^{d-1} θ`.
* `lintegral_prod_normSphereMeasure_comp_inner`, `integral_prod_normSphereMeasure_comp_inner`,
  `integrable_prod_normSphereMeasure_comp_inner_iff`: kernels `g(⟨x, y⟩)` on `𝕊^d × 𝕊^d`.

The law of `⟨u, v⟩` is Tau Ceti's `TauCeti.Probability.map_inner_uniformSphereMeasure`, a symmetric
Beta law, after the change of variables `t = 2x - 1` and the duplication formula. The area is Tau
Ceti's `toSphere_volume_apply_univ`.

**Provenance.** `HarmonicEnsemble/Zonal.lean` of MR3550366 (same author, Apache-2.0). The integrals
of real functions now take values in any normed space, with weaker measurability hypotheses.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace AnalysisToolkit

variable {d : ℕ}

/-! ### The area of the sphere -/

/-- The area `ω_d = 2 π^{(d+1)/2} / Γ((d+1)/2)` of the unit sphere `𝕊^d` of `ℝ^{d+1}`; it is the
total mass of `sphereMeasure d`. In particular `ω_0 = 2`, `ω_1 = 2π` and `ω_2 = 4π`. It is Tau
Ceti's `TauCeti.roundSphereVolume d` (`sphereArea_eq_roundSphereVolume`), which is defined there as
a Hausdorff measure. -/
def sphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)

/-- `sphereArea d` is the area `TauCeti.roundSphereVolume d` of Tau Ceti. -/
theorem sphereArea_eq_roundSphereVolume (d : ℕ) : sphereArea d = TauCeti.roundSphereVolume d :=
  (TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma d).symm

/-- The area of the sphere is positive. -/
theorem sphereArea_pos (d : ℕ) : 0 < sphereArea d := by
  have : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold sphereArea
  positivity

/-- The total mass of the surface measure of `𝕊^d` is `sphereArea d`. -/
theorem sphereMeasure_univ (d : ℕ) : sphereMeasure d univ = ENNReal.ofReal (sphereArea d) := by
  rw [sphereMeasure, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, sphereArea]
  push_cast
  rfl

/-- The total mass of the surface measure of `𝕊^d` is `sphereArea d`, as a real number. -/
theorem sphereMeasure_real_univ (d : ℕ) : (sphereMeasure d).real univ = sphereArea d := by
  rw [measureReal_def, sphereMeasure_univ, ENNReal.toReal_ofReal (sphereArea_pos d).le]

/-- `ω_{d-1} / ω_d = Γ((d+1)/2) / (√π Γ(d/2))` for `d ≥ 1`. -/
theorem sphereArea_div (hd : 1 ≤ d) : sphereArea (d - 1) / sphereArea d =
    Real.Gamma (((d : ℝ) + 1) / 2) / (√Real.pi * Real.Gamma ((d : ℝ) / 2)) := by
  have h1 : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub hd]
    ring
  have : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                              positivity)
  have h2 : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [sphereArea, sphereArea, h1, h2]
  field_simp

/-- The constant of the law of `⟨u, v⟩` as the constant of the symmetric Beta density. -/
private theorem two_mul_four_rpow_mul_sphereArea_div (hd : 1 ≤ d) :
    2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * (sphereArea (d - 1) / sphereArea d) =
      1 / ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) := by
  have hd' : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have h4 : 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1) = 2 ^ ((d : ℝ) - 1) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    nth_rewrite 1 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hdup := Real.Gamma_mul_Gamma_add_half ((d : ℝ) / 2)
  rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring,
    show 2 * ((d : ℝ) / 2) = d by ring, show 1 - (d : ℝ) = -((d : ℝ) - 1) by ring,
    Real.rpow_neg two_pos.le] at hdup
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd'
  have : 0 < Real.Gamma (d : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hd)
  have : 0 < (2 : ℝ) ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos two_pos _
  have : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hG1 : Real.Gamma (((d : ℝ) + 1) / 2) =
      Real.Gamma d * (2 ^ ((d : ℝ) - 1))⁻¹ * √Real.pi / Real.Gamma ((d : ℝ) / 2) := by
    rw [eq_div_iff hG.ne', mul_comm]
    exact hdup
  rw [h4, sphereArea_div hd, hG1, ProbabilityTheory.beta,
    show (d : ℝ) / 2 + (d : ℝ) / 2 = d by ring]
  field_simp

/-- The image of the symmetric Beta law under `x ↦ 2x - 1`, tested on a function. -/
private theorem lintegral_betaMeasure_affine (hd : 1 ≤ d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (-1 + 2 * x) ∂ProbabilityTheory.betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2) =
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        (ENNReal.ofReal ((1 - t) ^ ((d : ℝ) / 2 - 1) * (1 + t) ^ ((d : ℝ) / 2 - 1)) * f t) := by
  have himg : (fun x : ℝ ↦ -1 + 2 * x) '' Ioo 0 1 = Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro ht
      exact ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ -1 + 2 * x) 2 (Ioo 0 1) x := fun x _ ↦ by
    simpa using (((hasDerivAt_id x).const_mul 2).const_add (-1)).hasDerivWithinAt
  have hpdf : ∀ x, ProbabilityTheory.betaPDF ((d : ℝ) / 2) ((d : ℝ) / 2) x =
      (Ioo (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal
        (1 / ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) *
          x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ ((d : ℝ) / 2 - 1))) x := fun x ↦ by
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h, ProbabilityTheory.betaPDF_eq, ite_eq_left (show 0 < x ∧ x < 1 from h)]
    · rw [indicator_of_notMem h, ProbabilityTheory.betaPDF_eq,
        ite_eq_right (show ¬(0 < x ∧ x < 1) from h), ENNReal.ofReal_zero]
  have hm : Measurable (ProbabilityTheory.betaPDF ((d : ℝ) / 2) ((d : ℝ) / 2)) :=
    (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
  rw [ProbabilityTheory.betaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop),
    ← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
      (fun x _ y _ h ↦ by simpa using h),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, hpdf]
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  swap
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [indicator_of_mem h, indicator_of_mem h]
  have hx : 0 ≤ x := h.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [h.2]
  have hw : (1 - (-1 + 2 * x)) ^ ((d : ℝ) / 2 - 1) * (1 + (-1 + 2 * x)) ^ ((d : ℝ) / 2 - 1) =
      4 ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ ((d : ℝ) / 2 - 1) := by
    rw [show 1 - (-1 + 2 * x) = 2 * (1 - x) by ring, show 1 + (-1 + 2 * x) = 2 * x by ring,
      Real.mul_rpow two_pos.le hx1, Real.mul_rpow two_pos.le hx,
      show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow two_pos.le two_pos.le]
    ring
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [← two_mul_four_rpow_mul_sphereArea_div hd, hw, abs_two, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-! ### The law of `⟨u, v⟩` -/

/-- **The law of `⟨u, v⟩`**: for `d ≥ 1` and `v ∈ 𝕊^d`, the image of the normalized surface measure
under `u ↦ ⟨u, v⟩` is `ω_{d-1} / ω_d` times the Jacobi measure with parameters
`(d/2 - 1, d/2 - 1)`, of density `(1 - t²)^{d/2-1}` on `(-1, 1)`. -/
theorem map_inner_normSphereMeasure (hd : 1 ≤ d) (v : Sph d) :
    (normSphereMeasure d).map
        (fun u : Sph d ↦ inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) •
        Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  have hlaw := TauCeti.Probability.map_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin (d + 1))) (by omega) v
  have hmu : normSphereMeasure d =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def]
    rfl
  have hfun : (fun u : Sph d ↦ inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) =
      fun u : Sph d ↦ inner ℝ (v : EuclideanSpace ℝ (Fin (d + 1))) u :=
    funext fun u ↦ real_inner_comm _ _
  rw [hmu, hfun, hlaw, hrank]
  have hdim : (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) / 2 := by push_cast; ring
  simp only [hdim, norm_eq_of_mem_sphere v, one_mul]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (by fun_prop), lintegral_betaMeasure_affine hd hf,
    lintegral_smul_measure, Polynomial.jacobiMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, smul_eq_mul,
    lintegral_const_mul _ (by fun_prop)]
  rfl

/-- The function `u ↦ ⟨u, v⟩` on the sphere is measurable. -/
private theorem measurable_inner_sphere (v : Sph d) :
    Measurable fun u : Sph d ↦ inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v := by
  fun_prop

/-- The integral of a zonal function with values in `[0, ∞]`:
`∫ g(⟨u, v⟩) = (ω_{d-1} / ω_d) ∫_{-1}^1 g(t) (1 - t²)^{d/2-1} dt`. -/
theorem lintegral_normSphereMeasure_comp_inner (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ u : Sph d, g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ t in Ioo (-1 : ℝ) 1, g t * ENNReal.ofReal ((1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) := by
  rw [← lintegral_map hg (measurable_inner_sphere v), map_inner_normSphereMeasure hd v,
    lintegral_smul_measure, smul_eq_mul, Polynomial.jacobiMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [Pi.mul_apply, mul_comm, ← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

section Bochner

variable {F : Type*} [NormedAddCommGroup F]

/-- The integral of a zonal function:
`∫ g(⟨u, v⟩) = (ω_{d-1} / ω_d) ∫_{-1}^1 (1 - t²)^{d/2-1} g(t) dt`. -/
theorem integral_normSphereMeasure_comp_inner [NormedSpace ℝ F] (hd : 1 ≤ d) (v : Sph d) {g : ℝ → F}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1) 1))) :
    ∫ u : Sph d, g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) ∂normSphereMeasure d =
      (sphereArea (d - 1) / sphereArea d) •
        ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) • g t := by
  have hm := measurable_inner_sphere v
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  have hg' : AEStronglyMeasurable g ((normSphereMeasure d).map
      (fun u : Sph d ↦ inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v)) := by
    rw [map_inner_normSphereMeasure hd v, Polynomial.jacobiMeasure_def]
    exact (hg.mono_ac (withDensity_absolutelyContinuous _ _)).smul_measure _
  rw [← integral_map hm.aemeasurable hg', map_inner_normSphereMeasure hd v,
    integral_smul_measure, ENNReal.toReal_ofReal hk, Polynomial.integral_jacobiMeasure]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  simp only [← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

/-- A zonal function `g(⟨u, v⟩)` is integrable if and only if `(1 - t²)^{d/2-1} g(t)` is integrable
on `(-1, 1)`. -/
theorem integrable_normSphereMeasure_comp_inner_iff [NormedSpace ℝ F] (hd : 1 ≤ d) (v : Sph d)
    {g : ℝ → F}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1) 1))) :
    Integrable (fun u : Sph d ↦ g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v))
        (normSphereMeasure d) ↔
      IntegrableOn (fun t ↦ (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) • g t) (Ioo (-1) 1) := by
  have hm := measurable_inner_sphere v
  have hk : 0 < sphereArea (d - 1) / sphereArea d :=
    div_pos (sphereArea_pos _) (sphereArea_pos _)
  have hg' : AEStronglyMeasurable g ((normSphereMeasure d).map
      (fun u : Sph d ↦ inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v)) := by
    rw [map_inner_normSphereMeasure hd v, Polynomial.jacobiMeasure_def]
    exact (hg.mono_ac (withDensity_absolutelyContinuous _ _)).smul_measure _
  -- the integrand is a composition, as `integrable_map_measure` needs it
  change Integrable (g ∘ fun u : Sph d ↦ inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v)
    (normSphereMeasure d) ↔ _
  rw [← integrable_map_measure hg' hm.aemeasurable, map_inner_normSphereMeasure hd v,
    integrable_smul_measure (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top,
    Polynomial.integrable_jacobiMeasure_iff]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  simp only [← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

end Bochner

/-! ### Functions of the geodesic distance -/

/-- The image of `(0, π)` under the change of variables `t = cos θ`. -/
private theorem image_cos_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 :=
  Real.cosPartialHomeomorph.image_source_eq_target

/-- The weight `(1 - t²)^{d/2-1} dt` in the variable `θ`. -/
private theorem sin_mul_weight_cos (hd : 1 ≤ d) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    |-Real.sin θ| * (1 - Real.cos θ ^ 2) ^ ((d : ℝ) / 2 - 1) = Real.sin θ ^ (d - 1) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [abs_neg, abs_of_pos hs, ← Real.sin_sq, ← Real.rpow_natCast_mul hs.le,
    ← Real.rpow_natCast (Real.sin θ) (d - 1), Nat.cast_sub hd]
  nth_rewrite 1 [← Real.rpow_one (Real.sin θ)]
  rw [← Real.rpow_add hs]
  congr 1
  push_cast
  ring

/-- The integral of a function of the geodesic distance to `z`, with values in `[0, ∞]`:
`∫ f(d(z, x)) = (ω_{d-1} / ω_d) ∫_0^π f(θ) sin^{d-1} θ dθ`. -/
theorem lintegral_geoDist (hd : 1 ≤ d) (z : Sph d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (geoDist z x) ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ θ in Ioo 0 Real.pi, f θ * ENNReal.ofReal (Real.sin θ ^ (d - 1)) := by
  have h : ∀ x : Sph d, geoDist z x =
      Real.arccos (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) z) := fun x ↦ geoDist_comm z x
  simp only [h]
  rw [lintegral_normSphereMeasure_comp_inner hd z (g := fun t ↦ f (Real.arccos t))
    (hf.comp Real.continuous_arccos.measurable), ← image_cos_Ioo,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [Real.arccos_cos hθ.1.le hθ.2.le, mul_left_comm, ← ENNReal.ofReal_mul (abs_nonneg _),
    sin_mul_weight_cos hd hθ]

/-- A function that is strongly measurable for the angles in `(0, π)`, composed with `arccos`. -/
private theorem aestronglyMeasurable_comp_arccos {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi))) :
    AEStronglyMeasurable (fun t ↦ f (Real.arccos t)) (volume.restrict (Ioo (-1) 1)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨fun t ↦ g (Real.arccos t), hg.comp_measurable Real.continuous_arccos.measurable, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hfg ⊢
  have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := Real.cos) Real.differentiable_cos.differentiableOn hfg
  refine measure_mono_null (fun t ht ↦ ?_) h0
  simp only [mem_ofPred_eq, Classical.not_imp] at ht ⊢
  exact ⟨Real.arccos t, ⟨⟨Real.arccos_pos.2 ht.1.2, Real.arccos_lt_pi.2 ht.1.1⟩, ht.2⟩,
    Real.cos_arccos ht.1.1.le ht.1.2.le⟩

/-- The integral of a function of the geodesic distance to `z`:
`∫ f(d(z, x)) = (ω_{d-1} / ω_d) ∫_0^π sin^{d-1} θ f(θ) dθ`. -/
theorem integral_geoDist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hd : 1 ≤ d)
    (z : Sph d) {f : ℝ → F} (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi))) :
    ∫ x, f (geoDist z x) ∂normSphereMeasure d = (sphereArea (d - 1) / sphereArea d) •
      ∫ θ in Ioo 0 Real.pi, Real.sin θ ^ (d - 1) • f θ := by
  have h : ∀ x : Sph d, geoDist z x =
      Real.arccos (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) z) := fun x ↦ geoDist_comm z x
  simp only [h]
  rw [integral_normSphereMeasure_comp_inner hd z (g := fun t ↦ f (Real.arccos t))
    (aestronglyMeasurable_comp_arccos hf), ← image_cos_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  simp only [Real.arccos_cos hθ.1.le hθ.2.le, smul_smul, sin_mul_weight_cos hd hθ]

/-- A function of the geodesic distance to `z` is integrable if and only if `sin^{d-1} θ f(θ)` is
integrable on `(0, π)`. -/
theorem integrable_geoDist_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hd : 1 ≤ d)
    (z : Sph d) {f : ℝ → F} (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi))) :
    Integrable (fun x ↦ f (geoDist z x)) (normSphereMeasure d) ↔
      IntegrableOn (fun θ ↦ Real.sin θ ^ (d - 1) • f θ) (Ioo 0 Real.pi) := by
  have h : ∀ x : Sph d, geoDist z x =
      Real.arccos (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) z) := fun x ↦ geoDist_comm z x
  simp only [h]
  rw [integrable_normSphereMeasure_comp_inner_iff hd z (g := fun t ↦ f (Real.arccos t))
    (aestronglyMeasurable_comp_arccos hf), ← image_cos_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine integrableOn_congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  simp only [Real.arccos_cos hθ.1.le hθ.2.le, smul_smul, sin_mul_weight_cos hd hθ]

/-! ### Kernels that depend on `⟨x, y⟩` -/

/-- `(x, y) ↦ ⟨x, y⟩` is measurable on `𝕊^d × 𝕊^d`. -/
private theorem measurable_inner_sphere_prod : Measurable fun p : Sph d × Sph d ↦
    inner ℝ (p.1 : EuclideanSpace ℝ (Fin (d + 1))) p.2 := by
  fun_prop

/-- `∫ g(⟨x, y⟩) dμ(x)` does not depend on `y`. -/
private theorem lintegral_normSphereMeasure_comp_inner_eq (y v : Sph d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : Sph d, g (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) y) ∂normSphereMeasure d =
      ∫⁻ u : Sph d, g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) ∂normSphereMeasure d := by
  obtain ⟨e, rfl⟩ := exists_smul_sphere_eq y v
  rw [← (measurePreserving_normSphereMeasure_smul e).lintegral_comp
    (f := fun u : Sph d ↦ g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1)))
      ((e • y : Sph d) : EuclideanSpace ℝ (Fin (d + 1)))))
    (hg.comp (measurable_inner_sphere (e • y)))]
  simp only [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.inner_map_map]

/-- `∬ g(⟨x, y⟩) dμ(x) dμ(y) = ∫ g(⟨u, v⟩) dμ(u)` for each `v ∈ 𝕊^d`, by rotation invariance. -/
theorem lintegral_prod_normSphereMeasure_comp_inner (v : Sph d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : Sph d × Sph d, g (inner ℝ (p.1 : EuclideanSpace ℝ (Fin (d + 1))) p.2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫⁻ u : Sph d, g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) ∂normSphereMeasure d := by
  rw [lintegral_prod_symm (fun p : Sph d × Sph d ↦
    g (inner ℝ (p.1 : EuclideanSpace ℝ (Fin (d + 1))) p.2))
    (hg.comp measurable_inner_sphere_prod).aemeasurable]
  simp only [lintegral_normSphereMeasure_comp_inner_eq _ v hg, lintegral_const, measure_univ,
    mul_one]

/-- `g(⟨x, y⟩)` is integrable on `𝕊^d × 𝕊^d` if and only if `g(⟨u, v⟩)` is integrable on `𝕊^d`,
for any `v`. -/
theorem integrable_prod_normSphereMeasure_comp_inner_iff {F : Type*} [NormedAddCommGroup F]
    (v : Sph d) {g : ℝ → F}
    (hg : StronglyMeasurable g) :
    Integrable (fun p : Sph d × Sph d ↦
        g (inner ℝ (p.1 : EuclideanSpace ℝ (Fin (d + 1))) p.2))
        ((normSphereMeasure d).prod (normSphereMeasure d)) ↔
      Integrable (fun u : Sph d ↦ g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v))
        (normSphereMeasure d) := by
  have hp := (hg.comp_measurable (measurable_inner_sphere_prod (d := d))).aestronglyMeasurable
    (μ := (normSphereMeasure d).prod (normSphereMeasure d))
  have hm := (hg.comp_measurable (measurable_inner_sphere v)).aestronglyMeasurable
    (μ := normSphereMeasure d)
  have h := lintegral_prod_normSphereMeasure_comp_inner v (g := fun t ↦ ‖g t‖ₑ) hg.eNorm
  simp only [Function.comp_def] at hp hm
  simp only [Integrable, hp, hm, true_and, hasFiniteIntegral_iff_eNorm, h]

/-- `∬ g(⟨x, y⟩) dμ(x) dμ(y) = ∫ g(⟨u, v⟩) dμ(u)` for each `v ∈ 𝕊^d`, by rotation invariance. -/
theorem integral_prod_normSphereMeasure_comp_inner {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : Sph d)
    {g : ℝ → F} (hg : StronglyMeasurable g) :
    ∫ p : Sph d × Sph d, g (inner ℝ (p.1 : EuclideanSpace ℝ (Fin (d + 1))) p.2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫ u : Sph d, g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v) ∂normSphereMeasure d := by
  by_cases hF : CompleteSpace F
  swap
  · rw [integral_of_not_completeSpace hF, integral_of_not_completeSpace hF]
  have hiff := integrable_prod_normSphereMeasure_comp_inner_iff v hg
  by_cases hi : Integrable (fun u : Sph d ↦ g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v))
      (normSphereMeasure d)
  swap
  · rw [integral_undef hi, integral_undef (mt hiff.1 hi)]
  rw [integral_prod_symm _ (hiff.2 hi)]
  have hinner : ∀ y : Sph d,
      ∫ x : Sph d, g (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) y) ∂normSphereMeasure d =
        ∫ u : Sph d, g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) v)
          ∂normSphereMeasure d := fun y ↦ by
    obtain ⟨e, rfl⟩ := exists_smul_sphere_eq y v
    have hmp := measurePreserving_normSphereMeasure_smul (d := d) e
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (f := fun u : Sph d ↦ g (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1)))
        ((e • y : Sph d) : EuclideanSpace ℝ (Fin (d + 1))))) hmp.measurable.aemeasurable
      (hg.comp_measurable (measurable_inner_sphere (e • y))).aestronglyMeasurable]
    simp only [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.inner_map_map]
  simp only [hinner, integral_const, probReal_univ, one_smul]

end AnalysisToolkit
