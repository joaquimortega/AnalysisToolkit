/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Surface

/-!
# Isometries of the sphere and the measure of the caps

Linear isometries act on the unit sphere (the action `e • x` of Tau Ceti), transitively, and
preserve the geodesic distance and the normalized surface measure. The normalized measure of a cap
of `𝕊^d` of radius `r ≤ 4` is comparable to `r ^ d`,
with constants that do not depend on the centre.

**Provenance.** `HarmonicEnsemble/Sphere/CapMeasure.lean` of MR3550366 (same author, Apache-2.0).
The source's `sphMap T u` is Tau Ceti's `T • u`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AnalysisToolkit

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear isometries preserve the geodesic distance. -/
theorem geoDist_smul (e : E ≃ₗᵢ[ℝ] E) (u v : sphere (0 : E) 1) :
    geoDist (e • u) (e • v) = geoDist u v := by
  simp only [geoDist, LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.inner_map_map]

/-- A linear isometry maps the cap of centre `u` onto the cap of centre `e • u`. -/
theorem preimage_smul_sphericalCap (e : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) (r : ℝ) :
    (fun v : sphere (0 : E) 1 ↦ e • v) ⁻¹' sphericalCap (e • u) r = sphericalCap u r := by
  ext v
  exact iff_of_eq (congrArg (· < r) (geoDist_smul e u v))

/-- The linear isometries are transitive on the unit sphere. -/
theorem exists_smul_sphere_eq (u v : sphere (0 : E) 1) : ∃ e : E ≃ₗᵢ[ℝ] E, e • u = v := by
  refine ⟨(ℝ ∙ ((u : E) - v))ᗮ.reflection, Subtype.ext ?_⟩
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  exact Submodule.reflection_sub (by simp)

end General

variable {d : ℕ}

/-- The normalized surface measure of a set, as a quotient of surface measures. -/
theorem normSphereMeasure_real_eq (s : Set (Sph d)) :
    (normSphereMeasure d).real s = (sphereMeasure d).real s / (sphereMeasure d).real univ := by
  simp [normSphereMeasure, measureReal_def, div_eq_inv_mul]

/-- Linear isometries preserve the normalized surface measure. -/
theorem measurePreserving_normSphereMeasure_smul
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (fun x : Sph d ↦ e • x) (normSphereMeasure d) (normSphereMeasure d) :=
  (measurePreserving_sphere_smul e).smul_measure _

/-- The surface measure of a cap does not depend on its centre. -/
theorem sphereMeasure_sphericalCap_eq (u v : Sph d) (r : ℝ) :
    sphereMeasure d (sphericalCap u r) = sphereMeasure d (sphericalCap v r) := by
  obtain ⟨e, rfl⟩ := exists_smul_sphere_eq u v
  rw [← preimage_smul_sphericalCap e u r, (measurePreserving_sphereMeasure_smul e).measure_preimage
    (isOpen_sphericalCap _ _).measurableSet.nullMeasurableSet]

/-- The normalized surface measure of a cap does not depend on its centre. -/
theorem normSphereMeasure_sphericalCap_eq (u v : Sph d) (r : ℝ) :
    normSphereMeasure d (sphericalCap u r) = normSphereMeasure d (sphericalCap v r) := by
  simp only [normSphereMeasure, smul_apply, sphereMeasure_sphericalCap_eq u v r]

/-- **Size of the caps**: the normalized surface measure of a cap of radius `r ≤ 4` of `𝕊^d`,
`d ≥ 1`, is comparable to `r ^ d`, with constants that depend only on `d`. -/
theorem exists_normSphereMeasure_cap_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (u : Sph d) (r : ℝ), 0 < r → r ≤ 4 →
      c * r ^ d ≤ (normSphereMeasure d).real (sphericalCap u r) ∧
        (normSphereMeasure d).real (sphericalCap u r) ≤ C * r ^ d := by
  obtain ⟨c, C, hc, h⟩ := exists_sphereMeasure_ball_bounds hd
  obtain ⟨K, hK⟩ := exists_sphereMeasure_ball_le hd
  have hS : 0 < (sphereMeasure d).real univ := measureReal_univ_pos
  have : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨c / 2 ^ d / (sphereMeasure d).real univ, (K + 1) / (sphereMeasure d).real univ,
    by positivity,
    by positivity, fun u r hr hr4 ↦ ?_⟩
  have h1 : (c : ℝ) * (r / 2) ^ d ≤ (sphereMeasure d).real (sphericalCap u r) := by
    have := ENNReal.toReal_mono (measure_ne_top _ _)
      ((h u (r / 2) (by positivity) (by linarith)).1.trans
        (measure_mono (ball_half_subset_sphericalCap u r)))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at this
  have h2 : (sphereMeasure d).real (sphericalCap u r) ≤ K * r ^ d := by
    have := ENNReal.toReal_mono (by finiteness)
      ((measure_mono (sphericalCap_subset_ball u r)).trans (hK u r hr))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : (c : ℝ) / 2 ^ d * r ^ d ≤ (sphereMeasure d).real (sphericalCap u r) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    exact h1
  have h4 : (sphereMeasure d).real (sphericalCap u r) ≤ (K + 1) * r ^ d :=
    h2.trans (by gcongr; linarith)
  rw [normSphereMeasure_real_eq]
  constructor
  · rw [div_mul_eq_mul_div]
    gcongr
  · rw [div_mul_eq_mul_div]
    gcongr

end AnalysisToolkit
