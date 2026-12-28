/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Defs
import AnalysisToolkit.Isoperimetry.SphereCap
import AnalysisToolkit.Isoperimetry.SpherePerimeter
import AnalysisToolkit.Isoperimetry.SphereRiesz.Radius
import AnalysisToolkit.Sphere.Euclidean.Caps
import AnalysisToolkit.Sphere.Euclidean.Zonal

/-!
# The isoperimetric inequality on `𝕊²`

## Main results

* `normSphereMeasure_real_sphericalCap`: the normalized measure of a ball of radius `r` of `𝕊²` is
  `(1 - cos r) / 2`.
* `sqrt_le_spherePerimeter`: a measurable subset of `𝕊²` of normalized measure `a` has perimeter at
  least `√(a (1 - a))`.

**Provenance.** New in this library.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

/-! ### The sphere of dimension two -/

/-- `ω₁/ω₂ = 1/2`. -/
private lemma sphereArea_one_div_two : sphereArea (2 - 1) / sphereArea 2 = 1 / 2 := by
  have h1 : sphereArea (2 - 1) = 2 * Real.pi := by
    norm_num [sphereArea]
  have h2 : sphereArea 2 = 4 * Real.pi := by
    have h3 : Real.Gamma (((2 : ℕ) + 1 : ℝ) / 2) = 1 / 2 * √Real.pi := by
      rw [← Real.Gamma_one_half_eq, ← Real.Gamma_add_one (by norm_num)]
      norm_num
    have h4 : Real.pi ^ (((2 : ℕ) + 1 : ℝ) / 2) = Real.pi * √Real.pi := by
      rw [show ((2 : ℕ) + 1 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have h5 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [sphereArea, h3, h4]
    field_simp
    norm_num
  rw [h1, h2]
  have := Real.pi_pos.ne'
  field_simp
  norm_num

/-- The measure of a ball of `𝕊²` is `(1 - cos r)/2`. -/
theorem normSphereMeasure_real_sphericalCap (e : Sph 2) {r : ℝ} (hr : r ∈ Icc 0 Real.pi) :
    (normSphereMeasure 2).real (sphericalCap e r) = (1 - Real.cos r) / 2 := by
  have h1 : (normSphereMeasure 2).real (sphericalCap e r) =
      ∫ x, (Iio r).indicator (1 : ℝ → ℝ) (geoDist e x) ∂normSphereMeasure 2 := by
    rw [← integral_indicator_one (isOpen_sphericalCap e r).measurableSet]
    rfl
  have h2 : Ioo 0 Real.pi ∩ Iio r = Ioo 0 r := by rw [Ioo_inter_Iio, min_eq_right hr.2]
  have h3 : (fun θ ↦ Real.sin θ ^ (2 - 1) • (Iio r).indicator (1 : ℝ → ℝ) θ) =
      (Iio r).indicator Real.sin := by
    ext θ
    by_cases h : θ < r <;> simp [h]
  rw [h1, integral_geoDist one_le_two e
    (stronglyMeasurable_one.indicator measurableSet_Iio).aestronglyMeasurable, h3,
    setIntegral_indicator measurableSet_Iio, h2, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.1, integral_sin, Real.cos_zero, sphereArea_one_div_two,
    smul_eq_mul]
  ring

/-- **The isoperimetric inequality of `𝕊²`**: the perimeter of a measurable set of normalized
measure `a` is at least `√(a (1 - a))`. For the areas `|A| = 4πa` and `|∂A| = 4π P(A)` this is
`|∂A|² ≥ 4π|A| - |A|²`. -/
theorem sqrt_le_spherePerimeter {A : Set (Sph 2)}
    (hA : NullMeasurableSet A (normSphereMeasure 2)) :
    ENNReal.ofReal √((normSphereMeasure 2).real A * (1 - (normSphereMeasure 2).real A)) ≤
      spherePerimeter A := by
  obtain ⟨e⟩ : Nonempty (Sph 2) := (normSphereMeasure 2).nonempty_of_neZero
  obtain ⟨r, hr⟩ := exists_sphericalCap_measure_eq one_le_two e A
  have hr' : (normSphereMeasure 2).real (sphericalCap e r) = (normSphereMeasure 2).real A :=
    congrArg ENNReal.toReal hr
  rcases le_or_gt r 0 with h0 | h0
  · have : sphericalCap e r = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : geoDist e x < r) ↦
        (geoDist_nonneg e x).not_gt (hx.trans_le h0)
    simp [← hr', this]
  rcases le_or_gt Real.pi r with h1 | h1
  · have h2 : 1 ≤ (normSphereMeasure 2).real (sphericalCap e r) := by
      have h3 := normSphereMeasure_real_sphericalCap e ⟨Real.pi_pos.le, le_rfl⟩
      rw [Real.cos_pi] at h3
      have h4 : (normSphereMeasure 2).real (sphericalCap e Real.pi) ≤
          (normSphereMeasure 2).real (sphericalCap e r) :=
        measureReal_mono fun x (hx : geoDist e x < Real.pi) ↦ hx.trans_le h1
      linarith
    rw [← hr', le_antisymm measureReal_le_one h2]
    simp
  refine le_trans (le_of_eq ?_) (spherePerimeter_sphericalCap_le one_le_two hA e hr)
  rw [spherePerimeter_sphericalCap one_le_two e ⟨h0, h1⟩, sphereArea_one_div_two, ← hr',
    normSphereMeasure_real_sphericalCap e ⟨h0.le, h1.le⟩]
  congr 1
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [show (1 - Real.cos r) / 2 * (1 - (1 - Real.cos r) / 2) = (1 / 2 * Real.sin r) ^ 2 by
    rw [mul_pow, Real.sin_sq]; ring]
  exact (Real.sqrt_sq (by positivity)).trans (by norm_num)

end AnalysisToolkit
