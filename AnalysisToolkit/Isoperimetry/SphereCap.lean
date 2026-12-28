/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Defs
public import AnalysisToolkit.Sphere.Euclidean.Zonal
import AnalysisToolkit.FinitePerimeter.Sphere.Calculus
import AnalysisToolkit.Sphere.Euclidean.Caps

/-!
# The perimeter of a ball of the sphere

## Main results

* `spherePerimeter_sphericalCap`: for `d ≥ 1` and `0 < r < π`, the perimeter of a geodesic ball of
  radius `r` of `𝕊^d`, for the normalized measure, is `ω_{d-1} / ω_d · sin^{d-1} r`, where
  `ω_d = sphereArea d` is the area of `𝕊^d`.
* `sphereDiv_fun_smul`: the divergence of the product of a function and a tangent field.

Lower bound: the tangent fields `-2s (‖x‖² e - ⟨x, e⟩ x) / (s² + ‖x‖² - ⟨x, e⟩²)` have norm at most
`1`, and for `s = sin r` the integral of the divergence over the ball is the value. Upper bound: the
indicator of the ball is approximated by smooth functions of `⟨x, e⟩`, with `e` the centre, and
the divergence theorem is applied to their products with a test field.

**Provenance.** New in this library.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

/-! ### The divergence of a product -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `div (g W) = g div W + Dg(W)` on the sphere, for a tangent field `W`. -/
theorem sphereDiv_fun_smul {g : E → ℝ} {W : E → E} {x : sphere (0 : E) 1}
    (hg : DifferentiableAt ℝ g x) (hW : DifferentiableAt ℝ W x) (ht : ⟪W x, (x : E)⟫_ℝ = 0) :
    sphereDiv (fun w ↦ g w • W w) x = g x * sphereDiv W x + fderiv ℝ g x (W x) := by
  have h : LinearMap.trace ℝ E ((fderiv ℝ g x).smulRight (W x) : E →ₗ[ℝ] E) =
      fderiv ℝ g x (W x) := LinearMap.trace_smulRight (fderiv ℝ g x : E →ₗ[ℝ] ℝ) (W x)
  unfold sphereDiv
  rw [fderiv_fun_smul hg hW, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul, h]
  have h' : ⟪(g x • fderiv ℝ W x + (fderiv ℝ g x).smulRight (W x)) (x : E), (x : E)⟫_ℝ =
      g x * ⟪fderiv ℝ W x x, (x : E)⟫_ℝ := by
    -- evaluate the sum and `smulRight` of continuous linear maps at `x`
    change ⟪g x • fderiv ℝ W x x + fderiv ℝ g x x • W x, (x : E)⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ht, mul_zero, add_zero]
  rw [h']
  ring

/-! ### The calibrating field -/

/-- The tangent field `‖x‖² e - ⟨x, e⟩ x`. -/
private def axisField (e x : E) : E := ‖x‖ ^ 2 • e - ⟪x, e⟫_ℝ • x

/-- The weight `-2s / (s² + ‖x‖² - ⟨x, e⟩²)`. -/
private def capWeight (e : E) (s : ℝ) (x : E) : ℝ :=
  -(2 * s) * (s ^ 2 + (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2))⁻¹

/-- The divergence of the calibrating field in the variable `θ`, on the sphere of dimension `d`. -/
private def capDensity (d : ℕ) (s θ : ℝ) : ℝ :=
  2 * s * (d * Real.cos θ / (s ^ 2 + Real.sin θ ^ 2) -
    2 * Real.cos θ * Real.sin θ ^ 2 / (s ^ 2 + Real.sin θ ^ 2) ^ 2)

omit [FiniteDimensional ℝ E] in
private lemma contDiff_axisField (e : E) : ContDiff ℝ ∞ (axisField e) :=
  ((contDiff_norm_sq ℝ).smul contDiff_const).sub
    ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

omit [FiniteDimensional ℝ E] in
private lemma inner_axisField_self (e x : E) : ⟪axisField e x, x⟫_ℝ = 0 := by
  rw [axisField, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm]
  ring

omit [FiniteDimensional ℝ E] in
private lemma inner_axisField_axis {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    ⟪axisField e x, e⟫_ℝ = 1 - ⟪x, e⟫_ℝ ^ 2 := by
  rw [axisField, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he, hx]
  ring

omit [FiniteDimensional ℝ E] in
private lemma norm_axisField_sq {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    ‖axisField e x‖ ^ 2 = 1 - ⟪x, e⟫_ℝ ^ 2 := by
  rw [axisField, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x e, he, hx]
  simp only [one_pow, norm_one, mul_one, one_mul, Real.norm_eq_abs, sq_abs]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of `y ↦ ⟨y, e⟩`. -/
private lemma hasFDerivAt_inner_axis (e x : E) :
    HasFDerivAt (fun y : E ↦ ⟪y, e⟫_ℝ) (innerSL ℝ e) x :=
  ((innerSL ℝ e).hasFDerivAt (x := x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ real_inner_comm e y)

private lemma sphereDiv_axisField (e : E) (x : sphere (0 : E) 1) :
    sphereDiv (axisField e) x = -(Module.finrank ℝ E - 1) * ⟪(x : E), e⟫_ℝ := by
  have hs (c : E →L[ℝ] ℝ) (v : E) : LinearMap.trace ℝ E (c.smulRight v : E →ₗ[ℝ] E) = c v :=
    LinearMap.trace_smulRight (c : E →ₗ[ℝ] ℝ) v
  have hi : LinearMap.trace ℝ E (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) =
      Module.finrank ℝ E := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id]
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ (x : E)) x :=
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt
  have hD : HasFDerivAt (axisField e) ((2 • innerSL ℝ (x : E)).smulRight e -
      (⟪(x : E), e⟫_ℝ • ContinuousLinearMap.id ℝ E + (innerSL ℝ e).smulRight (x : E))) x :=
    (h1.smul_const e).sub ((hasFDerivAt_inner_axis e x).smul (hasFDerivAt_id _))
  have h2 : (2 • innerSL ℝ (x : E)) e = 2 * ⟪(x : E), e⟫_ℝ := by simp [two_mul, two_smul]
  have h3 : innerSL ℝ e (x : E) = ⟪(x : E), e⟫_ℝ := real_inner_comm _ _
  have h4 : ((2 • innerSL ℝ (x : E)).smulRight e -
      (⟪(x : E), e⟫_ℝ • ContinuousLinearMap.id ℝ E + (innerSL ℝ e).smulRight (x : E))) (x : E) =
        (2 : ℝ) • e - (2 * ⟪(x : E), e⟫_ℝ) • (x : E) := by
    -- evaluate the difference and sum of continuous linear maps at `x`
    change (2 • innerSL ℝ (x : E)) (x : E) • e -
      (⟪(x : E), e⟫_ℝ • (x : E) + innerSL ℝ e (x : E) • (x : E)) = _
    have h5 : (2 • innerSL ℝ (x : E)) (x : E) = 2 := by
      simp [two_smul, one_add_one_eq_two]
    rw [h5, h3, ← add_smul, two_mul]
  rw [sphereDiv, hD.fderiv, h4]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, hs, hi, h2, h3, smul_eq_mul]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, real_inner_comm (x : E) e]
  ring

omit [FiniteDimensional ℝ E] in
private lemma capWeight_den_pos {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) (x : E) :
    0 < s ^ 2 + (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2) := by
  have h := abs_real_inner_le_norm x e
  rw [he, mul_one] at h
  have h1 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have h2 := pow_pos hs 2
  linarith

omit [FiniteDimensional ℝ E] in
private lemma contDiff_capWeight {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (capWeight e s) :=
  contDiff_const.mul ((contDiff_const.add ((contDiff_norm_sq ℝ).sub
    ((contDiff_id.inner ℝ contDiff_const).pow 2))).inv fun x ↦ (capWeight_den_pos he hs x).ne')

omit [FiniteDimensional ℝ E] in
private lemma fderiv_capWeight_axisField {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) {s : ℝ}
    (hs : 0 < s) : fderiv ℝ (capWeight e s) x (axisField e x) =
      -(4 * s * ⟪x, e⟫_ℝ * (1 - ⟪x, e⟫_ℝ ^ 2) / (s ^ 2 + (1 - ⟪x, e⟫_ℝ ^ 2)) ^ 2) := by
  have hD := capWeight_den_pos he hs x
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt
  have hden : HasFDerivAt (fun y : E ↦ s ^ 2 + (‖y‖ ^ 2 - ⟪y, e⟫_ℝ ^ 2))
      (2 • innerSL ℝ x - (2 • ⟪x, e⟫_ℝ ^ (2 - 1)) • innerSL ℝ e) x :=
    (h1.sub ((hasFDerivAt_inner_axis e x).pow 2)).const_add (s ^ 2)
  have h3 : HasFDerivAt (capWeight e s) (-(2 * s) • (-((s ^ 2 + (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2)) ^ 2)⁻¹ •
      (2 • innerSL ℝ x - (2 • ⟪x, e⟫_ℝ ^ (2 - 1)) • innerSL ℝ e))) x :=
    ((hasDerivAt_inv hD.ne').comp_hasFDerivAt x hden).const_mul (-(2 * s))
  have h4 : (2 • innerSL ℝ x - (2 • ⟪x, e⟫_ℝ ^ (2 - 1)) • innerSL ℝ e) (axisField e x) =
      -(2 * ⟪x, e⟫_ℝ * (1 - ⟪x, e⟫_ℝ ^ 2)) := by
    -- evaluate the difference and the scalar multiple of the linear maps at `axisField e x`
    change (2 • innerSL ℝ x) (axisField e x) -
      (2 • ⟪x, e⟫_ℝ ^ (2 - 1)) * innerSL ℝ e (axisField e x) = _
    have h5 : (2 • innerSL ℝ x) (axisField e x) = 0 := by
      have : innerSL ℝ x (axisField e x) = 0 := by
        rw [innerSL_apply_apply, real_inner_comm, inner_axisField_self]
      rw [two_smul]
      rw [_root_.add_apply]
      rw [this, add_zero]
    rw [h5, innerSL_apply_apply, real_inner_comm (axisField e x) e, inner_axisField_axis he hx,
      nsmul_eq_mul]
    norm_num
  rw [h3.fderiv]
  -- `fderiv` here is a double scalar multiple of a linear map; evaluate it
  change -(2 * s) * (-((s ^ 2 + (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2)) ^ 2)⁻¹ *
    (2 • innerSL ℝ x - (2 • ⟪x, e⟫_ℝ ^ (2 - 1)) • innerSL ℝ e) (axisField e x)) = _
  rw [h4, hx, one_pow]
  ring

/-- The divergence of the calibrating field. -/
private lemma sphereDiv_capField {d : ℕ} (hE : Module.finrank ℝ E = d + 1) (e x : sphere (0 : E) 1)
    {s : ℝ} (hs : 0 < s) : sphereDiv (fun y ↦ capWeight (e : E) s y • axisField (e : E) y) x =
      capDensity d s (geoDist e x) := by
  have hsin : Real.sin (geoDist e x) ^ 2 = 1 - ⟪(x : E), e⟫_ℝ ^ 2 := by
    rw [Real.sin_sq, cos_geoDist, real_inner_comm]
  have he := norm_eq_of_mem_sphere e
  have hx := norm_eq_of_mem_sphere x
  rw [sphereDiv_fun_smul ((contDiff_capWeight he hs).differentiable (by simp) _)
    ((contDiff_axisField _).differentiable (by simp) _) (inner_axisField_self _ _),
    sphereDiv_axisField, fderiv_capWeight_axisField he hx hs, capDensity, hsin, cos_geoDist,
    real_inner_comm (x : E) (e : E), capWeight, hx, hE]
  push_cast
  ring

omit [FiniteDimensional ℝ E] in
private lemma norm_capField_le {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) {s : ℝ} (hs : 0 < s) :
    ‖capWeight e s x • axisField e x‖ ≤ 1 := by
  have hD := capWeight_den_pos he hs x
  have hn := norm_axisField_sq he hx
  rw [hx, one_pow, ← hn] at hD
  rw [norm_smul, capWeight, hx, one_pow, ← hn, norm_mul, norm_neg, norm_inv,
    Real.norm_of_nonneg hD.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * s), mul_right_comm,
    ← div_eq_mul_inv, div_le_one hD]
  nlinarith [sq_nonneg (s - ‖axisField e x‖)]

end Product

variable {d : ℕ}

/-- `capDensity d s θ sin^{d-1} θ` is the derivative of `2s sin^d θ / (s² + sin² θ)`. -/
private lemma hasDerivAt_capPrimitive (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    HasDerivAt (fun θ ↦ 2 * s * Real.sin θ ^ d / (s ^ 2 + Real.sin θ ^ 2))
      (capDensity d s θ * Real.sin θ ^ (d - 1)) θ := by
  have hD : s ^ 2 + Real.sin θ ^ 2 ≠ 0 := by positivity
  have h := (((Real.hasDerivAt_sin θ).fun_pow d).const_mul (2 * s)).fun_div
    (((Real.hasDerivAt_sin θ).fun_pow 2).const_add (s ^ 2)) hD
  refine h.congr_deriv ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [capDensity, Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp

/-- The calibrating field gives the lower bound of the perimeter of a ball. -/
private lemma le_spherePerimeter_sphericalCap (hd : 1 ≤ d) (e : Sph d) {r : ℝ}
    (hr : r ∈ Ioo 0 Real.pi) :
    ENNReal.ofReal (sphereArea (d - 1) / sphereArea d * Real.sin r ^ (d - 1)) ≤
      spherePerimeter (sphericalCap e r) := by
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  set s := Real.sin r with hsdef
  have hcont : Continuous (capDensity d s) := by
    unfold capDensity
    have h (θ : ℝ) : s ^ 2 + Real.sin θ ^ 2 ≠ 0 := by positivity
    fun_prop (disch := simp [h])
  have key : ∫ x, (sphericalCap e r).indicator 1 x * sphereDiv (fun y ↦
      capWeight (e : EuclideanSpace ℝ (Fin (d + 1))) s y •
        axisField (e : EuclideanSpace ℝ (Fin (d + 1))) y) x ∂normSphereMeasure d =
        sphereArea (d - 1) / sphereArea d * s ^ (d - 1) := by
    have h1 (x : Sph d) : (sphericalCap e r).indicator (1 : Sph d → ℝ) x * sphereDiv (fun y ↦
        capWeight (e : EuclideanSpace ℝ (Fin (d + 1))) s y •
        axisField (e : EuclideanSpace ℝ (Fin (d + 1))) y) x =
          (Iio r).indicator (capDensity d s) (geoDist e x) := by
      rw [sphereDiv_capField (d := d) (by simp) e x hs]
      by_cases h : geoDist e x < r
      · simp [sphericalCap, h]
      · simp [sphericalCap, h]
    simp only [h1]
    rw [integral_geoDist hd e (hcont.measurable.indicator measurableSet_Iio).aestronglyMeasurable,
      smul_eq_mul]
    simp only [smul_eq_mul, mul_comm (Real.sin _ ^ (d - 1))]
    congr 1
    have h2 : (fun θ ↦ (Iio r).indicator (capDensity d s) θ * Real.sin θ ^ (d - 1)) =
        (Iio r).indicator fun θ ↦ capDensity d s θ * Real.sin θ ^ (d - 1) := by
      ext θ
      by_cases h : θ < r <;> simp [h]
    have h3 : Ioo 0 Real.pi ∩ Iio r = Ioo 0 r := by
      rw [Ioo_inter_Iio, min_eq_right hr.2.le]
    rw [h2, setIntegral_indicator measurableSet_Iio, h3, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hasDerivAt_capPrimitive hd hs θ)
        ((hcont.mul (by fun_prop)).intervalIntegrable _ _)]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Real.sin_zero, ← hsdef, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  rw [spherePerimeter, sphereTotalVariation_eq, ← key]
  refine le_iSup₂_of_le (fun y ↦ capWeight (e : EuclideanSpace ℝ (Fin (d + 1))) s y •
    axisField (e : EuclideanSpace ℝ (Fin (d + 1))) y)
    ((contDiff_capWeight (norm_eq_of_mem_sphere e) hs).smul (contDiff_axisField _)) ?_
  refine le_iSup₂_of_le (fun x ↦ ?_) (fun x ↦
    norm_capField_le (norm_eq_of_mem_sphere e) (norm_eq_of_mem_sphere x) hs) le_rfl
  rw [real_inner_smul_left, inner_axisField_self, mul_zero]

/-! ### The upper bound for a ball -/

/-- The smooth step `H(n(t - c))` in the variable `t = ⟨x, e⟩`. -/
private def capStep (c : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (n * (t - c))

private lemma contDiff_capStep (c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (capStep c n) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma monotone_capStep (c : ℝ) (n : ℕ) : Monotone (capStep c n) := fun s t hst ↦
  Real.smoothTransition.monotone (by gcongr)

/-- The derivative of the step vanishes outside `[c, c + 1/n]`. -/
private lemma deriv_capStep_eq_zero {c : ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t < c ∨ c + 1 / n < t) : deriv (capStep c n) t = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases ht with ht | ht
  · have h : capStep c n =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with u (hu : u < c)
      exact Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hn'.le (sub_nonpos.2 hu.le))
    rw [h.deriv_eq, deriv_const]
  · have h : capStep c n =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds ht] with u (hu : c + 1 / n < u)
      refine Real.smoothTransition.one_of_one_le ?_
      have : 1 / (n : ℝ) ≤ u - c := by linarith
      rwa [div_le_iff₀' hn'] at this
    rw [h.deriv_eq, deriv_const]

/-- The steps tend to the indicator function of `(c, ∞)`. -/
private lemma tendsto_capStep (c t : ℝ) :
    Tendsto (fun n ↦ capStep c n t) atTop (𝓝 ((Ioi c).indicator 1 t)) := by
  by_cases ht : c < t
  · rw [indicator_of_mem (mem_Ioi.2 ht)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - c))
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    have h0 : 0 < t - c := sub_pos.2 ht
    have h1 : 1 / (t - c) ≤ n := hN.le.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ h0] at h1
  · rw [indicator_of_notMem (by simpa using ht)]
    refine tendsto_const_nhds.congr fun n ↦ (Real.smoothTransition.zero_of_nonpos ?_).symm
    exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 (not_lt.1 ht))

/-- A vector tangent at `x`, of norm at most `1`, has a component along `e` of absolute value at
most `sin d(e, x)`. -/
private lemma abs_inner_le_sin_geoDist (e x : Sph d) {w : EuclideanSpace ℝ (Fin (d + 1))}
    (hw : ⟪w, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0) (h1 : ‖w‖ ≤ 1) :
    |⟪(e : EuclideanSpace ℝ (Fin (d + 1))), w⟫_ℝ| ≤ Real.sin (geoDist e x) := by
  have hs : 0 ≤ Real.sin (geoDist e x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (geoDist_nonneg _ _) (geoDist_le_pi _ _)
  have hcos : Real.cos (geoDist e x) = ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), x⟫_ℝ :=
    cos_geoDist e x
  -- `⟨e, w⟩ = ⟨e - ⟨e, x⟩ x, w⟩`, and the first vector has norm `sin θ`
  set v : EuclideanSpace ℝ (Fin (d + 1)) := e - ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), x⟫_ℝ • x
  have hv : ⟪v, w⟫_ℝ = ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), w⟫_ℝ := by
    rw [real_inner_comm] at hw
    rw [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero]
  have hn : ‖v‖ ^ 2 = Real.sin (geoDist e x) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.sin_sq, hcos]
    simp only [norm_eq_of_mem_sphere, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hn' : ‖v‖ = Real.sin (geoDist e x) := by
    rwa [sq_eq_sq₀ (norm_nonneg _) hs] at hn
  calc _ = |⟪v, w⟫_ℝ| := by rw [hv]
    _ ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * 1 := by gcongr
    _ = _ := by rw [mul_one, hn']

/-- Integration by parts against a smooth step. -/
private lemma integral_capStep_mul_sphereDiv_le (e : Sph d) (c : ℝ) (n : ℕ)
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))} (hφ : ContDiff ℝ ∞ φ)
    (ht : IsSphereTangent φ) (h1 : ∀ x : Sph d, ‖φ x‖ ≤ 1) :
    ∫ x : Sph d, capStep c n (Real.cos (geoDist e x)) * sphereDiv φ x ∂normSphereMeasure d ≤
      ∫ x : Sph d, deriv (capStep c n) (Real.cos (geoDist e x)) * Real.sin (geoDist e x)
        ∂normSphereMeasure d := by
  set h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦
    capStep c n ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), y⟫_ℝ
  have hh1 : ContDiff ℝ ∞ h := (contDiff_capStep c n).comp (contDiff_const.inner ℝ contDiff_id)
  have hcos (x : Sph d) : Real.cos (geoDist e x) =
      ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), x⟫_ℝ := cos_geoDist e x
  have hder (x : Sph d) : fderiv ℝ h x (φ x) =
      deriv (capStep c n) (Real.cos (geoDist e x)) *
        ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), φ x⟫_ℝ := by
    have h2 := ((contDiff_capStep c n).differentiable (by simp)
      ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), x⟫_ℝ).hasDerivAt.comp_hasFDerivAt _
        ((innerSL ℝ (e : EuclideanSpace ℝ (Fin (d + 1)))).hasFDerivAt
          (x := (x : EuclideanSpace ℝ (Fin (d + 1)))))
    have h3 : fderiv ℝ h x = _ := h2.fderiv
    rw [h3, hcos]
    rfl
  have hdiv (x : Sph d) : sphereDiv (fun y ↦ h y • φ y) x =
      capStep c n (Real.cos (geoDist e x)) * sphereDiv φ x + fderiv ℝ h x (φ x) := by
    rw [sphereDiv_fun_smul (hh1.differentiable (by simp) _) (hφ.differentiable (by simp) _) (ht x),
      hcos]
  have h0 := integral_sphereDiv_eq_zero ((hh1.smul hφ).of_le (by simp)) fun x ↦ by
    rw [Pi.smul_apply', real_inner_smul_left, ht x, mul_zero]
  have hgeo : Continuous fun x : Sph d ↦ geoDist e x := continuous_geoDist e
  have hd' : Continuous (deriv (capStep c n)) := (contDiff_capStep c n).continuous_deriv (by simp)
  have hint {f : Sph d → ℝ} (hf : Continuous f) : Integrable f (normSphereMeasure d) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have c1 : Continuous fun x : Sph d ↦ capStep c n (Real.cos (geoDist e x)) * sphereDiv φ x :=
    ((contDiff_capStep c n).continuous.comp (Real.continuous_cos.comp hgeo)).mul
      (continuous_sphereDiv (hφ.of_le (by simp)))
  have c2 : Continuous fun x : Sph d ↦ fderiv ℝ h x (φ x) := by
    simp only [hder]
    exact (hd'.comp (Real.continuous_cos.comp hgeo)).mul
      (continuous_const.inner (hφ.continuous.comp continuous_subtypeVal))
  have h4 : ∫ x : Sph d, capStep c n (Real.cos (geoDist e x)) * sphereDiv φ x ∂normSphereMeasure d =
      ∫ x : Sph d, -fderiv ℝ h x (φ x) ∂normSphereMeasure d := by
    have h5 : ∫ x : Sph d, sphereDiv (fun y ↦ h y • φ y) x ∂normSphereMeasure d = 0 := h0
    simp only [hdiv] at h5
    rw [integral_add (hint c1) (hint c2)] at h5
    rw [integral_neg]
    linarith
  rw [h4]
  refine integral_mono (hint c2.neg) (hint ((hd'.comp (Real.continuous_cos.comp hgeo)).mul
    (Real.continuous_sin.comp hgeo))) fun x ↦ ?_
  -- the integrand on the left is `-fderiv ℝ h x (φ x)`
  change -fderiv ℝ h x (φ x) ≤ _
  rw [hder, ← mul_neg]
  exact mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (abs_inner_le_sin_geoDist e x (ht x) (h1 x)))
    (monotone_capStep c n).deriv_nonneg

/-- `∫ (H_n)'(cos θ) sin θ dσ` is at most `ω_{d-1}/ω_d` times a bound of `sin^{d-1}` on the support
of the integrand. -/
private lemma integral_deriv_capStep_le (hd : 1 ≤ d) (e : Sph d) {c : ℝ} {n : ℕ} (hn : 0 < n)
    {M : ℝ} (hM : ∀ θ ∈ Ioo 0 Real.pi, Real.cos θ ∈ Icc c (c + 1 / n) →
      Real.sin θ ^ (d - 1) ≤ M) (hM0 : 0 ≤ M) :
    ∫ x : Sph d, deriv (capStep c n) (Real.cos (geoDist e x)) * Real.sin (geoDist e x)
      ∂normSphereMeasure d ≤ sphereArea (d - 1) / sphereArea d * M := by
  have hd' : Continuous (deriv (capStep c n)) := (contDiff_capStep c n).continuous_deriv (by simp)
  have hc : Continuous fun θ ↦ deriv (capStep c n) (Real.cos θ) * Real.sin θ :=
    (hd'.comp Real.continuous_cos).mul Real.continuous_sin
  rw [integral_geoDist hd e (f := fun θ ↦ deriv (capStep c n) (Real.cos θ) * Real.sin θ)
    hc.aestronglyMeasurable, smul_eq_mul]
  simp only [smul_eq_mul, mul_comm (Real.sin _ ^ (d - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  have hcs : Continuous fun θ ↦ Real.sin θ ^ (d - 1) := Real.continuous_sin.pow _
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo 0 Real.pi) :=
    (hf.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  calc ∫ θ in Ioo 0 Real.pi, deriv (capStep c n) (Real.cos θ) * Real.sin θ * Real.sin θ ^ (d - 1)
      ≤ ∫ θ in Ioo 0 Real.pi, deriv (capStep c n) (Real.cos θ) * Real.sin θ * M := by
        refine setIntegral_mono_on (hi (hc.mul hcs)) (hi (hc.mul continuous_const))
          measurableSet_Ioo fun θ hθ ↦ ?_
        by_cases h : Real.cos θ ∈ Icc c (c + 1 / n)
        · exact mul_le_mul_of_nonneg_left (hM θ hθ h) (mul_nonneg
            (monotone_capStep c n).deriv_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
        · rw [mem_Icc, not_and_or, not_le, not_le] at h
          simp [deriv_capStep_eq_zero hn h]
    _ = (capStep c n 1 - capStep c n (-1)) * M := by
        rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
        congr 1
        have hder (θ : ℝ) : HasDerivAt (fun θ ↦ -capStep c n (Real.cos θ))
            (deriv (capStep c n) (Real.cos θ) * Real.sin θ) θ := by
          have := (((contDiff_capStep c n).differentiable (by simp) _).hasDerivAt.comp θ
            (Real.hasDerivAt_cos θ)).neg
          exact this.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hder θ)
          (hc.intervalIntegrable _ _), Real.cos_pi, Real.cos_zero]
        ring
    _ ≤ 1 * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        have h1 : capStep c n 1 ≤ 1 := Real.smoothTransition.le_one _
        have h2 : 0 ≤ capStep c n (-1) := Real.smoothTransition.nonneg _
        linarith
    _ = M := one_mul M

/-- The integrals of the smooth steps at height `cos r` tend to the integral over the ball of
radius `r`. -/
private lemma tendsto_integral_capStep_mul (e : Sph d) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    {D : Sph d → ℝ} (hD : Continuous D) :
    Tendsto (fun n ↦ ∫ x : Sph d, capStep (Real.cos r) n (Real.cos (geoDist e x)) * D x
        ∂normSphereMeasure d) atTop
      (𝓝 (∫ x : Sph d, (sphericalCap e r).indicator 1 x * D x ∂normSphereMeasure d)) := by
  set c := Real.cos r
  have hgeo : Continuous fun x : Sph d ↦ geoDist e x := continuous_geoDist e
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖D x‖)
    (fun n ↦ (((contDiff_capStep c n).continuous.comp
      (Real.continuous_cos.comp hgeo)).mul hD).aestronglyMeasurable)
    (hD.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    -- the step is a value of the smooth transition
    change ‖Real.smoothTransition _‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have h2 : (sphericalCap e r).indicator (1 : Sph d → ℝ) x =
        (Ioi c).indicator 1 (Real.cos (geoDist e x)) := by
      have h3 : geoDist e x < r ↔ c < Real.cos (geoDist e x) :=
        (Real.strictAntiOn_cos.lt_iff_gt ⟨hr.1.le, hr.2.le⟩
          ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩).symm
      by_cases h : geoDist e x < r
      · simp [sphericalCap, h, h3.1 h]
      · simp [sphericalCap, h, mt h3.2 h]
    rw [h2]
    exact (tendsto_capStep c _).mul_const _

/-- The smooth steps give the upper bound of the perimeter of a ball. -/
private lemma spherePerimeter_sphericalCap_le_value (hd : 1 ≤ d) (e : Sph d) {r : ℝ}
    (hr : r ∈ Ioo 0 Real.pi) :
    spherePerimeter (sphericalCap e r) ≤
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d * Real.sin r ^ (d - 1)) := by
  have hK : 0 < sphereArea (d - 1) / sphereArea d := div_pos (sphereArea_pos _) (sphereArea_pos _)
  have hsr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  rw [spherePerimeter, sphereTotalVariation_eq]
  refine iSup₂_le fun φ hφ ↦ iSup₂_le fun ht h1 ↦ ENNReal.ofReal_le_ofReal ?_
  set c := Real.cos r with hc
  have hlim := tendsto_integral_capStep_mul e hr
    (continuous_sphereDiv (hφ.of_le (by simp) : ContDiff ℝ 1 φ))
  -- the bound of `sin^{d-1}` near the boundary
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set F : ℝ → ℝ := fun t ↦ √(1 - t ^ 2) ^ (d - 1) with hF
  have hFc : Continuous F := by fun_prop
  have hFr : F c = Real.sin r ^ (d - 1) := by
    simp only [hF, hc, ← Real.abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_pos hsr]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hFc.continuousAt (η / (sphereArea (d - 1) /
    sphereArea d)) (div_pos hη hK)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnδ : 1 / (n : ℝ) < δ := by
    have h2 : 1 / δ < n := hN.trans (by exact_mod_cast hn)
    rwa [div_lt_comm₀ hδ hn'] at h2
  refine (integral_capStep_mul_sphereDiv_le e c n hφ ht h1).trans ?_
  have hM (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) (hcθ : Real.cos θ ∈ Icc c (c + 1 / n)) :
      Real.sin θ ^ (d - 1) ≤ Real.sin r ^ (d - 1) + η / (sphereArea (d - 1) / sphereArea d) := by
    have h2 : dist (Real.cos θ) c < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hcθ.1)]
      linarith [hcθ.2]
    have h3 := (abs_lt.1 (Real.dist_eq _ _ ▸ hball h2)).2
    have h4 : F (Real.cos θ) = Real.sin θ ^ (d - 1) := by
      simp only [hF, ← Real.abs_sin_eq_sqrt_one_sub_cos_sq,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
    rw [h4, hFr] at h3
    linarith
  refine (integral_deriv_capStep_le hd e hn0 hM (by positivity)).trans (le_of_eq ?_)
  rw [mul_add, mul_div_cancel₀ _ hK.ne']

/-- **The perimeter of a ball** of radius `r ∈ (0, π)` in `𝕊^d`, `d ≥ 1`: the area of the sphere
`𝕊^{d-1}` of radius `sin r`, divided by the area of `𝕊^d`. -/
theorem spherePerimeter_sphericalCap (hd : 1 ≤ d) (e : Sph d) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    spherePerimeter (sphericalCap e r) =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d * Real.sin r ^ (d - 1)) :=
  (spherePerimeter_sphericalCap_le_value hd e hr).antisymm (le_spherePerimeter_sphericalCap hd e hr)

end AnalysisToolkit
