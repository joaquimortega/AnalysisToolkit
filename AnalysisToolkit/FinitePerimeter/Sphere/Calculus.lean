/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Rotations
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Calculus on the sphere

The functions of class `C¹` on the sphere and their gradient, defined through the extension
`f(z/|z|)` of degree `0`, and the integration by parts.

## Main results

* `IsSphereC1 f`, `sphereGrad f`: the functions of class `C¹` and their gradient.
* `IsSphereC1.hasDerivAt_geodesic`: the derivative along the great circles.
* `IsSphereC1.integral_mul_sphereDiv`, `IsSphereC1.isSphereWeakGradient`: integration by parts; the
  gradient is the weak gradient.
* `integral_sphereDiv_eq_zero`: the divergence theorem on the sphere.

**Provenance.** MR4805837, `LinearStatistics/SphereCalculus.lean` and `SphereCalculus/Prelim.lean`
(same author, Apache-2.0); the radial projection is `NormedSpace.normalize`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

open SphereRotation

/-- The ambient space `ℝ^{d+1}` of `𝕊^d`. -/
local notation "Amb" d:max => EuclideanSpace ℝ (Fin (d + 1))

/-- The orthogonal group `O(d+1)`. -/
local notation "Rot" d:max => unitary (Amb d →L[ℝ] Amb d)

/-- The normalized Haar measure of `O(d+1)`. -/
local notation "haarRot" d:max => TauCeti.haarProb (Rot d)

variable {d : ℕ}

/-- The divergence `tr Dφ(z)` of a vector field. -/
private abbrev divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → E)
    (z : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)

/-- The extension `f(z/|z|)` of a function on the sphere, homogeneous of degree `0`; it is `0` at
the origin. -/
def sphereHomExt (f : Sph d → ℝ) (z : Amb d) : ℝ :=
  if h : z = 0 then 0 else f ⟨‖z‖⁻¹ • z, by simp [norm_smul, h]⟩

/-- The function `f` is of class `C¹` on the sphere. -/
def IsSphereC1 (f : Sph d → ℝ) : Prop :=
  ContDiffOn ℝ 1 (sphereHomExt f) {0}ᶜ

/-- The gradient of a function on the sphere: the gradient of `f(z/|z|)`. -/
def sphereGrad (f : Sph d → ℝ) (x : Sph d) : Amb d :=
  gradient (sphereHomExt f) x

/-- On the sphere the extension is the function. -/
theorem sphereHomExt_coe (f : Sph d → ℝ) (x : Sph d) : sphereHomExt f x = f x := by
  have hx : ‖(x : Amb d)‖ = 1 := by simp
  have h0 : (x : Amb d) ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  rw [sphereHomExt, dite_eq_right h0]
  congr 1
  exact Subtype.ext (by simp [hx])

/-- The extension is homogeneous of degree `0`. -/
theorem sphereHomExt_smul (f : Sph d → ℝ) {t : ℝ} (ht : 0 < t) (z : Amb d) :
    sphereHomExt f (t • z) = sphereHomExt f z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sphereHomExt, sphereHomExt, dite_eq_right (smul_ne_zero ht.ne' hz), dite_eq_right hz]
  congr 1
  refine Subtype.ext ?_
  -- the value of `sphereHomExt` at a nonzero point is taken at its normalisation
  change ‖t • z‖⁻¹ • t • z = ‖z‖⁻¹ • z
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  field_simp

/-- A `C¹` function has a differentiable extension. -/
theorem IsSphereC1.differentiableAt {f : Sph d → ℝ} (hf : IsSphereC1 f) {z : Amb d}
    (hz : z ≠ 0) : DifferentiableAt ℝ (sphereHomExt f) z :=
  (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The integral of the divergence of a `C¹` field with compact support vanishes. -/
private theorem integral_divergence_eq_zero [MeasurableSpace E] [BorelSpace E] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hc : HasCompactSupport Z) : ∫ x, divergence Z x = 0 := by
  have h : Integrable (fderiv ℝ Z) :=
    (hZ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  set T : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  change ∫ x, T (fderiv ℝ Z x) = 0 -- unfold `divergence`: it is the trace `T` of the derivative
  rw [T.integral_comp_comm h, TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hZ hc, map_zero]

/-- The divergence of a product. -/
private theorem divergence_fun_smul {f : E → ℝ} {Y : E → E} {z : E} (hf : DifferentiableAt ℝ f z)
    (hY : DifferentiableAt ℝ Y z) :
    divergence (fun w ↦ f w • Y w) z = f z * divergence Y z + fderiv ℝ f z (Y z) := by
  unfold divergence
  rw [fderiv_fun_smul hf hY, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
  exact congrArg _ (LinearMap.trace_smulRight _ _)

/-- The divergence of a `C¹` field is continuous on an open set. -/
private theorem continuousOn_divergence {Z : E → E} {s : Set E} (hs : IsOpen s)
    (hZ : ContDiffOn ℝ 1 Z s) : ContinuousOn (divergence Z) s :=
  (LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))).comp_continuousOn
      (hZ.continuousOn_fderiv_of_isOpen hs le_rfl)

/-- The divergence of a `C¹` field is continuous. -/
private theorem continuous_divergence_of_contDiff {Z : E → E} (hZ : ContDiff ℝ 1 Z) :
    Continuous (divergence Z) :=
  continuousOn_univ.1 (continuousOn_divergence isOpen_univ hZ.contDiffOn)

end Divergence

/-- The divergence on the sphere of a `C¹` field is continuous. -/
theorem continuous_sphereDiv {φ : Amb d → Amb d} (hφ : ContDiff ℝ 1 φ) :
    Continuous (sphereDiv φ) := by
  have h1 : Continuous fun x : Sph d ↦ divergence φ x :=
    (continuousOn_divergence isOpen_univ hφ.contDiffOn).comp_continuous continuous_subtypeVal
      fun _ ↦ mem_univ _
  have h2 : Continuous fun x : Sph d ↦ fderiv ℝ φ x x :=
    ((hφ.continuous_fderiv one_ne_zero).comp continuous_subtypeVal).clm_apply
      continuous_subtypeVal
  exact h1.sub (h2.inner continuous_subtypeVal)

/-- The radial projection fixes the sphere. -/
private theorem normalize_coe (x : Sph d) : NormedSpace.normalize (x : Amb d) = x :=
  NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)

/-- The radial projection `NormedSpace.normalize` is smooth away from the origin. Tau Ceti has
`NormedSpace.contDiffAt_normalize`, not compiled in the package store. -/
private theorem contDiffAt_normalize {n : ℕ∞ω} {z : Amb d} (hz : z ≠ 0) :
    ContDiffAt ℝ n NormedSpace.normalize z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- The derivative of the radial projection at a point of the sphere. -/
private theorem hasFDerivAt_normalize (x : Sph d) :
    HasFDerivAt NormedSpace.normalize (ContinuousLinearMap.id ℝ (Amb d) -
      (innerSL ℝ (x : Amb d)).smulRight (x : Amb d)) x := by
  have h1 : HasFDerivAt (fun z : Amb d ↦ ‖z‖) (innerSL ℝ (x : Amb d)) x := by
    have h := (hasStrictFDerivAt_norm_sq (x : Amb d)).hasFDerivAt.sqrt
      (by rw [norm_eq_of_mem_sphere]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _), norm_eq_of_mem_sphere] at h
    refine h.congr_fderiv ?_
    ext v
    simp
  have h2 : HasFDerivAt (fun z : Amb d ↦ ‖z‖⁻¹) (-innerSL ℝ (x : Amb d)) x := by
    have h := (hasDerivAt_inv (x := ‖(x : Amb d)‖)
      (by rw [norm_eq_of_mem_sphere]; exact one_ne_zero)).comp_hasFDerivAt (x : Amb d) h1
    refine h.congr_fderiv ?_
    simp
  refine (h2.smul (hasFDerivAt_id (x : Amb d))).congr_fderiv ?_
  ext v : 1
  simp [sub_eq_add_neg]

/-- A positive multiple of the surface measure gives the normalized one. -/
private theorem integral_normSphere_eq_zero {u : Sph d → ℝ}
    (h : ∫ x, u x ∂sphereMeasure d = 0) : ∫ x, u x ∂normSphereMeasure d = 0 := by
  rw [normSphereMeasure, integral_smul_measure, h, smul_zero]

/-- A field that is homogeneous of degree `0` has a divergence homogeneous of degree `-1`. -/
private theorem divergence_smul_of_homogeneous {W : Amb d → Amb d}
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z) {t : ℝ} (ht : 0 < t) (z : Amb d) :
    divergence W (t • z) = t⁻¹ * divergence W z := by
  have h1 : (fun y ↦ W (t • y)) = W := funext (hhom t ht)
  have h2 : fderiv ℝ W z = t • fderiv ℝ W (t • z) := by
    conv_lhs => rw [← h1]
    exact fderiv_comp_smul t
  rw [divergence, divergence, h2, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    inv_mul_cancel_left₀ ht.ne']

/-- A radial factor commutes with the divergence of a field normal to the radius. -/
private theorem divergence_comp_norm_sq_smul {χ : ℝ → ℝ} {W : Amb d → Amb d} {z : Amb d}
    (hχ : DifferentiableAt ℝ χ (‖z‖ ^ 2)) (hW : DifferentiableAt ℝ W z)
    (hperp : ⟪z, W z⟫_ℝ = 0) :
    divergence (fun y ↦ χ (‖y‖ ^ 2) • W y) z = χ (‖z‖ ^ 2) * divergence W z := by
  have hβ : HasFDerivAt (fun y : Amb d ↦ χ (‖y‖ ^ 2)) _ z :=
    hχ.hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  rw [divergence_fun_smul hβ.differentiableAt hW, hβ.fderiv]
  simp [hperp]

/-- The radial integral of a bump of `r²` about `r = 1` is positive. -/
private theorem integral_Ioi_pow_mul_bump_sq_pos (n : ℕ) (χ : ContDiffBump (1 : ℝ))
    (hχ : χ.rOut = 1 / 2) : 0 < ∫ r in Ioi (0 : ℝ), r ^ n * χ (r ^ 2) := by
  have hc : Continuous fun r : ℝ ↦ r ^ n * χ (r ^ 2) :=
    (continuous_pow _).mul (χ.continuous.comp (continuous_pow 2))
  have hsupp : HasCompactSupport fun r : ℝ ↦ r ^ n * χ (r ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun r hr ↦ ?_
    have h4 : (4 : ℝ) ≤ r ^ 2 := by
      rw [mem_Icc, ← abs_le, not_le] at hr
      nlinarith [sq_abs r]
    have : χ (r ^ 2) = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith), hχ]
      linarith
    simp [this]
  rw [setIntegral_pos_iff_support_of_nonneg_ae _
    (hc.integrable_of_hasCompactSupport hsupp).integrableOn]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (9 / 10 : ℝ) (11 / 10)) ?_)
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by norm_num)
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans (by norm_num) hr.1
    refine ⟨mul_ne_zero (pow_ne_zero _ hr0.ne') (χ.pos_of_mem_ball ?_).ne', hr0⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, hχ]
    constructor <;> nlinarith [hr.1, hr.2]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) ↦ ?_)
    exact mul_nonneg (pow_nonneg hr.le _) χ.nonneg

/-- A bump of `‖z‖²` about `1` with radius `1/2` vanishes near the origin. -/
private theorem eventuallyEq_zero_bump_norm_sq (χ : ContDiffBump (1 : ℝ)) (hχ : χ.rOut = 1 / 2) :
    (fun z : Amb d ↦ χ (‖z‖ ^ 2)) =ᶠ[𝓝 0] 0 := by
  have h : ∀ᶠ z : Amb d in 𝓝 0, ‖z‖ ^ 2 < 1 / 2 :=
    (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [h] with z hz
  refine χ.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith), hχ]
  linarith

/-- A radial cut-off about the sphere of a field of class `C¹` away from the origin is of class
`C¹`. -/
private theorem contDiff_bump_norm_sq_smul (χ : ContDiffBump (1 : ℝ)) (hχ : χ.rOut = 1 / 2)
    {W : Amb d → Amb d} (hW : ContDiffOn ℝ 1 W {0}ᶜ) :
    ContDiff ℝ 1 fun z ↦ χ (‖z‖ ^ 2) • W z := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0 : Amb d))).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_zero_bump_norm_sq χ hχ] with y hy
    simp [hy]
  · exact (χ.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt.smul
      (hW.contDiffAt (isOpen_compl_singleton.mem_nhds hz))

/-- A radial cut-off about the sphere has compact support. -/
private theorem hasCompactSupport_bump_norm_sq_smul (χ : ContDiffBump (1 : ℝ))
    (hχ : χ.rOut = 1 / 2) (W : Amb d → Amb d) :
    HasCompactSupport fun z ↦ χ (‖z‖ ^ 2) • W z := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) 2) fun z hz ↦ ?_
  have h2 : 2 < ‖z‖ := by simpa using hz
  have : χ (‖z‖ ^ 2) = 0 := by
    refine χ.zero_of_le_dist ?_
    have : (4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith), hχ]
    linarith
  simp [this]

/-- The divergence of a radial cut-off of a field normal to the radius. -/
private theorem divergence_bump_norm_sq_smul (χ : ContDiffBump (1 : ℝ)) (hχ : χ.rOut = 1 / 2)
    {W : Amb d → Amb d} (hW : ContDiffOn ℝ 1 W {0}ᶜ) (hperp : ∀ z, ⟪z, W z⟫_ℝ = 0) (z : Amb d) :
    divergence (fun y ↦ χ (‖y‖ ^ 2) • W y) z = χ (‖z‖ ^ 2) * divergence W z := by
  by_cases hz : z = 0
  · subst hz
    have hβ0 := eventuallyEq_zero_bump_norm_sq (d := d) χ hχ
    have h0 : (fun y ↦ χ (‖y‖ ^ 2) • W y) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hβ0] with y hy
      simp [hy]
    have h1 : χ (‖(0 : Amb d)‖ ^ 2) = 0 := hβ0.self_of_nhds
    rw [divergence, h0.fderiv_eq, h1]
    simp
  exact divergence_comp_norm_sq_smul
    ((χ.contDiff (n := 1)).differentiable one_ne_zero _)
    ((hW.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hz))
    (hperp z)

/-- Polar coordinates: the integral of the divergence of a radial cut-off of a field homogeneous
of degree `0` is a radial integral times the integral over the sphere. -/
private theorem integral_divergence_bump_norm_sq_smul (hd : 0 < d) (χ : ContDiffBump (1 : ℝ))
    (hχ : χ.rOut = 1 / 2) {W : Amb d → Amb d} (hW : ContDiffOn ℝ 1 W {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z) (hperp : ∀ z, ⟪z, W z⟫_ℝ = 0) :
    ∫ z, divergence (fun y ↦ χ (‖y‖ ^ 2) • W y) z =
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * χ (r ^ 2)) *
        ∫ x : Sph d, divergence W x ∂sphereMeasure d := by
  set Z : Amb d → Amb d := fun z ↦ χ (‖z‖ ^ 2) • W z with hZdef
  have hZint : Integrable (divergence Z) := by
    refine (continuous_divergence_of_contDiff
      (contDiff_bump_norm_sq_smul χ hχ hW)).integrable_of_hasCompactSupport ?_
    refine ((hasCompactSupport_bump_norm_sq_smul χ hχ W).fderiv ℝ).comp_left
      (g := fun L : Amb d →L[ℝ] Amb d ↦
        LinearMap.trace ℝ (Amb d) (L : Amb d →ₗ[ℝ] Amb d)) ?_
    simp
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hZint]
  set k : ℕ := Module.finrank ℝ (Amb d) - 1 with hk
  have hkd : k = d := by simp [hk]
  have hin : ∀ u : Sph d, (∫ r in Ioi (0 : ℝ), r ^ k • divergence Z (r • (u : Amb d))) =
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * χ (r ^ 2)) * divergence W u := by
    intro u
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hpow : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hnorm : ‖r • (u : Amb d)‖ = r := by simp [norm_smul, abs_of_pos hr]
    simp only [hZdef, divergence_bump_norm_sq_smul χ hχ hW hperp, hnorm,
      divergence_smul_of_homogeneous hhom hr, smul_eq_mul, hkd, hpow]
    field_simp
  simp only [hin]
  rw [integral_const_mul]

/-- The integral over the sphere of the divergence of a field homogeneous of degree `0` and
normal to the radius vanishes. -/
private theorem integral_divergence_sphere_eq_zero {W : Amb d → Amb d}
    (hW : ContDiffOn ℝ 1 W {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z)
    (hperp : ∀ z, ⟪z, W z⟫_ℝ = 0) :
    ∫ x : Sph d, divergence W x ∂sphereMeasure d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- in dimension one the field vanishes away from the origin
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    have h0 : W =ᶠ[𝓝 (x : Amb 0)] fun _ ↦ 0 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere x)] with z hz
      exact eq_zero_of_inner_eq_zero_of_dim_zero hz (by rw [real_inner_comm, hperp])
    simp [divergence, h0.fderiv_eq]
  -- the cut-off field has compact support, so the integral of its divergence vanishes
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have h0 := integral_divergence_eq_zero (contDiff_bump_norm_sq_smul χ rfl hW)
    (hasCompactSupport_bump_norm_sq_smul χ rfl W)
  rw [integral_divergence_bump_norm_sq_smul hd χ rfl hW hhom hperp] at h0
  exact (mul_eq_zero.1 h0).resolve_left (integral_Ioi_pow_mul_bump_sq_pos _ χ rfl).ne'

/-- The trace of a continuous operator of rank one. -/
private theorem trace_clm_smulRight (c : Amb d →L[ℝ] ℝ) (v : Amb d) :
    LinearMap.trace ℝ (Amb d) (c.smulRight v : Amb d →ₗ[ℝ] Amb d) = c v :=
  LinearMap.trace_smulRight (c : Amb d →ₗ[ℝ] ℝ) v

/-- The gradient is tangent. -/
theorem inner_sphereGrad_self (f : Sph d → ℝ) (x : Sph d) :
    ⟪sphereGrad f x, (x : Amb d)⟫_ℝ = 0 := by
  by_cases h : DifferentiableAt ℝ (sphereHomExt f) x
  · rw [sphereGrad, inner_gradient_left]
    have h1 : HasDerivAt (fun s : ℝ ↦ sphereHomExt f (s • (x : Amb d)))
        (fderiv ℝ (sphereHomExt f) x x) 1 := by
      have hl : HasDerivAt (fun s : ℝ ↦ s • (x : Amb d)) (x : Amb d) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const (x : Amb d)
      have h' : HasFDerivAt (sphereHomExt f) (fderiv ℝ (sphereHomExt f) x) ((1 : ℝ) • (x : Amb d))
          := by
        rw [one_smul]
        exact h.hasFDerivAt
      exact h'.comp_hasDerivAt 1 hl
    have h2 : HasDerivAt (fun s : ℝ ↦ sphereHomExt f (s • (x : Amb d))) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (sphereHomExt f (x : Amb d))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds zero_lt_one] with s hs
      exact sphereHomExt_smul f hs _
    exact h1.unique h2
  · rw [sphereGrad, gradient_eq_zero_of_not_differentiableAt h, inner_zero_left]

/-- A `C¹` function is continuous. -/
theorem IsSphereC1.continuous {f : Sph d → ℝ} (hf : IsSphereC1 f) : Continuous f := by
  have h : Continuous fun x : Sph d ↦ sphereHomExt f x :=
    hf.continuousOn.comp_continuous continuous_subtypeVal ne_zero_of_mem_unit_sphere
  simpa only [sphereHomExt_coe] using h

/-- The gradient of a `C¹` function is continuous. -/
theorem IsSphereC1.continuous_sphereGrad {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    Continuous (sphereGrad f) := by
  have h : ContinuousOn (fderiv ℝ (sphereHomExt f)) {0}ᶜ :=
    hf.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
  exact (InnerProductSpace.toDual ℝ (Amb d)).symm.continuous.comp
    (h.comp_continuous continuous_subtypeVal ne_zero_of_mem_unit_sphere)

/-- On the two points of `𝕊^0` the divergence of every field is zero. -/
theorem sphereDiv_of_dim_zero (φ : Amb 0 → Amb 0) (x : Sph 0) : sphereDiv φ x = 0 := by
  set L := fderiv ℝ φ x
  have h : L = (innerSL ℝ (x : Amb 0)).smulRight (L x) := by
    ext1 v
    have hv : v = ⟪(x : Amb 0), v⟫_ℝ • (x : Amb 0) := by
      refine sub_eq_zero.1
        (eq_zero_of_inner_eq_zero_of_dim_zero (ne_zero_of_mem_unit_sphere x) ?_)
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
        real_inner_comm v]
      ring
    conv_lhs => rw [hv, map_smul]
    rfl
  have h1 : LinearMap.trace ℝ (Amb 0) (L : Amb 0 →ₗ[ℝ] Amb 0) = ⟪(x : Amb 0), L x⟫_ℝ := by
    conv_lhs => rw [h]
    exact trace_clm_smulRight _ _
  rw [sphereDiv, h1, real_inner_comm, sub_self]

/-- On the two points of `𝕊^0` every function has total variation zero. -/
theorem sphereTotalVariation_of_dim_zero (f : Sph 0 → ℝ) : sphereTotalVariation f = 0 := by
  simp [sphereTotalVariation, sphereDiv_of_dim_zero]

/-- The derivative along the geodesic `t ↦ g γ(t)`. -/
theorem IsSphereC1.hasDerivAt_geodesic {f : Sph d → ℝ} (hf : IsSphereC1 f) (g : Rot d) (t : ℝ) :
    HasDerivAt (fun s ↦ f (g • greatCirclePoint d s))
      ⟪sphereGrad f (g • greatCirclePoint d t), (g : Amb d →L[ℝ] Amb d) (greatCircleTangent d t)⟫_ℝ
          t := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [eq_zero_of_inner_eq_zero_of_dim_zero (ne_zero_of_mem_unit_sphere _)
      (inner_sphereGrad_self f _), inner_zero_left]
    exact hasDerivAt_const t (f (g • greatCirclePoint 0 0))
  set A : Amb d →L[ℝ] Amb d := (g : Amb d →L[ℝ] Amb d)
  have h1 : HasDerivAt (fun s : ℝ ↦ (greatCirclePoint d s : Amb d)) (greatCircleTangent d t) t := by
    simp only [coe_greatCirclePoint hd, greatCircleTangent]
    exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  have h2 : HasDerivAt (fun s : ℝ ↦ A (greatCirclePoint d s)) (A (greatCircleTangent d t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasFDerivAt (sphereHomExt f) (fderiv ℝ (sphereHomExt f) (g • greatCirclePoint d t : Sph
      d))
      (A (greatCirclePoint d t)) :=
    (hf.differentiableAt (ne_zero_of_mem_unit_sphere (g • greatCirclePoint d t))).hasFDerivAt
  rw [sphereGrad, inner_gradient_left]
  refine (h3.comp_hasDerivAt t h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact (sphereHomExt_coe f (g • greatCirclePoint d s)).symm

/-- **Integration by parts** on the sphere, for a function and a tangent field of class `C¹`. -/
theorem IsSphereC1.integral_mul_sphereDiv {f : Sph d → ℝ} (hf : IsSphereC1 f) {φ : Amb d → Amb d}
    (hφ1 : ContDiff ℝ 1 φ) (ht : IsSphereTangent φ) :
    ∫ x, f x * sphereDiv φ x ∂normSphereMeasure d =
      -∫ x, ⟪sphereGrad f x, φ x⟫_ℝ ∂normSphereMeasure d := by
  set W : Amb d → Amb d := fun z ↦ sphereHomExt f z • φ (NormedSpace.normalize z) with hWdef
  have hW : ContDiffOn ℝ 1 W {0}ᶜ :=
    hf.smul fun z hz ↦ (hφ1.contDiffAt.comp z (contDiffAt_normalize hz)).contDiffWithinAt
  have hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z := fun t ht' z ↦ by
    simp only [hWdef, sphereHomExt_smul f ht', NormedSpace.normalize_smul_of_pos ht']
  have hperp : ∀ z, ⟪z, W z⟫_ℝ = 0 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have h := ht ⟨NormedSpace.normalize z, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize
        hz)⟩
    -- `h` lives on the point of the subtype; state it for its value
    change ⟪φ (NormedSpace.normalize z), NormedSpace.normalize z⟫_ℝ = 0 at h
    rw [NormedSpace.normalize, inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h
    have h' := h.resolve_left hz
    rw [← NormedSpace.normalize] at h'
    simp only [hWdef, inner_smul_right]
    rw [real_inner_comm, h', mul_zero]
  have hdivW : ∀ x : Sph d, divergence W x =
      f x * sphereDiv φ x + ⟪sphereGrad f x, φ x⟫_ℝ := by
    intro x
    have hF := (hf.differentiableAt (ne_zero_of_mem_unit_sphere x)).hasFDerivAt
    have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (NormedSpace.normalize (x : Amb d)) := by
      rw [normalize_coe]
      exact (hφ1.differentiable one_ne_zero _).hasFDerivAt
    have hW' : HasFDerivAt W _ (x : Amb d) := hF.smul (hφ'.comp _ (hasFDerivAt_normalize x))
    have hc : (fderiv ℝ φ x).comp ((innerSL ℝ (x : Amb d)).smulRight (x : Amb d)) =
        (innerSL ℝ (x : Amb d)).smulRight (fderiv ℝ φ x x) := by
      ext v : 1
      simp
    rw [sphereDiv, sphereGrad, inner_gradient_left]
    simp only [divergence]
    rw [hW'.fderiv, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hc]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_sub, map_add, map_sub, map_smul, trace_clm_smulRight,
      smul_eq_mul, sphereHomExt_coe, normalize_coe, innerSL_apply_apply,
          real_inner_comm (x : Amb d)]
  have h0 := integral_normSphere_eq_zero
    (integral_divergence_sphere_eq_zero hW hhom hperp)
  simp only [hdivW] at h0
  have h1 : Integrable (fun x : Sph d ↦ f x * sphereDiv φ x) (normSphereMeasure d) :=
    (hf.continuous.mul (continuous_sphereDiv hφ1)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 : Integrable (fun x : Sph d ↦ ⟪sphereGrad f x, φ x⟫_ℝ) (normSphereMeasure d) :=
    (hf.continuous_sphereGrad.inner
      (hφ1.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_add h1 h2] at h0
  linarith

/-- The gradient of a `C¹` function is its weak gradient. -/
theorem IsSphereC1.isSphereWeakGradient {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    IsSphereWeakGradient f (sphereGrad f) :=
  ⟨hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _),
    hf.continuous_sphereGrad.integrable_of_hasCompactSupport (.of_compactSpace _),
    inner_sphereGrad_self f, fun _ hφ ht ↦
      hf.integral_mul_sphereDiv (hφ.of_le (by exact_mod_cast le_top)) ht⟩

/-- **The divergence theorem** on the sphere: the integral over the sphere of the divergence of a
tangent field of class `C¹` vanishes. -/
theorem integral_sphereDiv_eq_zero {φ : Amb d → Amb d} (hφ : ContDiff ℝ 1 φ)
    (ht : IsSphereTangent φ) : ∫ x, sphereDiv φ x ∂normSphereMeasure d = 0 := by
  have hev (z : Amb d) (hz : z ≠ 0) :
      sphereHomExt (fun _ : Sph d ↦ (1 : ℝ)) =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w (hw : w ≠ 0)
    rw [sphereHomExt, dite_eq_right hw]
  have h1 : IsSphereC1 fun _ : Sph d ↦ (1 : ℝ) := fun z hz ↦
    (contDiffAt_const.congr_of_eventuallyEq (hev z hz)).contDiffWithinAt
  have h2 (x : Sph d) : sphereGrad (fun _ : Sph d ↦ (1 : ℝ)) x = 0 := by
    rw [sphereGrad, (hev x (ne_zero_of_mem_unit_sphere x)).gradient_eq, gradient_fun_const]
  simpa [h2] using h1.integral_mul_sphereDiv hφ ht

end AnalysisToolkit
