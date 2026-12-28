/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula

/-!
# The area of the sphere in stereographic coordinates

The area of the unit sphere is `4π` times the spherical measure of the plane, and the spherical cap
of radius `r` has area `2π (1 - cos r)`.

Both come from the area formula for the inverse stereographic projection, which is conformal. A cap
is rotated to the south pole, where it is the image of a disc of the plane.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold RealInnerProductSpace EuclideanSpace

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

/-- The spherical measure `dm = π⁻¹ (1 + |z|²)⁻² dx dy` on `ℂ`, of total mass `1`. -/
noncomputable def sphericalMeasure : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹


attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The space `ℝ³`. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The embedding of `ℂ` as the horizontal plane of `ℝ³`. -/
private noncomputable def horizontal : ℂ →ₗᵢ[ℝ] E3 where
  toFun z := !₂[z.re, z.im, 0]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    change ‖(!₂[z.re, z.im, 0] : E3)‖ = ‖z‖
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_three]
    simp

/-- The north pole of the sphere, the centre of the projection. -/
private noncomputable def northPole : E3 := EuclideanSpace.single 2 1

/-- The inverse of the stereographic projection `x ↦ (x₀ + i x₁) / (1 - x₂)`. -/
private noncomputable def invStereo (z : ℂ) : E3 :=
  stereoInvFunAux northPole ((2 : ℝ) • horizontal z)

/-- The north pole is a unit vector. -/
private theorem norm_northPole : ‖northPole‖ = 1 := by simp [northPole]

/-- The horizontal plane is orthogonal to the axis through the north pole. -/
private theorem horizontal_mem (z : ℂ) : horizontal z ∈ (ℝ ∙ northPole)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, northPole,
    EuclideanSpace.inner_single_left]
  simp [horizontal]

/-- The formula for the inverse stereographic projection. -/
private theorem invStereo_eq (z : ℂ) :
    invStereo z = (1 + ‖z‖ ^ 2)⁻¹ • !₂[2 * z.re, 2 * z.im, ‖z‖ ^ 2 - 1] := by
  have h : ‖(2 : ℝ) • horizontal z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    rw [norm_smul, horizontal.norm_map, mul_pow]
    norm_num
  have h1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h2 : 4 * ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  rw [invStereo, stereoInvFunAux_apply, h]
  ext i
  fin_cases i <;>
    simp only [horizontal, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, northPole,
      smul_add, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, ne_eq, Fin.reduceEq,
      not_false_eq_true, PiLp.single_eq_of_ne, PiLp.single_eq_same, mul_zero, mul_one, add_zero,
      zero_add] <;>
    field_simp [h1, h2] <;> ring

/-- The inverse stereographic projection is of class `C¹`. -/
private theorem contDiff_invStereo : ContDiff ℝ 1 invStereo :=
  (contDiff_stereoInvFunAux (m := 1)).comp (horizontal.toContinuousLinearMap.contDiff.const_smul _)

/-- The inverse stereographic projection takes values in the unit sphere. -/
private theorem norm_invStereo (z : ℂ) : ‖invStereo z‖ = 1 := by
  have h1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, invStereo_eq, norm_smul, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, inv_pow]
  field_simp [h1]
  rw [h2]
  ring

/-- The stereographic projection, read in `ℝ³`. -/
private noncomputable def stereoProj (x : E3) : ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (1 - (x 2 : ℂ))

/-- The stereographic projection is a left inverse of `invStereo`. -/
private theorem stereoProj_invStereo (z : ℂ) : stereoProj (invStereo z) = z := by
  have h1 : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  have h2 : (1 : ℂ) - (((1 + ‖z‖ ^ 2)⁻¹ * (‖z‖ ^ 2 - 1) : ℝ) : ℂ) =
      2 / (1 + (‖z‖ : ℂ) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [stereoProj, invStereo_eq]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, smul_eq_mul]
  rw [h2]
  push_cast
  field_simp
  exact Complex.re_add_im z

/-- The inverse stereographic projection covers the sphere except the north pole. -/
private theorem range_invStereo : range invStereo = Metric.sphere (0 : E3) 1 \ {northPole} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨by simpa using norm_invStereo z, fun h ↦ ?_⟩
    have h2 := congr($(mem_singleton_iff.1 h) 2)
    have h1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    rw [invStereo_eq] at h2
    simp only [PiLp.smul_apply, Matrix.cons_val, smul_eq_mul, northPole, PiLp.single_eq_same] at h2
    field_simp at h2
    linarith
  · rintro ⟨hx, hN⟩
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
      have h := congr($(mem_sphere_zero_iff_norm.1 hx) ^ 2)
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at h
    have h2 : 1 - x 2 ≠ 0 := fun h ↦ by
      have h2 : x 2 = 1 := by linarith
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      refine hN (mem_singleton_iff.2 ?_)
      ext i
      fin_cases i <;> simp [northPole, h0, h1, h2]
    have hz : stereoProj x = ((x 0 / (1 - x 2) : ℝ) : ℂ) +
        ((x 1 / (1 - x 2) : ℝ) : ℂ) * Complex.I := by
      rw [stereoProj]
      push_cast
      ring
    have hre : (stereoProj x).re = x 0 / (1 - x 2) := by
      rw [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
      simp
    have him : (stereoProj x).im = x 1 / (1 - x 2) := by
      rw [hz, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    have ht : ‖stereoProj x‖ ^ 2 = (1 + x 2) / (1 - x 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      field_simp
      linear_combination hsum
    have h3 : 1 + (1 + x 2) / (1 - x 2) = 2 / (1 - x 2) := by
      field_simp
      ring
    refine ⟨stereoProj x, ?_⟩
    rw [invStereo_eq, ht, hre, him, h3]
    ext i
    fin_cases i <;>
      simp only [inv_div, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] <;>
      field_simp
    ring

/-- The area factor of the inverse stereographic projection is `(2 / (1 + |z|²))²`. -/
private theorem riemannianJacobian_invStereo (z : ℂ) :
    riemannianJacobian (I := 𝓘(ℝ, E3)) Complex.orthonormalBasisOneI.toBasis invStereo z =
      (2 / (1 + ‖z‖ ^ 2)) ^ 2 := by
  have hconf := inner_fderiv_stereoInvFunAux_two_smul norm_northPole horizontal horizontal_mem z
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) invStereo z
      (Complex.orthonormalBasisOneI.toBasis i)) =
      Matrix.diagonal fun _ ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2 := by
    ext i j
    rw [Matrix.gram_apply, mfderiv_eq_fderiv]
    refine (hconf _ _).trans ?_
    rw [OrthonormalBasis.coe_toBasis, Matrix.diagonal_apply,
      Complex.orthonormalBasisOneI.inner_eq_ite]
    split_ifs <;> simp
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_diagonal, Fin.prod_const,
    Real.sqrt_sq (by positivity)]

/-- The area of the sphere is the image of the measure with density `(2 / (1 + |z|²))²` under the
inverse stereographic projection. -/
private theorem map_invStereo :
    (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((2 / (1 + ‖z‖ ^ 2)) ^ 2)).map invStereo =
      (μHE[2]).restrict (Metric.sphere (0 : E3) 1) := by
  have h := Complex.orthonormalBasisOneI
    |>.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict_of_injOn
    (I := 𝓘(ℝ, E3)) (f := invStereo) (O := univ) (s := univ)
    isOpen_univ contDiff_invStereo.locallyLipschitz.locallyLipschitzOn
    MeasurableSet.univ.nullMeasurableSet subset_rfl
    (Function.LeftInverse.injective stereoProj_invStereo).injOn
  simp only [riemannianJacobian_invStereo, Measure.restrict_univ, image_univ,
    Complex.finrank_real_complex, range_invStereo] at h
  rw [h]
  refine Measure.restrict_congr_set (sdiff_null_ae_eq_self ?_)
  have := Measure.nullSingletonClass_hausdorff E3 (d := 2) two_pos
  simp [Measure.euclideanHausdorffMeasure_def]

/-- The density of the area of the sphere in stereographic coordinates, integrated on a disc. -/
private theorem withDensity_ball {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((2 / (1 + ‖z‖ ^ 2)) ^ 2))
        (Metric.ball 0 ϱ) = ENNReal.ofReal (4 * Real.pi * (ϱ ^ 2 / (1 + ϱ ^ 2))) := by
  have hc : Continuous fun y : ℝ ↦ (2 / (1 + y ^ 2)) ^ 2 :=
    (continuous_const.div (by fun_prop) fun y ↦ by positivity).pow 2
  have hint : IntegrableOn (fun z : ℂ ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) (Metric.ball 0 ϱ) :=
    ((hc.comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ϱ)).mono_set Metric.ball_subset_closedBall
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  congr 1
  have h : (Metric.ball (0 : ℂ) ϱ).indicator (fun z ↦ (2 / (1 + ‖z‖ ^ 2)) ^ 2) =
      fun z ↦ (Iio ϱ).indicator (fun y : ℝ ↦ (2 / (1 + y ^ 2)) ^ 2) ‖z‖ := by
    ext z
    simp [indicator]
  have h1 : (fun y : ℝ ↦ y ^ (finrank ℝ ℂ - 1) •
        (Iio ϱ).indicator (fun y : ℝ ↦ (2 / (1 + y ^ 2)) ^ 2) y) =
      (Iio ϱ).indicator fun y ↦ y * (2 / (1 + y ^ 2)) ^ 2 := by
    ext y
    simp [indicator, Complex.finrank_real_complex]
  have h2 : ∫ y in (0 : ℝ)..ϱ, y * (2 / (1 + y ^ 2)) ^ 2 =
      -2 / (1 + ϱ ^ 2) - -2 / (1 + 0 ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -2 / (1 + y ^ 2))
      (fun y _ ↦ ?_) ((continuous_id.mul hc).intervalIntegrable _ _)
    have hy : 1 + y ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const y (-2 : ℝ)).div ((hasDerivAt_pow 2 y).const_add 1) hy).congr_deriv ?_
    field_simp
    ring
  have hπ : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    simp [measureReal_def, Complex.volume_ball]
  rw [h, integral_fun_norm_addHaar volume ((Iio ϱ).indicator fun y : ℝ ↦ (2 / (1 + y ^ 2)) ^ 2),
    h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hϱ, h2, hπ, Complex.finrank_real_complex]
  have h3 : 1 + ϱ ^ 2 ≠ 0 := by positivity
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
  push_cast
  ring

/-- The area of the sphere in `ℝ³`, pulled back by the inverse stereographic projection. -/
private theorem euclideanHausdorffMeasure_inter_sphere {B : Set E3} (hB : MeasurableSet B) :
    μHE[2] (B ∩ Metric.sphere (0 : E3) 1) =
      (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((2 / (1 + ‖z‖ ^ 2)) ^ 2))
        (invStereo ⁻¹' B) := by
  rw [← Measure.restrict_apply hB, ← map_invStereo,
    Measure.map_apply contDiff_invStereo.continuous.measurable hB]

/-- The spherical measure is the image of the area of the unit sphere, divided by `4π`, under a
stereographic projection `x ↦ (x₀ + i x₁) / (1 - x₂)`. -/
theorem map_riemannianVolume_sphere_eq :
    (riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).map
        (fun x ↦ ((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) / (1 - (x.val 2 : ℂ))) =
      ENNReal.ofReal (4 * Real.pi) • sphericalMeasure := by
  have hP : Measurable stereoProj := by
    unfold stereoProj
    fun_prop
  change (riemannianVolume (𝓡 2) (Metric.sphere (0 : E3) 1)).map (stereoProj ∘ (↑)) = _
  rw [← Measure.map_map hP measurable_subtypeVal,
    map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure, ← map_invStereo,
    Measure.map_map hP contDiff_invStereo.continuous.measurable,
    show stereoProj ∘ invStereo = id from funext stereoProj_invStereo, Measure.map_id,
    sphericalMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext z
  have h : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- **The area of a spherical cap** of angular radius `r` is `2π (1 - cos r)`. -/
theorem riemannianVolume_sphere_cap (o : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ}
    (hr : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        {x | InnerProductGeometry.angle (o : EuclideanSpace ℝ (Fin 3)) x < r} =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
  have hB (a : E3) : MeasurableSet {y : E3 | InnerProductGeometry.angle a y < r} := by
    refine measurableSet_lt ?_ measurable_const
    unfold InnerProductGeometry.angle
    fun_prop
  -- The area is invariant under rotations: move the centre to the south pole.
  set S : E3 := -northPole with hS
  set e := (ℝ ∙ ((o : E3) - S))ᗮ.reflection
  have he : e o = S :=
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere o, hS, norm_neg, norm_northPole])
  have hrot : e.toIsometryEquiv ⁻¹'
        ({y | InnerProductGeometry.angle S y < r} ∩ Metric.sphere (0 : E3) 1) =
      {y | InnerProductGeometry.angle (o : E3) y < r} ∩ Metric.sphere (0 : E3) 1 := by
    ext y
    have h : InnerProductGeometry.angle S (e y) = InnerProductGeometry.angle (o : E3) y := by
      rw [← he]
      exact e.toLinearIsometry.angle_map _ _
    simp [h]
  have h1 : riemannianVolume (𝓡 2) (Metric.sphere (0 : E3) 1)
        {x | InnerProductGeometry.angle (o : E3) x < r} =
      (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((2 / (1 + ‖z‖ ^ 2)) ^ 2))
        (invStereo ⁻¹' {y | InnerProductGeometry.angle S y < r}) := by
    change riemannianVolume (𝓡 2) (Metric.sphere (0 : E3) 1)
      ((↑) ⁻¹' {y : E3 | InnerProductGeometry.angle (o : E3) y < r}) = _
    rw [← Measure.map_apply measurable_subtypeVal (hB _),
      map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure,
      Measure.restrict_apply (hB _), ← hrot, ← euclideanHausdorffMeasure_inter_sphere (hB _)]
    simp only [Measure.euclideanHausdorffMeasure_def, smul_apply,
      IsometryEquiv.hausdorffMeasure_preimage]
  have hpre : invStereo ⁻¹' {y | InnerProductGeometry.angle S y < r} =
      {z : ℂ | ‖z‖ ^ 2 * (1 + Real.cos r) < 1 - Real.cos r} := by
    ext z
    have h2 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hin : inner ℝ S (invStereo z) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
      rw [hS, inner_neg_left, northPole, EuclideanSpace.inner_single_left, invStereo_eq]
      simp only [Real.ringHom_apply, PiLp.smul_apply, Matrix.cons_val, smul_eq_mul, one_mul]
      ring
    have hmem : (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ h2]
        linarith
      · rw [div_le_one h2]
        linarith [sq_nonneg ‖z‖]
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, InnerProductGeometry.angle, hin, hS, norm_neg,
      norm_northPole, norm_invStereo, mul_one, div_one,
      ← Real.strictAntiOn_cos.lt_iff_gt ⟨hr, hrpi⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
      Real.cos_arccos hmem.1 hmem.2, lt_div_iff₀ h2]
    constructor <;> intro h <;> linarith
  rw [h1, hpre]
  rcases (Real.neg_one_le_cos r).eq_or_lt with hc | hc
  · -- The cap of radius `π` is the sphere without a point.
    have huniv : {z : ℂ | ‖z‖ ^ 2 * (1 + Real.cos r) < 1 - Real.cos r} = univ := by
      refine eq_univ_of_forall fun z ↦ ?_
      rw [mem_ofPred_eq, ← hc]
      norm_num
    rw [huniv, ← preimage_univ (f := invStereo),
      ← euclideanHausdorffMeasure_inter_sphere MeasurableSet.univ, univ_inter, ← hc,
      euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume finrank_euclideanSpace_fin,
      roundSphereVolume_two]
    congr 1
    ring
  have h3 : 0 < 1 + Real.cos r := by linarith
  have h4 : 0 ≤ (1 - Real.cos r) / (1 + Real.cos r) :=
    div_nonneg (sub_nonneg.2 (Real.cos_le_one r)) h3.le
  have hball : {z : ℂ | ‖z‖ ^ 2 * (1 + Real.cos r) < 1 - Real.cos r} =
      Metric.ball 0 (√((1 - Real.cos r) / (1 + Real.cos r))) := by
    ext z
    rw [mem_ofPred_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀ h3]
  rw [hball, withDensity_ball (Real.sqrt_nonneg _), Real.sq_sqrt h4]
  congr 1
  field_simp
  ring

/-- The area of the unit sphere is `4π`. -/
theorem riemannianVolume_sphere_univ :
    riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) univ =
      ENNReal.ofReal (4 * Real.pi) := by
  change riemannianVolume (𝓡 2) (Metric.sphere (0 : E3) 1) ((↑) ⁻¹' (univ : Set E3)) = _
  rw [← Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
    map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume finrank_euclideanSpace_fin,
    roundSphereVolume_two]

end AnalysisToolkit.Isoperimetry
