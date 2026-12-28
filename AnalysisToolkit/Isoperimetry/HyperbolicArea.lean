/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import AnalysisToolkit.Complex.Polar

/-!
# The area of the hyperbolic plane in the disc

The area of the upper half-plane is `4π` times the hyperbolic measure of the disc, and the
hyperbolic disc of radius `r` has area `2π (cosh r - 1)`.

The first is a change of variables with the inverse Cayley transform; the second is an integral in
polar coordinates for the disc centred at `i`, moved by the isometries.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

/-- The hyperbolic measure `dm = π⁻¹ (1 - |z|²)⁻² dx dy` on the unit disc `𝔻`. It is `0` outside
the disc. -/
noncomputable def discMeasure : Measure ℂ :=
  (volume.restrict (Metric.ball 0 1)).withDensity
    fun z ↦ ENNReal.ofReal (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)⁻¹


/-- The area of a set of the upper half-plane whose image in the disc is `s`. -/
private theorem volume_preimage_discCoordinate {s : Set ℂ} (hs : MeasurableSet s) :
    volume (UpperHalfPlane.discCoordinate UpperHalfPlane.I ⁻¹' s) =
      ∫⁻ w in s ∩ Metric.ball 0 1, ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2) := by
  set c := UpperHalfPlane.discCoordinate UpperHalfPlane.I
  set e := UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I
  set φ : ℂ → ℂ := fun w ↦
    ((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) / (1 - w) with hφ
  have hsymm : ∀ (w : ℂ) (hw : ‖w‖ < 1),
      ((e.symm (.mk w hw) : UpperHalfPlane) : ℂ) = φ w ∧ c (e.symm (.mk w hw)) = w := fun w hw ↦
    ⟨UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply _ _,
      UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm _ _⟩
  have himage : UpperHalfPlane.coe '' (c ⁻¹' s) = φ '' (s ∩ Metric.ball 0 1) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have h1 := UpperHalfPlane.norm_discCoordinate_lt_one UpperHalfPlane.I τ
      refine ⟨c τ, ⟨hτ, mem_ball_zero_iff.2 h1⟩, ?_⟩
      rw [← (hsymm (c τ) h1).1]
      have h2 : Complex.UnitDisc.mk (c τ) h1 = e τ :=
        Complex.UnitDisc.coe_injective
          (UpperHalfPlane.coe_discCoordinateHomeomorph_apply _ _).symm
      rw [h2, e.symm_apply_apply]
    · rintro ⟨w, ⟨hws, hw⟩, rfl⟩
      rw [mem_ball_zero_iff] at hw
      refine ⟨e.symm (.mk w hw), ?_, (hsymm w hw).1⟩
      rwa [mem_preimage, (hsymm w hw).2]
  have hne : ∀ w ∈ s ∩ Metric.ball (0 : ℂ) 1, w ≠ 1 := by
    rintro w ⟨-, hw⟩ rfl
    simp at hw
  have hinj : InjOn φ (s ∩ Metric.ball 0 1) := by
    intro v hv w hw hvw
    have hv1 := mem_ball_zero_iff.1 hv.2
    have hw1 := mem_ball_zero_iff.1 hw.2
    have h : e.symm (.mk v hv1) = e.symm (.mk w hw1) := by
      apply UpperHalfPlane.coe_injective
      rw [(hsymm v hv1).1, (hsymm w hw1).1, hvw]
    rw [← (hsymm v hv1).2, ← (hsymm w hw1).2, h]
  set d : ℂ → ℂ := fun w ↦
    ((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) / (1 - w) ^ 2 with hd
  have hderiv : ∀ w ∈ s ∩ Metric.ball (0 : ℂ) 1, HasFDerivWithinAt φ
      ((ContinuousLinearMap.toSpanSingleton ℂ (d w)).restrictScalars ℝ)
      (s ∩ Metric.ball 0 1) w := fun w hw ↦
    ((UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm UpperHalfPlane.I
      (hne w hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [UpperHalfPlane.volume_eq_lintegral, himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.inter measurableSet_ball)
      hderiv hinj]
  refine setLIntegral_congr_fun (hs.inter measurableSet_ball) fun w hw ↦ ?_
  have hw1 := mem_ball_zero_iff.1 hw.2
  have h1w : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne w hw).symm)
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ (d w)).restrictScalars ℝ).det =
      Complex.normSq (d w) := by
    change LinearMap.det ((LinearMap.toSpanSingleton ℂ ℂ (d w)).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    congr 1
    rw [show LinearMap.toSpanSingleton ℂ ℂ (d w) = d w • LinearMap.id by
      ext; simp, LinearMap.det_smul, finrank_self, pow_one, LinearMap.det_id, mul_one]
  have hnd : Complex.normSq (d w) = 4 / ‖1 - w‖ ^ 4 := by
    have h2 : (UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) =
        2 * Complex.I := by
      rw [UpperHalfPlane.coe_I, Complex.conj_I]
      ring
    rw [Complex.normSq_eq_norm_sq, hd]
    simp only [h2, norm_div, norm_mul, norm_pow, Complex.norm_I, Complex.norm_two]
    ring
  have him : (φ w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    have : Complex.normSq (1 - w) ≠ 0 := by
      rw [Complex.normSq_eq_norm_sq]
      positivity
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hφ]
    simp only [UpperHalfPlane.coe_I, Complex.conj_I, Complex.div_im, ← sub_div]
    congr 1
    simp only [neg_mul, sub_neg_eq_add, Complex.add_im, Complex.I_im, Complex.mul_im, Complex.I_re,
      zero_mul, one_mul, zero_add, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
      zero_sub, Complex.sub_im, Complex.one_im, mul_neg, neg_neg, Complex.normSq_apply]
    ring
  have him0 : 0 < (φ w).im := by
    rw [him]
    positivity
  have h4 : (((1 / ‖(φ w).im‖₊) ^ 2 : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal ((1 / (φ w).im) ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [Real.norm_of_nonneg him0.le]
  rw [hdet, hnd, abs_of_nonneg (by positivity), h4, ← ENNReal.ofReal_mul (by positivity), him]
  congr 1
  field_simp

/-- The hyperbolic measure of the disc is the image of the area of the upper half-plane, divided by
`4π`, under the Cayley transform. -/
theorem map_riemannianVolume_upperHalfPlane_eq :
    (riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane).map
        (UpperHalfPlane.discCoordinate UpperHalfPlane.I) =
      ENNReal.ofReal (4 * Real.pi) • discMeasure := by
  ext s hs
  have hmeas : Measurable (UpperHalfPlane.discCoordinate UpperHalfPlane.I) :=
    (UpperHalfPlane.continuous_discCoordinate _).measurable
  rw [Measure.map_apply hmeas hs, UpperHalfPlane.riemannianVolume_eq_volume,
    volume_preimage_discCoordinate hs, smul_apply, smul_eq_mul, discMeasure,
    withDensity_apply _ hs, Measure.restrict_restrict hs, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_ball) fun w _ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_inv]
  field_simp

/-- The hyperbolic measure of the Euclidean disc of radius `t < 1`. -/
private theorem discMeasure_ball {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    discMeasure (Metric.ball 0 t) = ENNReal.ofReal (t ^ 2 / (1 - t ^ 2)) := by
  have hpos : ∀ x ∈ Icc 0 t, 0 < 1 - x ^ 2 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  set F : ℝ → ℝ := fun x ↦ (Real.pi * (1 - x ^ 2) ^ 2)⁻¹ with hF
  have hcont : ContinuousOn (fun x ↦ x * F x) (Icc 0 t) := by
    refine continuousOn_id.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_)
    have := hpos x hx
    positivity
  have hint : ∫ x in (0 : ℝ)..t, x * F x = t ^ 2 / (1 - t ^ 2) / (2 * Real.pi) := by
    have hd : ∀ x ∈ uIcc 0 t,
        HasDerivAt (fun x ↦ (2 * Real.pi)⁻¹ * (1 - x ^ 2)⁻¹) (x * F x) x := by
      intro x hx
      rw [uIcc_of_le ht0] at hx
      have h1 := (hpos x hx).ne'
      refine ((((hasDerivAt_pow 2 x).const_sub 1).inv h1).const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
      simp only [hF]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht0]))]
    have h1 := (hpos t ⟨ht0, le_rfl⟩).ne'
    field_simp
    ring
  have hsub : Metric.ball (0 : ℂ) t ∩ Metric.ball 0 1 = Metric.ball 0 t :=
    inter_eq_left.2 (Metric.ball_subset_ball ht.le)
  have hpolar := AnalysisToolkit.setLIntegral_ball_comp_norm_sub 0 t
    (F := fun x ↦ ENNReal.ofReal (F x)) (by fun_prop)
  simp only [sub_zero] at hpolar
  rw [discMeasure, withDensity_apply _ measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, hsub, hpolar]
  have hnn : ∀ x ∈ Ioo 0 t, 0 ≤ x * F x := fun x hx ↦ by
    have := hx.1
    have := hpos x ⟨hx.1.le, hx.2.le⟩
    positivity
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun x hx ↦
      (ENNReal.ofReal_mul (q := F x) hx.1.le).symm),
    ← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0, hint,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The area of a hyperbolic disc** of radius `r` is `2π (cosh r - 1)`. -/
theorem riemannianVolume_upperHalfPlane_ball (o : UpperHalfPlane) {r : ℝ} (hr : 0 ≤ r) :
    riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane (Metric.ball o r) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ)
    UpperHalfPlane.I o
  set t := Real.tanh (r / 2) with ht
  have ht0 : 0 ≤ t := by
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  have ht1 : t < 1 := Real.tanh_lt_one _
  have hball : Metric.ball UpperHalfPlane.I r =
      UpperHalfPlane.discCoordinate UpperHalfPlane.I ⁻¹' Metric.ball 0 t := by
    ext τ
    rw [mem_preimage, mem_ball_zero_iff]
    exact UpperHalfPlane.mem_ball_iff_norm_discCoordinate_lt
  have hmeas : Measurable (UpperHalfPlane.discCoordinate UpperHalfPlane.I) :=
    (UpperHalfPlane.continuous_discCoordinate _).measurable
  rw [← Metric.smul_ball, UpperHalfPlane.riemannianVolume_eq_volume, measure_smul, hball,
    ← UpperHalfPlane.riemannianVolume_eq_volume,
    ← Measure.map_apply hmeas measurableSet_ball, map_riemannianVolume_upperHalfPlane_eq,
    smul_apply, smul_eq_mul, discMeasure_ball ht0 ht1,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hc := (Real.cosh_pos (r / 2)).ne'
  have h1 : t ^ 2 / (1 - t ^ 2) = Real.sinh (r / 2) ^ 2 := by
    have h2 := Real.cosh_sq_sub_sinh_sq (r / 2)
    have h3 : 1 - t ^ 2 = (Real.cosh (r / 2) ^ 2)⁻¹ := by
      rw [ht, Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp
      linarith
    rw [h3, ht, Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp
  have h4 : Real.cosh r = 1 + 2 * Real.sinh (r / 2) ^ 2 := by
    have h := Real.cosh_two_mul (r / 2)
    rw [mul_div_cancel₀ r two_ne_zero, Real.cosh_sq] at h
    linarith
  rw [h1, h4]
  ring

end AnalysisToolkit.Isoperimetry
