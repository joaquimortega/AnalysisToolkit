/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import AnalysisToolkit.Disc.Area
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-!
# The area of the hyperbolic plane in the disc, and the area of a hyperbolic disc

The hyperbolic plane is `UpperHalfPlane` with the Poincaré metric of curvature `-1`. Read in the
disc by the Cayley transform, its area is `4` times `AnalysisToolkit.hyperbolicArea`, the measure
`dA(z) / (1 - |z|²)²` of the disc, and the hyperbolic disc of radius `r` has area
`2π (cosh r - 1)`.

## Main results

* `map_riemannianVolume_upperHalfPlane_eq`: the area in the disc.
* `riemannianVolume_upperHalfPlane_ball`: the area of a disc.
* `volume_univ_upperHalfPlane`: the total area is infinite.

**Provenance.** MR4929479, `Monotonicity/Isoperimetric/HyperbolicArea.lean`. Changes: the measure of
the disc is `hyperbolicArea`, whose area of a hyperbolic disc replaces the integral in polar
coordinates.
-/

public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

/-- The imaginary part of the point that the disc coordinate centred at `i` sends to `w`. -/
private theorem im_inv_discCoordinate_I {w : ℂ} (hw : w ≠ 1) :
    (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) / (1 - w)).im =
      (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have : Complex.normSq (1 - w) ≠ 0 := (Complex.normSq_pos.2 (sub_ne_zero.2 hw.symm)).ne'
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [UpperHalfPlane.coe_I, Complex.conj_I, Complex.div_im, ← sub_div]
  congr 1
  simp only [neg_mul, sub_neg_eq_add, Complex.add_im, Complex.I_im, Complex.mul_im, Complex.I_re,
    zero_mul, one_mul, zero_add, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
    zero_sub, Complex.sub_im, Complex.one_im, mul_neg, neg_neg, Complex.normSq_apply]
  ring

/-- The density of the hyperbolic area in the disc: the Jacobian of the inverse Cayley transform
times the density `1 / (Im z)²`. -/
private theorem enorm_deriv_sq_mul_density {w : ℂ} (hw : ‖w‖ < 1) :
    ‖((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) / (1 - w) ^ 2‖ₑ ^ 2 *
        (((1 / ‖(((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) /
          (1 - w)).im‖₊) ^ 2 : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2) := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    simp at hw
  have h1w : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1.symm)
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h2I : (UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) = 2 * Complex.I := by
    rw [UpperHalfPlane.coe_I, Complex.conj_I]
    ring
  rw [im_inv_discCoordinate_I hw1, h2I]
  set y := (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have h4 : (((1 / ‖y‖₊) ^ 2 : NNReal) : ℝ≥0∞) = ENNReal.ofReal ((1 / y) ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [Real.norm_of_nonneg hy0.le]
  rw [h4, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), hy]
  congr 1
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_I, Complex.norm_two]
  field_simp
  ring

/-- The area of a set of the upper half-plane whose image in the disc is `s`. -/
private theorem volume_preimage_discCoordinate {s : Set ℂ} (hs : MeasurableSet s) :
    volume (UpperHalfPlane.discCoordinate UpperHalfPlane.I ⁻¹' s) =
      ∫⁻ w in s ∩ Metric.ball 0 1, ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2) := by
  set c := UpperHalfPlane.discCoordinate UpperHalfPlane.I
  set e := UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I
  set φ : ℂ → ℂ := fun w ↦
    ((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) / (1 - w)
  have hsymm : ∀ (w : ℂ) (hw : ‖w‖ < 1),
      ((e.symm (.mk w hw) : UpperHalfPlane) : ℂ) = φ w ∧ c (e.symm (.mk w hw)) = w := fun w hw ↦
    ⟨UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply _ _,
      UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm _ _⟩
  have himage : UpperHalfPlane.coe '' (c ⁻¹' s) = φ '' (s ∩ Metric.ball 0 1) := by
    have hcoe : UpperHalfPlane.coe = φ ∘ c := funext fun τ ↦ by
      have h := UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply UpperHalfPlane.I (e τ)
      rwa [e.symm_apply_apply, UpperHalfPlane.coe_discCoordinateHomeomorph_apply] at h
    rw [hcoe, image_comp, image_preimage_eq_inter_range, UpperHalfPlane.range_discCoordinate]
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
  have hderiv : ∀ w ∈ s ∩ Metric.ball (0 : ℂ) 1, HasDerivAt φ
      (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) / (1 - w) ^ 2) w :=
    fun w hw ↦ UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm UpperHalfPlane.I (hne w hw)
  rw [UpperHalfPlane.volume_eq_lintegral, himage,
    TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun w hw ↦ (hderiv w hw).differentiableAt) (hs.inter measurableSet_ball) hinj]
  refine setLIntegral_congr_fun (hs.inter measurableSet_ball) fun w hw ↦ ?_
  rw [(hderiv w hw).deriv]
  exact enorm_deriv_sq_mul_density (mem_ball_zero_iff.1 hw.2)

/-- The area of the upper half-plane, read in the disc by the Cayley transform, is `4` times the
hyperbolic area `dA(z) / (1 - |z|²)²`. -/
theorem map_riemannianVolume_upperHalfPlane_eq :
    (riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane).map
        (UpperHalfPlane.discCoordinate UpperHalfPlane.I) =
      4 • hyperbolicArea := by
  ext s hs
  have hmeas : Measurable (UpperHalfPlane.discCoordinate UpperHalfPlane.I) :=
    (UpperHalfPlane.continuous_discCoordinate _).measurable
  rw [Measure.map_apply hmeas hs, UpperHalfPlane.riemannianVolume_eq_volume,
    volume_preimage_discCoordinate hs, smul_apply, hyperbolicArea,
    withDensity_apply _ hs, Measure.restrict_restrict hs, nsmul_eq_mul, Nat.cast_ofNat,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_ball) fun w _ ↦ ?_
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow, div_eq_mul_inv]

/-- **The area of a hyperbolic disc** of radius `r` is `2π (cosh r - 1)`. -/
theorem riemannianVolume_upperHalfPlane_ball (o : UpperHalfPlane) {r : ℝ} (hr : 0 ≤ r) :
    riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane (Metric.ball o r) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ)
    UpperHalfPlane.I o
  -- In the disc, the ball centred at `i` is the disc of radius `r / 2` for `|dz| / (1 - |z|²)`.
  have hdisc : {w ∈ Metric.ball (0 : ℂ) 1 | TauCeti.hyperbolicDist w 0 < r / 2} =
      Metric.ball 0 (Real.tanh (r / 2)) := by
    have key : ∀ w : ℂ, ‖w‖ < 1 → (TauCeti.hyperbolicDist w 0 < r / 2 ↔
        ‖w‖ < Real.tanh (r / 2)) := fun w hw ↦ by
      rw [TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh (by simp) hw,
        TauCeti.pseudoHyperbolicExpr_zero_right]
    ext w
    change w ∈ Metric.ball 0 1 ∧ _ ↔ _
    rw [mem_ball_zero_iff, mem_ball_zero_iff]
    exact ⟨fun h ↦ (key w h.1).1 h.2,
      fun h ↦ ⟨h.trans (Real.tanh_lt_one _), (key w (h.trans (Real.tanh_lt_one _))).2 h⟩⟩
  have hball : Metric.ball UpperHalfPlane.I r =
      UpperHalfPlane.discCoordinate UpperHalfPlane.I ⁻¹'
        {w ∈ Metric.ball (0 : ℂ) 1 | TauCeti.hyperbolicDist w 0 < r / 2} := by
    rw [hdisc]
    ext τ
    rw [mem_preimage, mem_ball_zero_iff]
    exact UpperHalfPlane.mem_ball_iff_norm_discCoordinate_lt
  have hmeas : Measurable (UpperHalfPlane.discCoordinate UpperHalfPlane.I) :=
    (UpperHalfPlane.continuous_discCoordinate _).measurable
  have hm : MeasurableSet
      {w ∈ Metric.ball (0 : ℂ) 1 | TauCeti.hyperbolicDist w 0 < r / 2} := by
    rw [hdisc]
    exact measurableSet_ball
  rw [← Metric.smul_ball, UpperHalfPlane.riemannianVolume_eq_volume, measure_smul, hball,
    ← UpperHalfPlane.riemannianVolume_eq_volume,
    ← Measure.map_apply hmeas hm, map_riemannianVolume_upperHalfPlane_eq,
    smul_apply, hyperbolicArea_setOf_hyperbolicDist_lt (by simp) (by positivity),
    nsmul_eq_mul, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : Real.cosh r = 1 + 2 * Real.sinh (r / 2) ^ 2 := by
    have h := Real.cosh_two_mul (r / 2)
    rw [mul_div_cancel₀ r two_ne_zero, Real.cosh_sq] at h
    linarith
  rw [h4]
  ring

/-- The total area of the hyperbolic plane is infinite. -/
theorem volume_univ_upperHalfPlane : volume (univ : Set UpperHalfPlane) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  have hc : (1 : ℝ) ≤ 1 + c := le_add_of_nonneg_right c.coe_nonneg
  refine le_trans ?_ (measure_mono (subset_univ
    (Metric.ball UpperHalfPlane.I (Real.arcosh (1 + c)))))
  rw [← UpperHalfPlane.riemannianVolume_eq_volume,
    riemannianVolume_upperHalfPlane_ball _ (Real.arcosh_nonneg hc), Real.cosh_arcosh hc,
    add_sub_cancel_left, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_left c.coe_nonneg (by linarith [Real.two_le_pi]))

end AnalysisToolkit.Isoperimetry
