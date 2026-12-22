/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Hyperbolic
public import AnalysisToolkit.Complex.Polar
public import AnalysisToolkit.Sequences.Separated

/-!
# The hyperbolic area of the disc

## Main definitions

* `AnalysisToolkit.hyperbolicArea`: the measure `dA(z) / (1 - |z|²)²` on the unit disc, `dA` the
  Lebesgue measure (no factor `1/π` or `4`): the area of the metric `|dz| / (1 - |z|²)` of
  `TauCeti.hyperbolicDist`.

## Main results

* invariance under `discInvolution` (change of variables for lower and Bochner integrals, and
  `MeasurePreserving`);
* the area of a pseudohyperbolic disc of radius `t` is `π t² / (1 - t²)`, that of a hyperbolic disc
  of radius `r` is `π sinh² r`; also for the balls `dBall`, which are not cut with the disc.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/{DiscGeometry, HyperbolicExtra}.lean` of
MR1949832 (same author, Apache-2.0); `hypArea` is `hyperbolicArea`, and `invDensity` is its density
divided by `π`. The change of variables is now stated on the whole measure, for functions with
values in a normed space.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ENNReal ComplexConjugate Topology

namespace AnalysisToolkit

open TauCeti (pseudoHyperbolicExpr hyperbolicDist)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℂ} {r t : ℝ}

/-- The hyperbolic area `dA(z) / (1 - |z|²)²` of the unit disc, `dA` the Lebesgue measure. -/
def hyperbolicArea : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2)

/-- The hyperbolic area is `σ`-finite. -/
instance sigmaFinite_hyperbolicArea : SigmaFinite hyperbolicArea := by
  unfold hyperbolicArea
  infer_instance

private theorem measurable_density :
    Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by
  fun_prop

/-- The lower integral for the hyperbolic area. -/
theorem lintegral_hyperbolicArea (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂hyperbolicArea =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) * f z :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_density
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

/-- The Bochner integral for the hyperbolic area. -/
theorem integral_hyperbolicArea (f : ℂ → E) :
    ∫ z, f z ∂hyperbolicArea = ∫ z in ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2)⁻¹ ^ 2 • f z := by
  rw [hyperbolicArea, integral_withDensity_eq_integral_toReal_smul measurable_density
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun z ↦ by
    simp only [ENNReal.toReal_ofReal (sq_nonneg (1 - ‖z‖ ^ 2)⁻¹)])

/-- The hyperbolic area of a measurable subset of the disc. -/
theorem hyperbolicArea_apply_of_subset {S : Set ℂ} (hS : MeasurableSet S)
    (hS1 : S ⊆ ball (0 : ℂ) 1) :
    hyperbolicArea S = ∫⁻ z in S, ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by
  rw [hyperbolicArea, withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_left.2 hS1]

/-- The hyperbolic area is carried by the unit disc. -/
theorem ae_mem_ball_hyperbolicArea : ∀ᵐ z ∂hyperbolicArea, z ∈ ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

/-! ## Invariance -/

/-- The real Jacobian of `discInvolution a` times the density at the image is the density. -/
private theorem abs_det_mul_density (ha : ‖a‖ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    |((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (discInvolution a) z)).restrictScalars ℝ).det| *
      (1 - ‖discInvolution a z‖ ^ 2)⁻¹ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
  have hz1 := mem_ball_zero_iff.1 hz
  have h1 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).ne'
  have h2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
    (mem_ball_zero_iff.1 (mapsTo_discInvolution ha hz))).ne'
  have hdet : ∀ c : ℂ,
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := fun c ↦ by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  rw [hdet, abs_of_nonneg (sq_nonneg _), norm_deriv_discInvolution ha hz1]
  field_simp

private theorem hasFDerivWithinAt_discInvolution (ha : ‖a‖ < 1) :
    ∀ z ∈ ball (0 : ℂ) 1, HasFDerivWithinAt (discInvolution a)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (discInvolution a) z)).restrictScalars ℝ)
      (ball 0 1) z := fun _ hz ↦
  (((differentiableOn_discInvolution ha).differentiableAt
    (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- **Möbius invariance** of the hyperbolic area, for lower integrals. -/
theorem lintegral_hyperbolicArea_comp_discInvolution (ha : ‖a‖ < 1) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f (discInvolution a z) ∂hyperbolicArea = ∫⁻ z, f z ∂hyperbolicArea := by
  have hbij := bijOn_discInvolution ha
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    (hasFDerivWithinAt_discInvolution ha) hbij.injOn
    (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ ^ 2) * f w)
  rw [hbij.image_eq] at h
  rw [lintegral_hyperbolicArea, lintegral_hyperbolicArea, h]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_det_mul_density ha hz]

/-- **Möbius change of variables** for the hyperbolic area. -/
theorem integral_hyperbolicArea_comp_discInvolution (ha : ‖a‖ < 1) (f : ℂ → E) :
    ∫ z, f (discInvolution a z) ∂hyperbolicArea = ∫ z, f z ∂hyperbolicArea := by
  have hbij := bijOn_discInvolution ha
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (hasFDerivWithinAt_discInvolution ha) hbij.injOn (fun w ↦ (1 - ‖w‖ ^ 2)⁻¹ ^ 2 • f w)
  rw [hbij.image_eq] at h
  rw [integral_hyperbolicArea, integral_hyperbolicArea, h]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  rw [smul_smul, abs_det_mul_density ha hz]

/-- `discInvolution a` preserves the hyperbolic area. -/
theorem measurePreserving_discInvolution (ha : ‖a‖ < 1) :
    MeasurePreserving (discInvolution a) hyperbolicArea hyperbolicArea := by
  have hm : Measurable (discInvolution a) := by
    unfold discInvolution
    fun_prop
  refine ⟨hm, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hm hS, ← lintegral_indicator_one (hm hS),
    ← lintegral_indicator_one hS]
  exact lintegral_hyperbolicArea_comp_discInvolution ha (S.indicator 1)

/-! ## Areas of discs -/

private theorem hyperbolicArea_ball_zero (ht₀ : 0 ≤ t) (ht : t < 1) :
    hyperbolicArea (ball 0 t) = ENNReal.ofReal (Real.pi * (t ^ 2 / (1 - t ^ 2))) := by
  have hT0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hT1 : t ^ 2 < 1 := pow_lt_one₀ ht₀ ht two_ne_zero
  set F : ℝ → ℝ≥0∞ := (Iio (t ^ 2)).indicator fun u ↦ ENNReal.ofReal ((1 - u)⁻¹ ^ 2) with hF
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ measurableSet_Iio
    fun_prop
  have e1 : hyperbolicArea (ball 0 t) = ∫⁻ z : ℂ, F (‖z - 0‖ ^ 2) := by
    rw [hyperbolicArea_apply_of_subset measurableSet_ball (ball_subset_ball ht.le),
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    have hiff : z ∈ ball (0 : ℂ) t ↔ ‖z‖ ^ 2 ∈ Iio (t ^ 2) := by
      rw [mem_ball_zero_iff, mem_Iio, pow_lt_pow_iff_left₀ (norm_nonneg z) ht₀ two_ne_zero]
    classical
    simp only [sub_zero, hF, indicator_apply, hiff]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u)⁻¹ ^ 2) (Icc 0 (t ^ 2)) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun u (hu : u ∈ Icc 0 (t ^ 2)) ↦
      (sub_pos.2 (hu.2.trans_lt hT1)).ne').pow 2
  have hderiv : ∀ u ∈ uIcc 0 (t ^ 2),
      HasDerivAt (fun u : ℝ ↦ (1 - u)⁻¹) ((1 - u)⁻¹ ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hT0] at hu
    have h := ((hasDerivAt_id u).const_sub 1).inv (sub_pos.2 (hu.2.trans_lt hT1)).ne'
    simp only [id] at h
    exact h.congr_deriv (by rw [neg_neg, one_div, inv_pow])
  have e2 : ∫⁻ u in Ioi (0 : ℝ), F u = ENNReal.ofReal (t ^ 2 / (1 - t ^ 2)) := by
    rw [hF, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
        (.of_forall fun u ↦ sq_nonneg _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hT0)]
    have : 1 - t ^ 2 ≠ 0 := (sub_pos.2 hT1).ne'
    congr 1
    field_simp
    ring
  rw [e1, lintegral_comp_norm_sub_sq 0 hFm, e2, ← ENNReal.ofReal_mul Real.pi_pos.le]

/-- The hyperbolic area of a pseudohyperbolic disc of radius `t` is `π t² / (1 - t²)`. -/
theorem hyperbolicArea_setOf_pseudoHyperbolicExpr_lt (ha : ‖a‖ < 1) (ht₀ : 0 ≤ t) (ht : t < 1) :
    hyperbolicArea {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < t} =
      ENNReal.ofReal (Real.pi * (t ^ 2 / (1 - t ^ 2))) := by
  have hm : MeasurableSet {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < t} := by
    refine measurableSet_ball.inter
      (measurableSet_lt (f := fun w ↦ pseudoHyperbolicExpr w a) (g := fun _ ↦ t) ?_
        measurable_const)
    simp only [TauCeti.pseudoHyperbolicExpr_def]
    fun_prop
  rw [← (measurePreserving_discInvolution ha).measure_preimage hm.nullMeasurableSet,
    ← hyperbolicArea_ball_zero ht₀ ht]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_mem_ball_hyperbolicArea] with z hz
  have hz1 := mem_ball_zero_iff.1 hz
  rw [mem_preimage, mem_ofPred_eq, ← norm_discInvolution,
    discInvolution_discInvolution ha hz1.le, mem_ball_zero_iff (a := z),
    and_iff_right (mapsTo_discInvolution ha hz)]

/-- The hyperbolic area of a hyperbolic disc of radius `r` is `π sinh² r`. -/
theorem hyperbolicArea_setOf_hyperbolicDist_lt (ha : ‖a‖ < 1) (hr : 0 ≤ r) :
    hyperbolicArea {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w a < r} =
      ENNReal.ofReal (Real.pi * Real.sinh r ^ 2) := by
  have hset : {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w a < r} =
      {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < Real.tanh r} := by
    ext w
    exact and_congr_right fun hw ↦
      TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh ha (mem_ball_zero_iff.1 hw)
  have ht₀ : 0 ≤ Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hr) (Real.cosh_pos r).le
  have h : Real.tanh r ^ 2 / (1 - Real.tanh r ^ 2) = Real.sinh r ^ 2 := by
    have hc := (Real.cosh_pos r).ne'
    have h1 : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [h1, mul_one]
  rw [hset, hyperbolicArea_setOf_pseudoHyperbolicExpr_lt ha ht₀ (Real.tanh_lt_one r), h]

/-! ## The balls `dBall` of the disc distances -/

/-- Cut with the disc, the `dBall` of the pseudohyperbolic distance is the pseudohyperbolic disc. -/
theorem dBall_pseudoHyperbolicExpr_inter_ball (a : ℂ) (t : ℝ) :
    dBall pseudoHyperbolicExpr a t ∩ ball 0 1 =
      {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < t} := by
  ext w
  rw [mem_inter_iff, mem_dBall, TauCeti.pseudoHyperbolicExpr_comm, and_comm]
  exact Iff.rfl

/-- Cut with the disc, the `dBall` of the hyperbolic distance is the hyperbolic disc. -/
theorem dBall_hyperbolicDist_inter_ball (a : ℂ) (r : ℝ) :
    dBall hyperbolicDist a r ∩ ball 0 1 = {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w a < r} := by
  ext w
  rw [mem_inter_iff, mem_dBall, TauCeti.hyperbolicDist_comm, and_comm]
  exact Iff.rfl

private theorem hyperbolicArea_inter_ball (s : Set ℂ) :
    hyperbolicArea (s ∩ ball 0 1) = hyperbolicArea s :=
  measure_congr <| Filter.eventuallyEqSet_iff.2 <|
    ae_mem_ball_hyperbolicArea.mono fun _ hz ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz⟩⟩

/-- The hyperbolic area of the `dBall` of the pseudohyperbolic distance of radius `t` around a point
of the disc is `π t² / (1 - t²)`. -/
theorem hyperbolicArea_dBall_pseudoHyperbolicExpr (ha : ‖a‖ < 1) (ht₀ : 0 ≤ t) (ht : t < 1) :
    hyperbolicArea (dBall pseudoHyperbolicExpr a t) =
      ENNReal.ofReal (Real.pi * (t ^ 2 / (1 - t ^ 2))) := by
  rw [← hyperbolicArea_inter_ball, dBall_pseudoHyperbolicExpr_inter_ball,
    hyperbolicArea_setOf_pseudoHyperbolicExpr_lt ha ht₀ ht]

/-- The hyperbolic area of the `dBall` of the hyperbolic distance of radius `r` around a point of
the disc is `π sinh² r`. -/
theorem hyperbolicArea_dBall_hyperbolicDist (ha : ‖a‖ < 1) (hr : 0 ≤ r) :
    hyperbolicArea (dBall hyperbolicDist a r) = ENNReal.ofReal (Real.pi * Real.sinh r ^ 2) := by
  rw [← hyperbolicArea_inter_ball, dBall_hyperbolicDist_inter_ball,
    hyperbolicArea_setOf_hyperbolicDist_lt ha hr]

end AnalysisToolkit
