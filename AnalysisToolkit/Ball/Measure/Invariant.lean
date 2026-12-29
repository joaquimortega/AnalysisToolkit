/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Measure.Basic
public import AnalysisToolkit.Ball.Involution.Basic
import AnalysisToolkit.Ball.Involution.Differential

/-!
# The invariant measure of the unit ball of `ℂⁿ`

## Main definitions

* `AnalysisToolkit.ballInvariantVolume n`: the measure `dλ = (1 - ‖z‖²)^(-n-1) dν`, `ν` the
  normalized volume.

## Main results

* `lintegral_ballInvariantVolume_comp_ballInvolution`, `measurePreserving_ballInvolution`: `λ` is
  invariant under the involutions `φ_a`.
* `integral_ballInvariantVolume_comp_ballInvolution`: the same for vector integrals.
* `ballInvariantVolume_univ`: the total mass of `λ` is infinite for `n ≥ 1`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace AnalysisToolkit

variable {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}

/-- The invariant measure `dλ = (1 - ‖z‖²)^(-n-1) dν` of the unit ball of `ℂⁿ`, as a measure of
`ℂⁿ`, `ν` the normalized volume. It is infinite for `n ≥ 1` (`ballInvariantVolume_univ`); for
`n = 0` it is the Dirac measure of the point. In dimension one, `ν` is `1/π` times the area of the
disc, so that `λ` is `1/π` times `hyperbolicArea` (`map_apply_zero_ballInvariantVolume`). -/
def ballInvariantVolume (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (ballVolume n).withDensity fun z ↦ ENNReal.ofReal (((1 - ‖z‖ ^ 2) ^ (n + 1))⁻¹)

/-- `λ`-almost every point is in the open unit ball. -/
theorem ae_mem_ball_ballInvariantVolume (n : ℕ) :
    ∀ᵐ z ∂ballInvariantVolume n, z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_ball_ballVolume n)

/-- `λ` is σ-finite. -/
instance sigmaFinite_ballInvariantVolume (n : ℕ) : SigmaFinite (ballInvariantVolume n) := by
  unfold ballInvariantVolume
  infer_instance

/-- `dλ = (1 - ‖z‖²)^(-n-1) dν`, for lower integrals. -/
theorem lintegral_ballInvariantVolume (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ z, f z ∂ballInvariantVolume n =
      ∫⁻ z, ENNReal.ofReal (((1 - ‖z‖ ^ 2) ^ (n + 1))⁻¹) * f z ∂ballVolume n :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

/-- `dλ = (1 - ‖z‖²)^(-n-1) dν`, for Bochner integrals. -/
theorem integral_ballInvariantVolume (n : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℂ (Fin n) → G) :
    ∫ z, f z ∂ballInvariantVolume n =
      ∫ z, ((1 - ‖z‖ ^ 2) ^ (n + 1))⁻¹ • f z ∂ballVolume n := by
  rw [ballInvariantVolume, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_mem_ball_ballVolume n).mono fun z hz ↦ ?_)
  replace hz := mem_ball_zero_iff.1 hz
  have h : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg h _))]

/-- The integral `∫₀¹ n t^(n-1) (1-t)^(-n-1) dt` diverges, `n ≥ 1`. -/
private theorem lintegral_radius_invariant_eq_top (hn : 1 ≤ n) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (n * t ^ (n - 1)) *
      ENNReal.ofReal (((1 - t) ^ (n + 1))⁻¹) = ∞ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := (1 / 2) ^ (n - 1)
  have hc0 : 0 < c := by positivity
  have h1 : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (c * (1 - t)⁻¹) = ∞ := by
    by_contra h
    have h2 : IntegrableOn (fun t : ℝ ↦ c * (1 - t)⁻¹) (Ioo (1 / 2) 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        mul_nonneg hc0.le (inv_nonneg.2 (by linarith [ht.2])))]
      exact lt_top_iff_ne_top.2 h
    have h3 : IntervalIntegrable (fun t : ℝ ↦ (t - 1)⁻¹) volume (1 / 2) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      refine IntegrableOn.congr_fun (Integrable.const_mul h2 (-c⁻¹)) (fun t _ ↦ ?_)
        measurableSet_Ioo
      rw [show (t - 1)⁻¹ = -(1 - t)⁻¹ by rw [← inv_neg, neg_sub]]
      field_simp
    rw [intervalIntegrable_sub_inv_iff] at h3
    norm_num at h3
  rw [eq_top_iff, ← h1]
  refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
    (lintegral_mono_set (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (inv_pos.2 ht1).le (by positivity))
  · exact (pow_le_pow_left₀ (by norm_num) ht.1.le _).trans
      (le_mul_of_one_le_left (by positivity) hn')
  · exact inv_anti₀ (pow_pos ht1 _) (pow_le_of_le_one ht1.le (by linarith) (by omega))

/-- **The invariant measure of the ball of `ℂⁿ` is infinite**, `n ≥ 1`. -/
theorem ballInvariantVolume_univ (hn : 1 ≤ n) : ballInvariantVolume n univ = ∞ := by
  rw [← lintegral_one, lintegral_ballInvariantVolume]
  simp only [mul_one]
  rw [lintegral_ballVolume_comp_norm_sq (g := fun t ↦ ENNReal.ofReal (((1 - t) ^ (n + 1))⁻¹)) hn
    (by fun_prop), lintegral_radius_invariant_eq_top hn]

/-- The involution `φ_a` is measurable on `ℂⁿ`. -/
theorem measurable_ballInvolution (a : EuclideanSpace ℂ (Fin n)) :
    Measurable (ballInvolution a) := by
  have h : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z :=
    (innerSL ℂ a).continuous.measurable
  exact measurable_const.sub
    (((measurable_const.sub h).inv).smul (ballMetricRoot a).continuous.measurable)

/-- The Jacobian of `φ_a` as a map of the real space. -/
private theorem abs_det_fderiv_real (ha : ‖a‖ < 1) {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ < 1) :
    |(fderiv ℝ (ballInvolution a) z).det| =
      ((1 - ‖ballInvolution a z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ (n + 1) := by
  rw [(differentiableAt_ballInvolution (one_sub_inner_ne_zero ha hz.le)).fderiv_restrictScalars ℝ]
  have h := abs_det_fderiv_ballInvolution ha hz
  rwa [finrank_euclideanSpace_fin] at h

/-- The change of variables `φ_a` in the Lebesgue integral over the ball. -/
private theorem setLIntegral_ball_comp_ballInvolution (ha : ‖a‖ < 1)
    (g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) 1, g z = ∫⁻ z in ball 0 1,
      ENNReal.ofReal (((1 - ‖ballInvolution a z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ (n + 1)) *
        g (ballInvolution a z) := by
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_ball (x := (0 : EuclideanSpace ℂ (Fin n))) (ε := 1))
    (f := ballInvolution a) (f' := fun z ↦ fderiv ℝ (ballInvolution a) z)
    (fun z hz ↦ ((differentiableAt_ballInvolution (one_sub_inner_ne_zero ha
      (mem_ball_zero_iff.1 hz).le)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (bijOn_ballInvolution ha).injOn g
  rw [(bijOn_ballInvolution ha).image_eq] at hcv
  rw [hcv]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  rw [abs_det_fderiv_real ha (mem_ball_zero_iff.1 hz)]

/-- The invariance for measurable functions. -/
private theorem lintegral_ballInvariantVolume_comp_of_measurable (ha : ‖a‖ < 1)
    {f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (ballInvolution a z) ∂ballInvariantVolume n = ∫⁻ z, f z ∂ballInvariantVolume n := by
  set w : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (((1 - ‖z‖ ^ 2) ^ (n + 1))⁻¹) with hw
  have key : ∀ g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞, Measurable g →
      ∫⁻ z, g z ∂ballInvariantVolume n =
        (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ *
          ∫⁻ z in ball 0 1, w z * g z := fun g _ ↦ by
    rw [lintegral_ballInvariantVolume, ballVolume, lintegral_smul_measure, smul_eq_mul]
  rw [key (fun z ↦ f (ballInvolution a z)) (hf.comp (measurable_ballInvolution a)), key f hf,
    setLIntegral_ball_comp_ballInvolution ha fun z ↦ w z * f z]
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.1 hz
  have hpos (p : EuclideanSpace ℂ (Fin n)) (hp : ‖p‖ < 1) : 0 < (1 - ‖p‖ ^ 2) ^ (n + 1) :=
    pow_pos (by nlinarith [norm_nonneg p]) _
  have h1 := hpos z hz'
  have h2 := hpos _ (norm_ballInvolution_lt_one ha hz')
  simp only [hw, div_pow]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h2.le h1.le)]
  congr 2
  field_simp

/-- The involution `φ_a` preserves the invariant measure. -/
theorem measurePreserving_ballInvolution (ha : ‖a‖ < 1) :
    MeasurePreserving (ballInvolution a) (ballInvariantVolume n) (ballInvariantVolume n) := by
  refine ⟨measurable_ballInvolution a, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf (measurable_ballInvolution a)]
  exact lintegral_ballInvariantVolume_comp_of_measurable ha hf

/-- **Invariance.** `∫ f(φ_a z) dλ(z) = ∫ f dλ` for `a` in the ball and every `f`. -/
theorem lintegral_ballInvariantVolume_comp_ballInvolution (ha : ‖a‖ < 1)
    (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ z, f (ballInvolution a z) ∂ballInvariantVolume n = ∫⁻ z, f z ∂ballInvariantVolume n := by
  have hmp := measurePreserving_ballInvolution (n := n) ha
  have hinv : ∀ᵐ z ∂ballInvariantVolume n, ballInvolution a (ballInvolution a z) = z :=
    (ae_mem_ball_ballInvariantVolume n).mono fun z hz ↦
      ballInvolution_ballInvolution ha (mem_ball_zero_iff.1 hz).le
  -- `≤` for every function, and then the involution
  have key (g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
      ∫⁻ z, g (ballInvolution a z) ∂ballInvariantVolume n ≤
        ∫⁻ z, g z ∂ballInvariantVolume n := by
    conv_lhs => rw [← hmp.map_eq]
    refine (lintegral_map_le _ hmp.measurable.aemeasurable).trans
      (le_of_eq (lintegral_congr_ae (hinv.mono fun z hz ↦ ?_)))
    exact congrArg g hz
  refine le_antisymm (key f) ?_
  refine le_trans (le_of_eq (lintegral_congr_ae (hinv.mono fun z hz ↦ ?_)))
    (key fun z ↦ f (ballInvolution a z))
  exact congrArg f hz.symm

/-- **Invariance for vector integrals**: `∫ f(φ_a z) dλ(z) = ∫ f dλ` for `a` in the ball and every
`f`. -/
theorem integral_ballInvariantVolume_comp_ballInvolution {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (ha : ‖a‖ < 1) (f : EuclideanSpace ℂ (Fin n) → G) :
    ∫ z, f (ballInvolution a z) ∂ballInvariantVolume n = ∫ z, f z ∂ballInvariantVolume n := by
  have hmp := measurePreserving_ballInvolution (n := n) ha
  have hinv : ∀ᵐ z ∂ballInvariantVolume n, ballInvolution a (ballInvolution a z) = z :=
    (ae_mem_ball_ballInvariantVolume n).mono fun z hz ↦
      ballInvolution_ballInvolution ha (mem_ball_zero_iff.1 hz).le
  by_cases hf : AEStronglyMeasurable f (ballInvariantVolume n)
  · have h := integral_map (φ := ballInvolution a) hmp.measurable.aemeasurable (f := f)
      (by rwa [hmp.map_eq])
    rw [hmp.map_eq] at h
    exact h.symm
  · rw [integral_non_aestronglyMeasurable hf, integral_non_aestronglyMeasurable fun h ↦ hf ?_]
    have h1 : AEStronglyMeasurable (fun z ↦ f (ballInvolution a (ballInvolution a z)))
        (ballInvariantVolume n) := h.comp_measurePreserving hmp
    exact h1.congr (hinv.mono fun z hz ↦ congrArg f hz)

end AnalysisToolkit
