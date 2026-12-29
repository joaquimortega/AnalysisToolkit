/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Defs
public import AnalysisToolkit.Disc.Area
public import AnalysisToolkit.Disc.Hardy.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# The measures of the Bergman spaces of the disc, and the edge values of the norm

## Main results

* the forms of `bergmanMeasure α` as a density for the Lebesgue measure and for the hyperbolic
  area, and the translation to the parameter `β = α + 2`;
* integration of radial functions, polar coordinates, and `bergmanMeasure α` is a probability
  measure for `α > -1`;
* the moments `∫ |z|^{2s} dA_α = Γ(s+1) Γ(α+2) / Γ(s+α+2)`, `s > -1`;
* the norm for `α ≤ -1`, for `p = 0` and for `p = ∞`.

**Provenance.** `ContractiveHardy/{Circle, Bergman/Basic}.lean` of MR3858278 and
`ContractiveBergman/OneVar.lean` of MR3885157 (same author, Apache-2.0). The proofs of the radial
integrals and of the moments are new and shorter: they use `lintegral_comp_norm_sub_sq` and the
Beta distribution of Mathlib.
-/

public section

open MeasureTheory Metric Set Filter AddCircle ProbabilityTheory
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {α r : ℝ} {f : ℂ → ℂ}

/-! ## Densities -/

/-- `bergmanMeasure α` is the Lebesgue measure of the disc with density
`(α+1)/π (1-|z|²)^α`. -/
theorem bergmanMeasure_eq_withDensity (α : ℝ) :
    bergmanMeasure α = (volume.restrict (ball (0 : ℂ) 1)).withDensity
      fun z ↦ ENNReal.ofReal ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ α) :=
  TauCeti.weightedAreaMeasure_eq_withDensity

/-- The measure in the parameter `β = α + 2`: `(β-1)/π (1-|z|²)^(β-2) dA` on the disc. -/
theorem bergmanMeasure_sub_two (β : ℝ) :
    bergmanMeasure (β - 2) = (volume.restrict (ball (0 : ℂ) 1)).withDensity
      fun z ↦ ENNReal.ofReal ((β - 1) / π * (1 - ‖z‖ ^ 2) ^ (β - 2)) := by
  rw [bergmanMeasure_eq_withDensity, show β - 2 + 1 = β - 1 by ring]

private theorem one_sub_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)

/-- `bergmanMeasure α` is the hyperbolic area `dA / (1-|z|²)²` with density
`(α+1)/π (1-|z|²)^(α+2)`. -/
theorem bergmanMeasure_eq_withDensity_hyperbolicArea (α : ℝ) :
    bergmanMeasure α = hyperbolicArea.withDensity
      fun z ↦ ENNReal.ofReal ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ (α + 2)) := by
  rw [bergmanMeasure_eq_withDensity, hyperbolicArea,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ ?_)
  have h := one_sub_sq_pos hz
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (sq_nonneg _), Real.rpow_add h, Real.rpow_two]
  field_simp

/-- For `α ≤ -1` the measure `bergmanMeasure α` is zero. -/
theorem bergmanMeasure_of_le_neg_one (hα : α ≤ -1) : bergmanMeasure α = 0 := by
  rw [bergmanMeasure_eq_withDensity, ← withDensity_zero (μ := volume.restrict (ball (0 : ℂ) 1))]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ ?_)
  exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le)
    (Real.rpow_nonneg (one_sub_sq_pos hz).le _))

/-- `bergmanMeasure 0` is the area of the disc divided by `π`. -/
theorem bergmanMeasure_zero :
    bergmanMeasure 0 = (ENNReal.ofReal π)⁻¹ • volume.restrict (ball (0 : ℂ) 1) := by
  rw [bergmanMeasure_eq_withDensity]
  simp only [Real.rpow_zero, zero_add, mul_one, one_div]
  rw [withDensity_const, ENNReal.ofReal_inv_of_pos Real.pi_pos]

/-- The integral for `bergmanMeasure α`, `α ≥ -1`, is the integral over the disc with the weight
`(α+1)/π (1-|z|²)^α`. -/
theorem integral_bergmanMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : -1 ≤ α) (g : ℂ → E) :
    ∫ z, g z ∂bergmanMeasure α =
      ∫ z in ball (0 : ℂ) 1, ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ α) • g z := by
  rw [bergmanMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
    (Real.rpow_nonneg (one_sub_sq_pos hz).le _))]

/-- `bergmanMeasure α` is carried by the unit disc. -/
theorem ae_mem_ball_bergmanMeasure (α : ℝ) : ∀ᵐ z ∂bergmanMeasure α, z ∈ ball (0 : ℂ) 1 :=
  TauCeti.ae_mem_weightedAreaMeasure measurableSet_ball

/-- A function continuous in the disc is measurable for `bergmanMeasure α`. -/
theorem aestronglyMeasurable_bergmanMeasure {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℂ → E} (α : ℝ)
    (hf : ContinuousOn f (ball 0 1)) : AEStronglyMeasurable f (bergmanMeasure α) :=
  TauCeti.aestronglyMeasurable_weightedAreaMeasure measurableSet_ball hf

/-- The lower integral for `bergmanMeasure α`. -/
theorem lintegral_bergmanMeasure (α : ℝ) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F z ∂bergmanMeasure α =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ α) * F z := by
  rw [bergmanMeasure_eq_withDensity]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) F

/-! ## Radial functions -/

/-- The integral of a radial function `F(|z|²)` is `∫₀¹ (α+1) (1-s)^α F(s) ds`. -/
theorem lintegral_bergmanMeasure_comp_norm_sq (α : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (‖z‖ ^ 2) ∂bergmanMeasure α =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((α + 1) * (1 - s) ^ α) * F s := by
  set G : ℝ → ℝ≥0∞ := (Iio 1).indicator
    fun s ↦ ENNReal.ofReal ((α + 1) / π * (1 - s) ^ α) * F s with hG
  have hGm : Measurable G := Measurable.indicator (by fun_prop) measurableSet_Iio
  have h1 : ∫⁻ z, F (‖z‖ ^ 2) ∂bergmanMeasure α = ∫⁻ z : ℂ, G (‖z - 0‖ ^ 2) := by
    rw [lintegral_bergmanMeasure, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    have hiff : z ∈ ball (0 : ℂ) 1 ↔ ‖z‖ ^ 2 ∈ Iio (1 : ℝ) := by
      rw [mem_ball_zero_iff, mem_Iio, sq_lt_one_iff₀ (norm_nonneg _)]
    classical
    simp only [sub_zero, hG, indicator_apply, hiff]
  rw [h1, lintegral_comp_norm_sub_sq 0 hGm, hG, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le, ← mul_assoc,
    mul_div_cancel₀ _ Real.pi_ne_zero]

/-- The radial integral `∫₀¹ (α+1) (1-x)^α x^s dx = Γ(s+1) Γ(α+2) / Γ(s+α+2)`. -/
private theorem lintegral_beta {s : ℝ} (hα : -1 < α) (hs : -1 < s) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((α + 1) * (1 - x) ^ α) * ENNReal.ofReal (x ^ s) =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (α + 2) / Real.Gamma (s + α + 2)) := by
  have ha : (0 : ℝ) < s + 1 := by linarith
  have hb : (0 : ℝ) < α + 1 := by linarith
  have hB := beta_pos ha hb
  set c := Real.Gamma (s + 1) * Real.Gamma (α + 2) / Real.Gamma (s + α + 2) with hc
  have hcB : c = (α + 1) * beta (s + 1) (α + 1) := by
    have h2 : α + 2 = α + 1 + 1 := by ring
    have h3 : s + α + 2 = s + 1 + (α + 1) := by ring
    rw [hc, beta, h2, Real.Gamma_add_one hb.ne', h3]
    ring
  have h1 := lintegral_betaPDF_eq_one ha hb
  rw [lintegral_betaPDF] at h1
  have h2 : ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((α + 1) * (1 - x) ^ α) * ENNReal.ofReal (x ^ s) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal c * ENNReal.ofReal
        (1 / beta (s + 1) (α + 1) * x ^ (s + 1 - 1) * (1 - x) ^ (α + 1 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    have := hx.1.le
    rw [add_sub_cancel_right, add_sub_cancel_right,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by rw [hcB]; positivity), hcB]
    congr 1
    field_simp
  rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]

/-- The moments of `bergmanMeasure α` for real exponents:
`∫ (|z|²)^s dA_α = Γ(s+1) Γ(α+2) / Γ(s+α+2)`, `α > -1`, `s > -1`. -/
theorem lintegral_norm_sq_rpow_bergmanMeasure {s : ℝ} (hα : -1 < α) (hs : -1 < s) :
    ∫⁻ z, ENNReal.ofReal ((‖z‖ ^ 2) ^ s) ∂bergmanMeasure α =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (α + 2) / Real.Gamma (s + α + 2)) := by
  rw [lintegral_bergmanMeasure_comp_norm_sq α (F := fun x ↦ ENNReal.ofReal (x ^ s))
    (by fun_prop), lintegral_beta hα hs]

/-- The moments of `bergmanMeasure α`: `∫ |z|^{2k} dA_α = k! Γ(α+2) / Γ(k+α+2)`. -/
theorem lintegral_norm_pow_bergmanMeasure (hα : -1 < α) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂bergmanMeasure α =
      ENNReal.ofReal (k.factorial * Real.Gamma (α + 2) / Real.Gamma (k + α + 2)) := by
  have h := lintegral_norm_sq_rpow_bergmanMeasure (s := (k : ℝ)) hα
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  simpa only [Real.rpow_natCast, ← pow_mul, Real.Gamma_nat_eq_factorial] using h

/-- `bergmanMeasure α` is a probability measure for `α > -1`. -/
theorem isProbabilityMeasure_bergmanMeasure (hα : -1 < α) :
    IsProbabilityMeasure (bergmanMeasure α) := by
  constructor
  have h := lintegral_norm_pow_bergmanMeasure hα 0
  simp only [mul_zero, pow_zero, ENNReal.ofReal_one, lintegral_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, Nat.cast_zero, zero_add] at h
  rw [h, div_self (Real.Gamma_pos_of_pos (by linarith)).ne', ENNReal.ofReal_one]

/-- `bergmanMeasure α` is finite for every `α`. -/
instance isFiniteMeasure_bergmanMeasure (α : ℝ) : IsFiniteMeasure (bergmanMeasure α) := by
  rcases le_or_gt α (-1) with hα | hα
  · rw [bergmanMeasure_of_le_neg_one hα]
    infer_instance
  · have := isProbabilityMeasure_bergmanMeasure hα
    infer_instance

/-! ## Circles and polar coordinates -/

/-- The integral over the angle `θ ∈ (0, 2π]` as an integral over `UnitAddCircle`. -/
private theorem lintegral_circleMap_eq {F : ℂ → ℝ≥0∞} (hF : Measurable F) (r : ℝ) :
    ∫⁻ θ in Ioc 0 (2 * π), F (circleMap 0 r θ) =
      ENNReal.ofReal (2 * π) * ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle := by
  set H : ℝ → ℝ≥0∞ := fun θ ↦ F (circleMap 0 r θ)
  have hH : Measurable H := hF.comp (continuous_circleMap 0 r).measurable
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h1 : ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle =
      ∫⁻ x in Ioc (0 : ℝ) 1, H (2 * π * x) := by
    rw [TauCeti.UnitAddCircle.haarAddCircle_eq_volume, ← UnitAddCircle.lintegral_preimage 0,
      zero_add]
    refine lintegral_congr fun x ↦ ?_
    simp [H, toCircle_apply_mk, circleMap_zero, Circle.coe_exp]
  have h2 : ∫⁻ x in Ioc (0 : ℝ) 1, H (2 * π * x) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), H θ := by
    have he : (Ioc (0 : ℝ) 1).indicator (fun x ↦ H (2 * π * x)) =
        fun x ↦ (Ioc 0 (2 * π)).indicator H (2 * π * x) := by
      ext x
      have : 2 * π * x ∈ Ioc 0 (2 * π) ↔ x ∈ Ioc (0 : ℝ) 1 := by
        simp only [mem_Ioc, mul_pos_iff_of_pos_left hpi, mul_le_iff_le_one_right hpi]
      simp only [indicator, this]
    rw [← lintegral_indicator measurableSet_Ioc, he, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_map (hH.indicator measurableSet_Ioc) (measurable_const_mul (2 * π)),
      Real.map_volume_mul_left hpi.ne', lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.2 hpi)]
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul hpi.le, mul_inv_cancel₀ hpi.ne',
    ENNReal.ofReal_one, one_mul]

/-- **Polar coordinates** for `bergmanMeasure α`. -/
theorem lintegral_bergmanMeasure_eq_lintegral_circle (α : ℝ) {F : ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
        ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle := by
  have hw : Measurable fun z : ℂ ↦ ENNReal.ofReal ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ α) := by
    fun_prop
  rw [lintegral_bergmanMeasure,
    setLIntegral_ball_eq_lintegral_circleMap 0 1 (hw.fun_mul hF)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hn (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr.1]
  simp only [hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_circleMap_eq hF, ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul' Real.two_pi_pos.le]
  congr 2
  field_simp

/-- The integral of `|f|^q`, `f` continuous in the disc, in polar coordinates. -/
theorem lintegral_eNorm_rpow_bergmanMeasure (α q : ℝ) (hf : ContinuousOn f (ball 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ q ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
        ∫⁻ t : UnitAddCircle, ‖f (r * toCircle t)‖ₑ ^ q ∂haarAddCircle := by
  set F := (ball (0 : ℂ) 1).indicator f with hF
  have hFm : Measurable F := by
    classical
    exact hf.measurable_piecewise continuousOn_const measurableSet_ball
  have h1 : ∫⁻ z, ‖f z‖ₑ ^ q ∂bergmanMeasure α = ∫⁻ z, ‖F z‖ₑ ^ q ∂bergmanMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ by
      simp only [hF, indicator_of_mem hz])
  rw [h1, lintegral_bergmanMeasure_eq_lintegral_circle α (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  simp only [hF, indicator_of_mem (mul_toCircle_mem_ball (Ioo_subset_Ico_self hr) _)]

/-! ## The norm: congruence and edge values -/

variable {p : ℝ≥0∞}

/-- The Bergman norm depends only on the values in the disc. -/
theorem bergmanNorm_congr {g : ℂ → ℂ} (e : EqOn f g (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α f = bergmanNorm p α g :=
  eLpNorm_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun _ hz ↦ e hz)

/-- For `α ≤ -1` the measure is `0`, and so is the norm. -/
theorem bergmanNorm_of_le_neg_one (hα : α ≤ -1) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    bergmanNorm p α f = 0 := by
  simp [bergmanNorm, bergmanMeasure_of_le_neg_one hα]

/-- For `p = 0` the norm of a function continuous in the disc is `0`. -/
theorem bergmanNorm_exponent_zero (hf : ContinuousOn f (ball 0 1)) (α : ℝ) :
    bergmanNorm 0 α f = 0 :=
  eLpNorm_exponent_zero (aestronglyMeasurable_bergmanMeasure α hf)

private theorem volume_absolutelyContinuous_bergmanMeasure (hα : -1 < α) :
    volume.restrict (ball (0 : ℂ) 1) ≪ bergmanMeasure α := by
  rw [bergmanMeasure_eq_withDensity]
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  simpa using mul_pos (div_pos (by linarith) Real.pi_pos)
    (Real.rpow_pos_of_pos (one_sub_sq_pos hz) α)

/-- For `p = ∞`, `α > -1` and `f` continuous in the disc, the norm is the supremum of `|f|` in the
disc. -/
theorem bergmanNorm_top (hα : -1 < α) (hf : ContinuousOn f (ball 0 1)) :
    bergmanNorm ∞ α f = ⨆ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ := by
  have hm := aestronglyMeasurable_bergmanMeasure α hf
  have hac := volume_absolutelyContinuous_bergmanMeasure hα
  refine le_antisymm ?_ (iSup₂_le fun z hz ↦ ?_)
  · rw [bergmanNorm, eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦
      le_biSup (fun z ↦ ‖f z‖ₑ) hz)
  · refine (ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict (μ := volume) (hf z hz)
      (isOpen_ball.mem_nhds hz)).trans ?_
    rw [bergmanNorm, eLpNorm_exponent_top hm, eLpNorm_exponent_top (hm.mono_ac hac)]
    exact eLpNormEssSup_mono_measure _ hac

end AnalysisToolkit
