/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Fourier
import AnalysisToolkit.Disc.Hardy.Poisson
import TauCeti.Analysis.Complex.Radial.Uniqueness
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Uniqueness for functions of `H^1` of the circle

The uniqueness theorem of F. and M. Riesz for integrable functions: if the Fourier coefficients
of negative index of `u ∈ L^1` of the circle vanish, then `u` is zero almost everywhere or different
from zero almost everywhere. Tau Ceti has the case of `L^2` (`TauCeti.HardySpace.ae_ne_zero`).

The proof takes the power series `F z = ∑ û(n) zⁿ`, which is the Poisson integral of `u`
(`AnalysisToolkit.circlePoissonIntegral` of `Disc/Hardy/Poisson`), so it
tends to `u` along a sequence of circles, and `F = 0` if `u` vanishes on a set of positive measure.

## Main results

* `AnalysisToolkit.Torus.ae_eq_zero_or_ae_ne_zero_circle`: the theorem on `Circle`.
* `AnalysisToolkit.Torus.ae_eq_zero_of_fourierCoeff_neg`: the theorem on `AddCircle T`.

**Provenance.** Formalization of MR4608510,
`HilbertPoints/Torus/{CircleUniqueness,Nonvanishing}.lean`, copied there from MR4386412,
`IdempotentHardy/{CircleUniqueness,Nonvanishing}.lean`, same author; the circle part came to these
from MR4198688 and MR3858278. The argument with the set of angles follows
`TauCeti.HardySpace.ae_ne_zero`. Changed here: the theorem on `AddCircle T` holds for every `T`.
-/

open MeasureTheory Set Filter Topology AddCircle
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace AnalysisToolkit.Torus

/-! ### The theorem on the circle -/

/-- The power series `∑ û(n) zⁿ`. -/
private noncomputable def series (u : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, AddCircle.fourierCoeff u n * z ^ n

variable {u : UnitAddCircle → ℂ} {z : ℂ} {ρ : ℝ}

/-- The Fourier coefficients are bounded by the `L¹` norm. -/
private theorem norm_fourierCoeff_le (hu : Integrable u haarAddCircle) (n : ℤ) :
    ‖AddCircle.fourierCoeff u n‖ ≤ ∫ t, ‖u t‖ ∂haarAddCircle :=
  norm_integral_le_of_norm_le hu.norm <| .of_forall fun t ↦ by
    rw [norm_smul, TauCeti.norm_fourier_apply, one_mul]

/-- The power series `∑ û(n) zⁿ` is holomorphic in the disc. -/
private theorem differentiableOn_series (hu : Integrable u haarAddCircle) :
    DifferentiableOn ℂ (series u) (Metric.ball 0 1) := by
  intro z hz
  obtain ⟨r, hzr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  have h : DifferentiableOn ℂ (series u) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n ↦ (∫ t, ‖u t‖ ∂haarAddCircle) * r ^ n)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
      (fun n ↦ by fun_prop) Metric.isOpen_ball fun n w hw ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_fourierCoeff_le hu n)
      (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le n) (by positivity)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  exact (h.differentiableAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr))).differentiableWithinAt

/-- Without coefficients of negative index, `∑ û(n) zⁿ` is the Poisson integral of `u`. -/
private theorem circlePoissonIntegral_eq_series (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (hz : ‖z‖ < 1) :
    circlePoissonIntegral u z = series u z := by
  have hz' : ‖(starRingEnd ℂ) z‖ < 1 := by rwa [RCLike.norm_conj]
  have h1 := TauCeti.hasSum_integral_inv_one_sub_mul_fourier hu hz (-1)
  have h2 := TauCeti.hasSum_integral_inv_one_sub_mul_fourier hu hz' 1
  have i1 : Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * u t) haarAddCircle :=
    hu.continuous_mul_of_compactSpace (TauCeti.continuous_inv_one_sub_mul_fourier (T := 1) hz (-1))
  have i2 : Integrable (fun t ↦ (1 - (starRingEnd ℂ) z * AddCircle.fourier 1 t)⁻¹ * u t)
      haarAddCircle :=
    hu.continuous_mul_of_compactSpace (TauCeti.continuous_inv_one_sub_mul_fourier (T := 1) hz' 1)
  have e1 : (∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * u t ∂haarAddCircle) = series u z := by
    refine h1.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    rw [mul_neg_one, neg_neg, mul_comm]
  have e2 : (∫ t, (1 - (starRingEnd ℂ) z * AddCircle.fourier 1 t)⁻¹ * u t ∂haarAddCircle) =
      ∫ t, u t ∂haarAddCircle := by
    rw [← h2.tsum_eq, tsum_eq_single 0 fun n hn ↦ by
      rw [mul_one, hneg _ (by omega), mul_zero]]
    simp [AddCircle.fourierCoeff]
  have h : circlePoissonIntegral u z =
      (∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * u t ∂haarAddCircle) +
      (∫ t, (1 - (starRingEnd ℂ) z * AddCircle.fourier 1 t)⁻¹ * u t ∂haarAddCircle) -
      ∫ t, u t ∂haarAddCircle := by
    rw [← integral_add i1 i2, ← integral_sub (i1.fun_add i2) hu, circlePoissonIntegral]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hk := TauCeti.ofReal_poissonKernel_eq (Circle.norm_coe (toCircle t)) hz
    simp only [Complex.real_smul, hk, AddCircle.fourier_neg, AddCircle.fourier_one]
    ring
  rw [h, e1, e2, add_sub_cancel_right]

/-- Along a sequence of radii, `∑ û(n) zⁿ` tends to `u` almost everywhere on the circle. -/
private theorem exists_seq_tendsto_series (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) :
    ∃ ρ : ℕ → ℝ, (∀ n, ρ n ∈ Ico (1 / 2 : ℝ) 1) ∧ ∀ᵐ t ∂haarAddCircle,
      Tendsto (fun n ↦ series u (ρ n * toCircle t)) atTop (𝓝 (u t)) := by
  set r : ℕ → ℝ := fun n ↦ 1 - (1 / 2) ^ (n + 1) with hr
  have hr1 : ∀ n, r n ∈ Ico (1 / 2 : ℝ) 1 := by
    intro n
    have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) n.succ_ne_zero
    have h2 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    simp only [hr, mem_Ico]
    constructor <;> linarith
  have hr0 : ∀ n, r n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨by linarith [(hr1 n).1], (hr1 n).2⟩
  have hlim : Tendsto r atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (hr1 n).2⟩
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [hr, Function.comp_def] using h.const_sub 1
  have hm : TendstoInMeasure haarAddCircle
      (fun (n : ℕ) (t : UnitAddCircle) ↦ circlePoissonIntegral u (r n * toCircle t)) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      ((tendsto_eLpNorm_circlePoissonIntegral_sub le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 hu)).comp hlim)
  obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨r ∘ ns, fun n ↦ hr1 (ns n), hae.mono fun t ht ↦ ht.congr fun n ↦ ?_⟩
  exact circlePoissonIntegral_eq_series hu hneg
    (mem_ball_zero_iff.1 (mul_toCircle_mem_ball (hr0 (ns n)) t))

/-- If `∑ û(n) zⁿ` vanishes in the disc, then `u = 0` almost everywhere. -/
private theorem ae_eq_zero_of_series (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (h : EqOn (series u) 0 (Metric.ball 0 1)) :
    u =ᵐ[haarAddCircle] 0 := by
  obtain ⟨ρ, hρ, hae⟩ := exists_seq_tendsto_series hu hneg
  filter_upwards [hae] with t ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (h ?_).symm)
  exact mul_toCircle_mem_ball ⟨by linarith [(hρ n).1], (hρ n).2⟩ t

/-- The averages of `log⁺ ‖∑ û(n) zⁿ‖` on the circles of radius `< 1` are at most `‖u‖₁`. -/
private theorem circleAverage_posLog_series_le (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ Real.posLog ‖series u z‖) 0 ρ ≤ ∫ t, ‖u t‖ ∂haarAddCircle := by
  have hz : ∀ t : UnitAddCircle, ‖(ρ : ℂ) * toCircle t‖ < 1 := fun t ↦
    mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ t)
  have hc : Continuous fun t : UnitAddCircle ↦ series u (ρ * toCircle t) :=
    (differentiableOn_series hu).continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle))
      (mul_toCircle_mem_ball hρ)
  have hav := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z ↦ Real.posLog ‖series u z‖) 0 ρ
  simp only [add_zero] at hav
  have h1 : ∫ t : UnitAddCircle, ‖series u (ρ * toCircle t)‖ ∂haarAddCircle ≤
      ∫ t, ‖u t‖ ∂haarAddCircle := by
    have h := eLpNorm_circlePoissonIntegral_le le_rfl (memLp_one_iff_integrable.2 hu) hρ
    simp only [circlePoissonIntegral_eq_series hu hneg (hz _)] at h
    rw [hc.integrable_of_compactSpace.eLpNorm_one_eq_ofReal_integral_norm,
      hu.eLpNorm_one_eq_ofReal_integral_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 h
  rw [← hav]
  refine le_trans (integral_mono (Real.continuous_posLog.comp hc.norm).integrable_of_compactSpace
    hc.norm.integrable_of_compactSpace fun t ↦ ?_) h1
  exact (Real.posLog_le_abs _).trans_eq (abs_norm _)

/-- The theorem of the brothers Riesz on `UnitAddCircle`. -/
private theorem ae_eq_zero_of_fourierCoeff_neg_unit
    {u : UnitAddCircle → ℂ} (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (h0 : ¬ ∀ᵐ t ∂haarAddCircle, u t ≠ 0) :
    u =ᵐ[haarAddCircle] 0 := by
  obtain ⟨ρ, hρ, hae⟩ := exists_seq_tendsto_series hu hneg
  refine ae_eq_zero_of_series hu hneg ?_
  have hρ0 : ∀ n, ρ n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨by linarith [(hρ n).1], (hρ n).2⟩
  have hC := fun n ↦ circleAverage_posLog_series_le hu hneg (hρ0 n)
  -- `W` is a measurable set of zeros of `u` at which the circle restrictions converge to `u`.
  set C := (toMeasurable haarAddCircle
    {t | ¬Tendsto (fun n ↦ series u (ρ n * toCircle t)) atTop (𝓝 (u t))})ᶜ
  set W := {t | u t = 0} ∩ C
  have hW : haarAddCircle W ≠ 0 := by
    rw [measure_inter_conull (by rw [compl_compl, measure_toMeasurable, ← ae_iff]; exact hae)]
    rw [ae_iff] at h0
    simpa using h0
  -- The angles `θ` with `θ / (2π) ∈ W` form a set of positive measure.
  set E := ((2 * π)⁻¹ * ·) ⁻¹' (((↑) : ℝ → UnitAddCircle) ⁻¹' W)
  have hE : volume E ≠ 0 := by
    rw [Real.volume_preimage_mul_left (by positivity), inv_inv]
    refine mul_ne_zero (by simpa using Real.pi_pos) fun h ↦ hW ?_
    rwa [AddCircle.volume_preimage_coe_eq_zero_iff,
      ← TauCeti.UnitAddCircle.haarAddCircle_eq_volume] at h
  refine TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le
    (differentiableOn_series hu) (by norm_num : (0 : ℝ) < 1 / 2) hρ hC hE fun θ hθ ↦ ?_
  have hcirc : ∀ n, circleMap 0 (ρ n) θ =
      ρ n * toCircle (((2 * π)⁻¹ * θ : ℝ) : UnitAddCircle) := fun n ↦ by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap_zero]
    congr 2
    field_simp
  have hlim := not_not.1 fun h ↦ hθ.2 (subset_toMeasurable _ _ h)
  rw [hθ.1] at hlim
  simpa only [hcirc] using hlim

/-- An integrable function on the circle whose Fourier coefficients of negative index vanish is zero
almost everywhere or different from zero almost everywhere (**uniqueness theorem of the
brothers Riesz**). -/
theorem ae_eq_zero_or_ae_ne_zero_circle {u : Circle → ℂ}
    (hu : Integrable u (haarC))
    (h : ∀ n : ℕ, ∫ w, u w * (w : ℂ) ^ (n + 1) ∂haarC = 0) :
    (∀ᵐ w ∂haarC, u w = 0) ∨ ∀ᵐ w ∂haarC, u w ≠ 0 := by
  have hT : MeasurableEmbedding (AddCircle.toCircle : UnitAddCircle → Circle) := by
    have h := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).measurableEmbedding
    rwa [funext (AddCircle.homeomorphCircle_apply (one_ne_zero' ℝ))] at h
  have hm : MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle)
      AddCircle.haarAddCircle haarC := measurePreserving_toCircle 1
  have hae : ∀ P : Circle → Prop, (∀ᵐ w ∂haarC, P w) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle, P (AddCircle.toCircle (t : UnitAddCircle)) := fun P ↦ by
    rw [← hm.map_eq, hT.ae_map_iff]
  by_cases h0 : ∀ᵐ w ∂haarC, u w ≠ 0
  · exact .inr h0
  refine .inl ((hae _).2 ?_)
  refine ae_eq_zero_of_fourierCoeff_neg_unit (u := u ∘ AddCircle.toCircle)
    (hm.integrable_comp_of_integrable hu) (fun n hn ↦ ?_) (fun h' ↦ h0 ((hae _).2 h'))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -n = k + 1 := ⟨(-n - 1).toNat, by omega⟩
  rw [← h k, ← hm.integral_comp hT]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, hk, smul_eq_mul, mul_comm, Circle.coe_zpow]
  norm_cast

/-- An integrable function on `AddCircle T` whose Fourier coefficients of negative index vanish, and
that vanishes on a set of positive measure is zero almost everywhere (**uniqueness theorem of the
brothers Riesz**). -/
theorem ae_eq_zero_of_fourierCoeff_neg {T : ℝ} [Fact (0 < T)] {u : AddCircle T → ℂ}
    (hu : Integrable u haarAddCircle) (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0)
    (h0 : ¬ ∀ᵐ t ∂haarAddCircle, u t ≠ 0) : u =ᵐ[haarAddCircle] 0 := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  set e : AddCircle T ≃ᵐ Circle := (AddCircle.homeomorphCircle hT).toMeasurableEquiv
  have he : ⇑e = (AddCircle.toCircle : AddCircle T → Circle) :=
    funext (AddCircle.homeomorphCircle_apply hT)
  have hm : MeasurePreserving e haarAddCircle haarC := he ▸ measurePreserving_toCircle T
  have hv : Integrable (u ∘ e.symm) haarC := (hm.symm e).integrable_comp_of_integrable hu
  have hue (t : AddCircle T) : (u ∘ e.symm) (e t) = u t := by
    rw [Function.comp_apply, e.symm_apply_apply]
  have hae (P : Circle → Prop) : (∀ᵐ w ∂haarC, P w) ↔ ∀ᵐ t ∂haarAddCircle, P (e t) := by
    rw [← hm.map_eq, e.measurableEmbedding.ae_map_iff]
  have h1 (n : ℕ) : ∫ w, (u ∘ e.symm) w * (w : ℂ) ^ (n + 1) ∂haarC = 0 := by
    have h := hneg (-(n + 1 : ℕ)) (by omega)
    rw [AddCircle.fourierCoeff] at h
    rw [← hm.integral_comp e.measurableEmbedding, ← h]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [neg_neg, smul_eq_mul, hue]
    rw [mul_comm, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, he, Circle.coe_zpow,
      zpow_natCast]
  rcases ae_eq_zero_or_ae_ne_zero_circle hv h1 with h | h
  · exact ((hae _).1 h).mono fun t ht ↦ (hue t).symm.trans ht
  · exact absurd (((hae _).1 h).mono fun t ht ↦ by rwa [hue] at ht) h0

end AnalysisToolkit.Torus
