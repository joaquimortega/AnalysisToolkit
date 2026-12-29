/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.Hardy.Basic
public import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Poisson integrals on the circle

The Poisson integral `circlePoissonIntegral v z = ∫ P(z, e^{2πis}) v(s) ds` of a function on
`UnitAddCircle` with values in a real normed space, `P` the Poisson kernel `poissonKernel` of
Mathlib.

## Main results

* `AnalysisToolkit.eNorm_circlePoissonIntegral_le`, `continuous_circlePoissonIntegral`.
* `AnalysisToolkit.eLpNorm_circlePoissonIntegral_le`: the Poisson means
  `t ↦ circlePoissonIntegral v (ρ e^{2πit})` are contractions of `L^p`, `1 ≤ p ≤ ∞`.
* `AnalysisToolkit.tendsto_circlePoissonIntegral_of_continuous`,
  `tendsto_eLpNorm_circlePoissonIntegral_sub` (in `L^p`, `1 ≤ p < ∞`),
  `exists_seq_ae_tendsto_circlePoissonIntegral`.

Tau Ceti has the Poisson integral of real data on a circle of the plane
(`TauCeti.planarPoissonIntegral`), with its harmonicity and boundary values for continuous data,
and on the ball (`TauCeti.ballPoissonIntegral`). For real data on the unit circle the two agree:
`AnalysisToolkit.circlePoissonIntegral_eq_planarPoissonIntegral`.

**Provenance.** `ContractiveHardy/Riesz/Poisson.lean` of MR3858278, compared with the part on
Poisson means of `SchwarzConverse/Vanishing.lean` of MR4198688 (same author, Apache-2.0). Changed:
the convergence, stated in the sources for `p = 1` and scalar values, holds here for
`1 ≤ p < ∞` and values in a Banach space, with a proof by the continuity of translations.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} {ρ : ℝ} {z : ℂ}

/-- The Poisson integral `∫ P(z, e^{2πis}) v(s) ds` of a function `v` on the circle at the point
`z` of the disc, with `ds` the normalized Haar measure.

The values outside the disc are not those of a Poisson integral. At `‖z‖ = 1` the kernel vanishes,
so the value is `0` and not `v`. The value is also the junk value `0` of the Bochner integral if the
integrand is not integrable or `E` is not complete. -/
@[expose] noncomputable def circlePoissonIntegral (v : UnitAddCircle → E) (z : ℂ) : E :=
  ∫ s : UnitAddCircle, poissonKernel 0 z (toCircle s) • v s ∂haarAddCircle

/-- For real data on the unit circle, `circlePoissonIntegral` is Tau Ceti's
`TauCeti.planarPoissonIntegral` of the unit circle. -/
theorem circlePoissonIntegral_eq_planarPoissonIntegral (g : ℂ → ℝ) (z : ℂ) :
    circlePoissonIntegral (fun t : UnitAddCircle ↦ g (toCircle t)) z =
      TauCeti.planarPoissonIntegral g 0 1 z := by
  rw [TauCeti.planarPoissonIntegral_def, ← integral_haarAddCircle_comp_toCircle (T := 1)]
  simp [circlePoissonIntegral]

/-! ### The Poisson kernel -/

/-- The Poisson kernel of a point of the disc is nonnegative on the circle. -/
private theorem poissonKernel_circle_nonneg (hz : ‖z‖ < 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 z (toCircle s) :=
  TauCeti.poissonKernel_nonneg (by simpa using hz.le)

/-- The norm of the Poisson kernel has integral one. -/
private theorem lintegral_eNorm_poissonKernel (hz : ‖z‖ < 1) :
    ∫⁻ s : UnitAddCircle, ‖poissonKernel 0 z (toCircle s)‖ₑ ∂haarAddCircle = 1 := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm
    (TauCeti.continuous_poissonKernel_toCircle hz).integrable_of_compactSpace]
  simp_rw [Real.norm_of_nonneg (poissonKernel_circle_nonneg hz _)]
  rw [TauCeti.integral_poissonKernel_toCircle hz, ENNReal.ofReal_one]

/-- The Poisson kernel at two points of the circle depends only on the angle between them. -/
private theorem poissonKernel_mul_toCircle_add (ρ : ℝ) (t u : UnitAddCircle) :
    poissonKernel 0 (ρ * toCircle t) (toCircle (t + u)) = poissonKernel 0 ρ (toCircle u) := by
  have h : (toCircle (t + u) : ℂ) - ρ * toCircle t = toCircle t * (toCircle u - ρ) := by
    rw [toCircle_add, Circle.coe_mul]
    ring
  simp only [poissonKernel_def, sub_zero, h, norm_mul, Circle.norm_coe, one_mul, mul_one]

/-- The Poisson kernel on a circle of radius `ρ < 1` is continuous in both variables. -/
private theorem continuous_poissonKernel_mul_toCircle (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ * toCircle p.1) (toCircle p.2) := by
  have he : Continuous fun t : UnitAddCircle ↦ (toCircle t : ℂ) :=
    continuous_subtypeVal.comp continuous_toCircle
  have h1 : Continuous fun p : UnitAddCircle × UnitAddCircle ↦ (ρ : ℂ) * toCircle p.1 :=
    continuous_const.mul (he.comp continuous_fst)
  have h2 := he.comp (continuous_snd (X := UnitAddCircle))
  simp only [poissonKernel_def, sub_zero]
  refine ((h2.norm.pow 2).sub (h1.norm.pow 2)).div ((h2.sub h1).norm.pow 2) fun p ↦
    pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_))
  have h3 : ‖(ρ : ℂ) * toCircle p.1‖ = ρ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ.1]
  rw [← show (toCircle p.2 : ℂ) = ρ * toCircle p.1 from h, Circle.norm_coe] at h3
  exact hρ.2.ne h3.symm

/-! ### Poisson means -/

/-- The integrand of the Poisson integral is integrable. -/
theorem integrable_poissonKernel_smul {v : UnitAddCircle → E} (hv : Integrable v haarAddCircle)
    (hz : ‖z‖ < 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) • v s) haarAddCircle := by
  have hc : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) :=
    TauCeti.continuous_poissonKernel_toCircle hz
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hv.bdd_smul C hc.aestronglyMeasurable (ae_of_all _ fun s ↦ hC s (mem_univ s))

/-- The Poisson integral of a difference. -/
theorem circlePoissonIntegral_sub {v w : UnitAddCircle → E} (hv : Integrable v haarAddCircle)
    (hw : Integrable w haarAddCircle) (hz : ‖z‖ < 1) :
    circlePoissonIntegral (v - w) z = circlePoissonIntegral v z - circlePoissonIntegral w z := by
  simp only [circlePoissonIntegral, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_poissonKernel_smul hv hz) (integrable_poissonKernel_smul hw hz)

/-- The Poisson integral takes its values in the balls centred at `0` that contain almost all values
of the function. -/
theorem eNorm_circlePoissonIntegral_le {v : UnitAddCircle → E} {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂haarAddCircle, ‖v s‖ₑ ≤ C) (hz : ‖z‖ < 1) : ‖circlePoissonIntegral v z‖ₑ ≤ C := by
  have hm : Measurable fun s : UnitAddCircle ↦ ‖poissonKernel 0 z (toCircle s)‖ₑ :=
    (TauCeti.continuous_poissonKernel_toCircle hz).measurable.eNorm
  calc ‖circlePoissonIntegral v z‖ₑ
      ≤ ∫⁻ s, ‖poissonKernel 0 z (toCircle s) • v s‖ₑ ∂haarAddCircle :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s, ‖poissonKernel 0 z (toCircle s)‖ₑ * C ∂haarAddCircle :=
        lintegral_mono_ae (hC.mono fun s hs ↦ by rw [eNorm_smul]; gcongr)
    _ = C := by rw [lintegral_mul_const _ hm, lintegral_eNorm_poissonKernel hz, one_mul]

/-- The Poisson means are continuous. -/
theorem continuous_circlePoissonIntegral {v : UnitAddCircle → E} (hv : Integrable v haarAddCircle)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ circlePoissonIntegral v (ρ * toCircle t) := by
  have hK := continuous_poissonKernel_mul_toCircle hρ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine continuous_of_dominated (bound := fun s ↦ C * ‖v s‖) (fun t ↦
    (integrable_poissonKernel_smul hv (mem_ball_zero_iff.1
      (mul_toCircle_mem_ball hρ t))).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun s ↦ ?_) (hv.norm.const_mul C) (ae_of_all _ fun s ↦ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC (t, s) (mem_univ _)) (norm_nonneg _)
  · exact (hK.comp (continuous_id.prodMk continuous_const)).smul continuous_const

/-- The Poisson means as a convolution. -/
private theorem circlePoissonIntegral_mul_toCircle (v : UnitAddCircle → E) (ρ : ℝ)
    (t : UnitAddCircle) :
    circlePoissonIntegral v (ρ * toCircle t) =
      ∫ u : UnitAddCircle, poissonKernel 0 ρ (toCircle u) • v (t + u) ∂haarAddCircle := by
  rw [circlePoissonIntegral, ← integral_add_left_eq_self _ t]
  simp only [poissonKernel_mul_toCircle_add]

/-- The Poisson means are contractions of `L^p(𝕋)`, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_circlePoissonIntegral_le {v : UnitAddCircle → E} (hp : 1 ≤ p)
    (hv : MemLp v p haarAddCircle)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ circlePoissonIntegral v (ρ * toCircle t)) p haarAddCircle ≤
      eLpNorm v p haarAddCircle := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top
        (continuous_circlePoissonIntegral (hv.integrable hp) hρ).aestronglyMeasurable,
      eLpNorm_exponent_top hv.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ eNorm_circlePoissonIntegral_le
      (eNorm_ae_le_eLpNormEssSup v haarAddCircle)
      (mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ t)))
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2
  have hP : Continuous fun u : UnitAddCircle ↦ poissonKernel 0 ρ (toCircle u) :=
    TauCeti.continuous_poissonKernel_toCircle hρ1
  have hmeas : AEStronglyMeasurable (fun x : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 ρ (toCircle x.2) • v (x.1 + x.2)) (haarAddCircle.prod haarAddCircle) :=
    (hP.comp continuous_snd).aestronglyMeasurable.smul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add haarAddCircle haarAddCircle))
  have he (u : UnitAddCircle) :
      eLpNorm (fun t ↦ poissonKernel 0 ρ (toCircle u) • v (t + u)) p haarAddCircle =
        ‖poissonKernel 0 ρ (toCircle u)‖ₑ * eLpNorm v p haarAddCircle := by
    rw [← eLpNorm_comp_measurePreserving hv.aestronglyMeasurable
      (measurePreserving_add_right haarAddCircle u)]
    exact eLpNorm_const_smul _ (v ∘ fun t ↦ t + u) p haarAddCircle
  simp only [circlePoissonIntegral_mul_toCircle]
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
    (F := fun t u ↦ poissonKernel 0 ρ (toCircle u) • v (t + u)) hmeas hp hpt).trans_eq ?_
  simp_rw [he]
  rw [lintegral_mul_const _ hP.measurable.eNorm, lintegral_eNorm_poissonKernel hρ1, one_mul]

/-! ### Convergence to the boundary values -/

/-- The Poisson means of a continuous real function converge pointwise. -/
private theorem tendsto_circlePoissonIntegral_of_continuous_real {v : UnitAddCircle → ℝ}
    (hv : Continuous v)
    (t : UnitAddCircle) :
    Tendsto (fun ρ : ℝ ↦ circlePoissonIntegral v (ρ * toCircle t)) (𝓝[<] 1) (𝓝 (v t)) := by
  -- `v` is the restriction to the circle of a function `G` on the plane
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (isClosed_sphere (x := (0 : ℂ))
    (ε := 1)) ⟨fun z ↦ v (e.symm z), hv.comp e.symm.continuous⟩
  have hGv (s : UnitAddCircle) : G (toCircle s) = v s := by
    have h : G (e s) = v (e.symm (e s)) := DFunLike.congr_fun hG (e s)
    rwa [e.symm_apply_apply, AddCircle.homeomorphCircle_apply] at h
  have h := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) (z := toCircle t)
    G.continuous.continuousOn (by simp)
  have hpath : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t) (𝓝[<] 1)
      (𝓝[ball (0 : ℂ) |1|] (toCircle t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t := by fun_prop
      simpa using (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      rw [abs_one]
      exact mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t
  rw [hGv] at h
  refine (h.comp hpath).congr fun ρ ↦ ?_
  rw [Function.comp_apply, TauCeti.planarPoissonIntegral_def,
    ← integral_haarAddCircle_comp_toCircle (T := 1)]
  simp only [add_zero]
  simp only [Complex.ofReal_one, one_mul, Pi.smul_apply', hGv, circlePoissonIntegral]

/-- The error of a Poisson mean as an average of the differences `v(t + u) - v(t)`. -/
private theorem circlePoissonIntegral_sub_apply [CompleteSpace E] {v : UnitAddCircle → E}
    (hv : Integrable v haarAddCircle) (hρ : ρ ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    circlePoissonIntegral v (ρ * toCircle t) - v t =
      ∫ u : UnitAddCircle, poissonKernel 0 ρ (toCircle u) • (v (t + u) - v t)
        ∂haarAddCircle := by
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2
  have hP : Integrable (fun u : UnitAddCircle ↦ poissonKernel 0 ρ (toCircle u)) haarAddCircle :=
    (TauCeti.continuous_poissonKernel_toCircle hρ1).integrable_of_compactSpace
  have h1 := integrable_poissonKernel_smul (hv.comp_add_left t) hρ1
  simp only [smul_sub]
  rw [integral_sub h1 (hP.smul_const _), integral_smul_const,
    TauCeti.integral_poissonKernel_toCircle hρ1, one_smul, circlePoissonIntegral_mul_toCircle]

/-- The Poisson means `circlePoissonIntegral w ρ` of a continuous real function that vanishes at
`0` tend to `0`. -/
private theorem tendsto_integral_poissonKernel_mul_zero {w : UnitAddCircle → ℝ}
    (hw : Continuous w) (h0 : w 0 = 0) :
    Tendsto (fun ρ : ℝ ↦ circlePoissonIntegral w ρ) (𝓝[<] 1) (𝓝 0) := by
  simpa [h0] using tendsto_circlePoissonIntegral_of_continuous_real hw 0

/-- The Poisson means of a continuous function converge to it at every point of the circle. -/
theorem tendsto_circlePoissonIntegral_of_continuous [CompleteSpace E] {v : UnitAddCircle → E}
    (hv : Continuous v) (t : UnitAddCircle) :
    Tendsto (fun ρ : ℝ ↦ circlePoissonIntegral v (ρ * toCircle t)) (𝓝[<] 1) (𝓝 (v t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw : Continuous fun u : UnitAddCircle ↦ ‖v (t + u) - v t‖ := by fun_prop
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_integral_poissonKernel_mul_zero hw (by simp))
  filter_upwards [Ico_mem_nhdsLT one_pos] with ρ hρ
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2
  rw [circlePoissonIntegral_sub_apply hv.integrable_of_compactSpace hρ]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun u ↦ ?_))
  simp only [norm_smul, smul_eq_mul, Real.norm_of_nonneg (poissonKernel_circle_nonneg hρ1 u)]

/-- The `L^p` error of a Poisson mean is at most the Poisson average of the `L^p` norms of the
differences of translates. -/
private theorem eLpNorm_circlePoissonIntegral_sub_le [CompleteSpace E]
    {v : UnitAddCircle → E} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) (hv : MemLp v p haarAddCircle) (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hfin : ∀ u : UnitAddCircle, eLpNorm (fun t ↦ v (u + t) - v t) p haarAddCircle ≠ ∞)
    (hω : Continuous fun u : UnitAddCircle ↦
      (eLpNorm (fun t ↦ v (u + t) - v t) p haarAddCircle).toReal) :
    eLpNorm (fun t : UnitAddCircle ↦ circlePoissonIntegral v (ρ * toCircle t) - v t) p
        haarAddCircle ≤
      ENNReal.ofReal (circlePoissonIntegral (fun u : UnitAddCircle ↦
        (eLpNorm (fun t ↦ v (u + t) - v t) p haarAddCircle).toReal) ρ) := by
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2
  have hP : Continuous fun u : UnitAddCircle ↦ poissonKernel 0 ρ (toCircle u) :=
    TauCeti.continuous_poissonKernel_toCircle hρ1
  have hmeas : AEStronglyMeasurable (fun x : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 ρ (toCircle x.2) • (v (x.1 + x.2) - v x.1))
      (haarAddCircle.prod haarAddCircle) :=
    (hP.comp continuous_snd).aestronglyMeasurable.smul
      ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add haarAddCircle haarAddCircle)).sub
        hv.aestronglyMeasurable.comp_fst)
  have he (u : UnitAddCircle) :
      eLpNorm (fun t ↦ poissonKernel 0 ρ (toCircle u) • (v (t + u) - v t)) p haarAddCircle =
        ‖poissonKernel 0 ρ (toCircle u)‖ₑ *
          eLpNorm (fun t ↦ v (u + t) - v t) p haarAddCircle := by
    simp only [add_comm u]
    exact eLpNorm_const_smul _ (fun t ↦ v (t + u) - v t) p haarAddCircle
  have e : (fun t : UnitAddCircle ↦ circlePoissonIntegral v (ρ * toCircle t) - v t) = fun t ↦
      ∫ u : UnitAddCircle, poissonKernel 0 ρ (toCircle u) • (v (t + u) - v t) ∂haarAddCircle :=
    funext (circlePoissonIntegral_sub_apply (hv.integrable hp) hρ)
  rw [e]
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
    (F := fun t u ↦ poissonKernel 0 ρ (toCircle u) • (v (t + u) - v t))
    hmeas hp hpt).trans_eq ?_
  have h0 (u : UnitAddCircle) := poissonKernel_circle_nonneg hρ1 u
  rw [circlePoissonIntegral, ofReal_integral_eq_lintegral_ofReal
    (hP.fun_smul hω).integrable_of_compactSpace
    (.of_forall fun u ↦ mul_nonneg (h0 u) ENNReal.toReal_nonneg)]
  refine lintegral_congr fun u ↦ ?_
  rw [he, Real.eNorm_of_nonneg (h0 u), smul_eq_mul, ENNReal.ofReal_mul (h0 u),
    ENNReal.ofReal_toReal (hfin u)]

omit [NormedSpace ℝ E] in
/-- Translations are continuous in `L^p(𝕋)`, `1 ≤ p < ∞`. -/
private theorem continuous_eLpNorm_translate_sub {v : UnitAddCircle → E}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hv : MemLp v p haarAddCircle) :
    Continuous fun u : UnitAddCircle ↦
      eLpNorm (fun t ↦ v (u + t) - v t) p haarAddCircle := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  set V := hv.toLp v
  have h : Continuous fun u : UnitAddCircle ↦ ‖(DomAddAct.mk u +ᵥ V) - V‖ₑ := by fun_prop
  refine h.congr fun u ↦ ?_
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  have hVv : V =ᵐ[haarAddCircle] v := hv.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (DomAddAct.mk u +ᵥ V) V, DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk u) V,
    hVv, (measurePreserving_add_left haarAddCircle u).quasiMeasurePreserving.ae_eq_comp hVv]
    with t h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [h1, Pi.sub_apply, h2, Equiv.symm_apply_apply, vadd_eq_add, h3, h4]

/-- **Convergence in `L^p`**: the Poisson means of `v ∈ L^p(𝕋)`, `1 ≤ p < ∞`, converge to `v` in
`L^p(𝕋)`. -/
theorem tendsto_eLpNorm_circlePoissonIntegral_sub [CompleteSpace E]
    {v : UnitAddCircle → E} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) (hv : MemLp v p haarAddCircle) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm
      (fun t : UnitAddCircle ↦ circlePoissonIntegral v (ρ * toCircle t) - v t) p
      haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  set ω := fun u : UnitAddCircle ↦ eLpNorm (fun t ↦ v (u + t) - v t) p haarAddCircle
  have hfin (u) : ω u ≠ ∞ := by
    have h := (hv.comp_measurePreserving (measurePreserving_add_left haarAddCircle u)).sub hv
    exact ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').1 h).ne
  have hω : Continuous fun u ↦ (ω u).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      (continuous_eLpNorm_translate_sub hp hpt hv) hfin
  have h0 : (ω 0).toReal = 0 := by simp [ω]
  have hlim := ENNReal.tendsto_ofReal (tendsto_integral_poissonKernel_mul_zero hω h0)
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ico_mem_nhdsLT one_pos] with ρ hρ
  exact eLpNorm_circlePoissonIntegral_sub_le hp hpt hv hρ hfin hω

/-- Along a subsequence of radii the Poisson means of an integrable function converge to it almost
everywhere. -/
theorem exists_seq_ae_tendsto_circlePoissonIntegral [CompleteSpace E] {v : UnitAddCircle → E}
    (hv : Integrable v haarAddCircle) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[<] 1)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ circlePoissonIntegral v (r (ns n) * toCircle t)) atTop (𝓝 (v t)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 1)
    (f := fun (n : ℕ) (t : UnitAddCircle) ↦ circlePoissonIntegral v (r n * toCircle t)) one_ne_zero
    ((tendsto_eLpNorm_circlePoissonIntegral_sub le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hv)).comp hr)).exists_seq_tendsto_ae

end AnalysisToolkit
