/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Coefficients
public import AnalysisToolkit.Disc.Bergman.Kernel
public import AnalysisToolkit.Special.HypergeometricBounds
import TauCeti.Analysis.Complex.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The Forelli–Rudin estimates in the unit disc and on the unit circle

For `α > -1`, `t` real and `|z| < 1` the integrals `∫ |1 - z w̄|^(-(2+α+t)) dA_α(w)` over the disc
and `∫ |1 - z ζ̄|^(-(1+t)) dσ(ζ)` over the circle, `σ` the normalized arc length, are
`₂F₁(b, b; γ; |z|²)` with `b = (γ+t)/2` and `γ = α+2`, `γ = 1`. Hence they are comparable with `1`
if `t < 0`, with `1 + log (1/(1-|z|²))` if `t = 0` and with `(1-|z|²)^(-t)` if `t > 0`. For
`t ≠ 0` the constants are explicit and sharp.

## Main results

* `lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure`,
  `lintegral_norm_one_sub_mul_conj_rpow_circle` and the two `integral_...`: the exact formulas.
* `integrable_norm_one_sub_mul_conj_rpow_bergmanMeasure`.
* `forelliRudin_disc_of_neg`, `forelliRudin_disc_of_pos`, `exists_forelliRudin_disc_zero`: the
  bounds in the disc.
* `forelliRudin_circle_of_neg`, `forelliRudin_circle_of_pos`, `exists_forelliRudin_circle_zero`:
  the bounds on the circle.
* `setLIntegral_rpow_div_norm_one_sub_mul_conj_rpow`: the exact formula for
  `∫ (1-|w|²)^α / |1 - z w̄|^β dA(w)`, `dA` the Lebesgue measure, every `β`.
* `forelliRudin_disc_volume_of_lt`, `exists_forelliRudin_disc_volume_of_eq`,
  `forelliRudin_disc_volume_of_gt`: its bounds for `β < α+2`, `β = α+2`, `β > α+2`.

**Provenance.** New: the estimates come from the exact formula. The upper bound for `t > 0` in the
disc is in MR1405591 (`Operators/ForelliRudin.lean`), and the case `α = 0`, `t = 1` in MR2006561
(`ModelKernels.lean`), both proved by splitting the disc; see also MR1612330
(`Disc/Projection.lean`). General references: H. Hedenmalm, B. Korenblum and K. Zhu, *Theory of
Bergman Spaces*, 2000; W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*, 1980.
-/

public section

open MeasureTheory Metric Set AddCircle Complex
open scoped ENNReal Real ComplexConjugate

namespace AnalysisToolkit

variable {α β t : ℝ} {z : ℂ}

private theorem norm_sq_mem_Ico (hz : ‖z‖ < 1) : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_lt_one₀ (norm_nonneg _) hz two_ne_zero⟩

private theorem norm_one_sub_mul_conj_comm (z w : ℂ) : ‖1 - w * conj z‖ = ‖1 - z * conj w‖ := by
  simpa only [mul_comm] using Complex.norm_one_sub_conj_mul_comm w z

/-- `‖1 - z w̄‖^(-2b)` is the square of the modulus of the holomorphic function
`w ↦ (1 - w z̄)^(-b)`. -/
private theorem eNorm_sq_bergmanKernel_sub_two (z w : ℂ) (b : ℝ) :
    ‖bergmanKernel (b - 2) w z‖ₑ ^ 2 = ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 * b))) := by
  rw [← ofReal_norm, norm_bergmanKernel, norm_one_sub_mul_conj_comm,
    ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (norm_nonneg _)]
  ring_nf

private theorem hasSum_bergmanKernel_sub_two {w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (b : ℝ) :
    HasSum (fun n : ℕ ↦ ((Ring.multichoose b n : ℝ) : ℂ) * conj z ^ n * w ^ n)
      (bergmanKernel (b - 2) w z) := by
  have h := hasSum_bergmanKernel hw hz (b - 2)
  rw [show (((b - 2 : ℝ)) : ℂ) + 2 = (b : ℂ) by push_cast; ring] at h
  exact h.congr_fun fun n ↦ by
    have e : Ring.multichoose (b : ℂ) n = ((Ring.multichoose b n : ℝ) : ℂ) :=
      (Ring.map_multichoose (algebraMap ℝ ℂ) b n).symm
    rw [e]
    ring

private theorem eNorm_sq_coeff (b : ℝ) (z : ℂ) (n : ℕ) :
    ‖((Ring.multichoose b n : ℝ) : ℂ) * conj z ^ n‖ₑ ^ 2 =
      ENNReal.ofReal (Ring.multichoose b n ^ 2 * (‖z‖ ^ 2) ^ n) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_pow, norm_conj,
    Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, pow_right_comm]

private theorem hasSum_sq (γ b : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose b n ^ 2 / Ring.multichoose γ n * x ^ n)
      (₂F₁ b b γ x) := by
  simpa only [sq] using hasSum_multichoose_mul_multichoose_div_mul_pow b b γ
    (by rw [abs_of_nonneg hx.1]; exact hx.2 : |x| < 1)

private theorem hypergeometric_nonneg {γ : ℝ} (hγ : 0 < γ) (b : ℝ) (hz : ‖z‖ < 1) :
    0 ≤ ₂F₁ b b γ (‖z‖ ^ 2) :=
  zero_le_one.trans (one_le_ordinaryHypergeometric_self hγ b (norm_sq_mem_Ico hz))

/-- **The exact formula in the disc**: for `α > -1`, `t` real and `|z| < 1`,
`∫ |1 - z w̄|^(-(2+α+t)) dA_α(w) = ₂F₁(b, b; α+2; |z|²)` with `b = (α+2+t)/2`. -/
theorem lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure (hα : -1 < α) (t : ℝ)
    (hz : ‖z‖ < 1) :
    ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α + t))) ∂bergmanMeasure α =
      ENNReal.ofReal (₂F₁ ((α + 2 + t) / 2) ((α + 2 + t) / 2) (α + 2) (‖z‖ ^ 2)) := by
  set b := (α + 2 + t) / 2 with hb
  have hsum := hasSum_sq (α + 2) b (norm_sq_mem_Ico hz)
  have hm (n : ℕ) : 0 < Ring.multichoose (α + 2) n := multichoose_pos (by linarith) n
  have hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum
      (fun n : ℕ ↦ ((Ring.multichoose b n : ℝ) : ℂ) * conj z ^ n * w ^ n)
      (bergmanKernel (b - 2) w z) :=
    fun w hw ↦ hasSum_bergmanKernel_sub_two hz (mem_ball_zero_iff.1 hw) b
  have h1 : ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α + t))) ∂bergmanMeasure α =
      bergmanNorm 2 α (fun w ↦ bergmanKernel (b - 2) w z) ^ 2 := by
    rw [show -(2 + α + t) = -(2 * b) by rw [hb]; ring]
    simp only [← eNorm_sq_bergmanKernel_sub_two]
    exact TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero
      (aestronglyMeasurable_bergmanMeasure α
        (differentiableOn_bergmanKernel hz (b - 2)).continuousOn)
  rw [h1, bergmanNorm_two_sq_of_hasSum hα hf, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by have := hm n; positivity) hsum.summable]
  refine tsum_congr fun n ↦ ?_
  rw [eNorm_sq_coeff, factorial_mul_Gamma_div_Gamma_eq_inv_multichoose (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **The exact formula on the circle**: for `t` real and `|z| < 1`,
`∫ |1 - z ζ̄|^(-(1+t)) dσ(ζ) = ₂F₁(b, b; 1; |z|²)` with `b = (1+t)/2`. -/
theorem lintegral_norm_one_sub_mul_conj_rpow_circle (t : ℝ) (hz : ‖z‖ < 1) :
    ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)))
        ∂haarAddCircle =
      ENNReal.ofReal (₂F₁ ((1 + t) / 2) ((1 + t) / 2) 1 (‖z‖ ^ 2)) := by
  set b := (1 + t) / 2 with hb
  have hsum := hasSum_sq 1 b (norm_sq_mem_Ico hz)
  have hd := diffContOnCl_bergmanKernel hz (b - 2)
  have hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum
      (fun n : ℕ ↦ ((Ring.multichoose b n : ℝ) : ℂ) * conj z ^ n * w ^ n)
      (bergmanKernel (b - 2) w z) :=
    fun w hw ↦ hasSum_bergmanKernel_sub_two hz (mem_ball_zero_iff.1 hw) b
  have hc : Continuous fun x : UnitAddCircle ↦ bergmanKernel (b - 2) (toCircle x) z :=
    hd.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_toCircle) fun x ↦ by
      simp [closure_ball (0 : ℂ) one_ne_zero]
  have h1 : ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)))
        ∂haarAddCircle = hardyNorm 2 (fun w ↦ bergmanKernel (b - 2) w z) ^ 2 := by
    rw [show -(1 + t) = -(2 * b) by rw [hb]; ring, hardyNorm_eq_eLpNorm hd]
    simp only [← eNorm_sq_bergmanKernel_sub_two]
    exact TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero hc.aestronglyMeasurable
  rw [h1, hardyNorm_two_sq_of_hasSum hf, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by rw [Ring.multichoose_one]; positivity)
      hsum.summable]
  refine tsum_congr fun n ↦ ?_
  rw [eNorm_sq_coeff, Ring.multichoose_one, div_one]

/-! ## Integrability and the Bochner integrals -/

private theorem integral_eq_of_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ} {S : ℝ} (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x) (hS : 0 ≤ S)
    (h : ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ENNReal.ofReal S) : ∫ x, F x ∂μ = S := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hF.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal hS]

/-- `w ↦ |1 - z w̄|^(-(2+α+t))` is integrable for `dA_α`, for `α > -1`, every real `t` and
`|z| < 1`. -/
theorem integrable_norm_one_sub_mul_conj_rpow_bergmanMeasure (hα : -1 < α) (t : ℝ)
    (hz : ‖z‖ < 1) :
    Integrable (fun w ↦ ‖1 - z * conj w‖ ^ (-(2 + α + t))) (bergmanMeasure α) := by
  have hm : Measurable fun w : ℂ ↦ ‖1 - z * conj w‖ ^ (-(2 + α + t)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity),
    lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hα t hz]
  exact ENNReal.ofReal_lt_top

/-- **The exact formula in the disc**, Bochner integral: for `α > -1`, `t` real and `|z| < 1`,
`∫ |1 - z w̄|^(-(2+α+t)) dA_α(w) = ₂F₁(b, b; α+2; |z|²)` with `b = (α+2+t)/2`. -/
theorem integral_norm_one_sub_mul_conj_rpow_bergmanMeasure (hα : -1 < α) (t : ℝ)
    (hz : ‖z‖ < 1) :
    ∫ w, ‖1 - z * conj w‖ ^ (-(2 + α + t)) ∂bergmanMeasure α =
      ₂F₁ ((α + 2 + t) / 2) ((α + 2 + t) / 2) (α + 2) (‖z‖ ^ 2) :=
  integral_eq_of_lintegral (by fun_prop) (fun _ ↦ by positivity)
    (hypergeometric_nonneg (by linarith) _ hz)
    (lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hα t hz)

/-- **The exact formula on the circle**, Bochner integral: for `t` real and `|z| < 1`,
`∫ |1 - z ζ̄|^(-(1+t)) dσ(ζ) = ₂F₁(b, b; 1; |z|²)` with `b = (1+t)/2`. -/
theorem integral_norm_one_sub_mul_conj_rpow_circle (t : ℝ) (hz : ‖z‖ < 1) :
    ∫ x : UnitAddCircle, ‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)) ∂haarAddCircle =
      ₂F₁ ((1 + t) / 2) ((1 + t) / 2) 1 (‖z‖ ^ 2) := by
  have : Continuous fun x : UnitAddCircle ↦ (toCircle x : ℂ) :=
    continuous_subtypeVal.comp continuous_toCircle
  exact integral_eq_of_lintegral (Measurable.pow_const (by fun_prop) _) (fun _ ↦ by positivity)
    (hypergeometric_nonneg one_pos _ hz) (lintegral_norm_one_sub_mul_conj_rpow_circle t hz)

/-! ## The bounds in the disc -/

/-- **Forelli–Rudin, disc, `t < 0`**: for `α > -1` and `|z| < 1`,
`1 ≤ ∫ |1 - z w̄|^(-(2+α+t)) dA_α(w) ≤ Γ(α+2) Γ(-t) / Γ((α+2-t)/2)²`. The constants are sharp
and depend on `α` and `t` only. -/
theorem forelliRudin_disc_of_neg (hα : -1 < α) (ht : t < 0) (hz : ‖z‖ < 1) :
    1 ≤ ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α + t))) ∂bergmanMeasure α ∧
      ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α + t))) ∂bergmanMeasure α ≤
        ENNReal.ofReal (Real.Gamma (α + 2) * Real.Gamma (-t) /
          Real.Gamma ((α + 2 - t) / 2) ^ 2) := by
  rw [lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hα t hz, ← ENNReal.ofReal_one]
  exact (ordinaryHypergeometric_bounds_of_neg (by linarith) ht (norm_sq_mem_Ico hz)).imp
    ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, disc, `t > 0`**: for `α > -1` and `|z| < 1`,
`(1-|z|²)^(-t) ≤ ∫ |1 - z w̄|^(-(2+α+t)) dA_α(w) ≤ Γ(α+2) Γ(t) / Γ((α+2+t)/2)² (1-|z|²)^(-t)`.
The constants are sharp and depend on `α` and `t` only. -/
theorem forelliRudin_disc_of_pos (hα : -1 < α) (ht : 0 < t) (hz : ‖z‖ < 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-t)) ≤
        ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α + t))) ∂bergmanMeasure α ∧
      ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α + t))) ∂bergmanMeasure α ≤
        ENNReal.ofReal (Real.Gamma (α + 2) * Real.Gamma t / Real.Gamma ((α + 2 + t) / 2) ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (-t)) := by
  rw [lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hα t hz]
  exact (ordinaryHypergeometric_bounds_of_pos (by linarith) ht (norm_sq_mem_Ico hz)).imp
    ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, disc, `t = 0`**: `∫ |1 - z w̄|^(-(2+α)) dA_α(w)` is comparable with
`1 + log (1/(1-|z|²))`, for `|z| < 1` and `α > -1`, with constants that depend on `α` only. -/
theorem exists_forelliRudin_disc_zero (hα : -1 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) ≤
          ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α))) ∂bergmanMeasure α ∧
        ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(2 + α))) ∂bergmanMeasure α ≤
          ENNReal.ofReal (C * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_ordinaryHypergeometric_bounds_zero (by linarith : 0 < α + 2)
  refine ⟨c, C, hc, hC, fun z hz ↦ ?_⟩
  have e := lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hα 0 hz
  rw [add_zero, add_zero] at e
  rw [e]
  exact (h _ (norm_sq_mem_Ico hz)).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-! ## The bounds on the circle -/

/-- **Forelli–Rudin, circle, `t < 0`**: for `|z| < 1`,
`1 ≤ ∫ |1 - z ζ̄|^(-(1+t)) dσ(ζ) ≤ Γ(-t) / Γ((1-t)/2)²`. The constants are sharp and depend on
`t` only. -/
theorem forelliRudin_circle_of_neg (ht : t < 0) (hz : ‖z‖ < 1) :
    1 ≤ ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)))
          ∂haarAddCircle ∧
      ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)))
          ∂haarAddCircle ≤ ENNReal.ofReal (Real.Gamma (-t) / Real.Gamma ((1 - t) / 2) ^ 2) := by
  rw [lintegral_norm_one_sub_mul_conj_rpow_circle t hz, ← ENNReal.ofReal_one]
  have h := ordinaryHypergeometric_bounds_of_neg one_pos ht (norm_sq_mem_Ico hz)
  rw [Real.Gamma_one, one_mul] at h
  exact h.imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, circle, `t > 0`**: for `|z| < 1`,
`(1-|z|²)^(-t) ≤ ∫ |1 - z ζ̄|^(-(1+t)) dσ(ζ) ≤ Γ(t) / Γ((1+t)/2)² (1-|z|²)^(-t)`. The constants
are sharp and depend on `t` only. -/
theorem forelliRudin_circle_of_pos (ht : 0 < t) (hz : ‖z‖ < 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-t)) ≤
        ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)))
          ∂haarAddCircle ∧
      ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖ ^ (-(1 + t)))
          ∂haarAddCircle ≤
        ENNReal.ofReal (Real.Gamma t / Real.Gamma ((1 + t) / 2) ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (-t)) := by
  rw [lintegral_norm_one_sub_mul_conj_rpow_circle t hz]
  have h := ordinaryHypergeometric_bounds_of_pos one_pos ht (norm_sq_mem_Ico hz)
  rw [Real.Gamma_one, one_mul] at h
  exact h.imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, circle, `t = 0`**: `∫ |1 - z ζ̄|^(-1) dσ(ζ)` is comparable with
`1 + log (1/(1-|z|²))`, for `|z| < 1`, with absolute constants. -/
theorem exists_forelliRudin_circle_zero :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) ≤
          ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖⁻¹)
            ∂haarAddCircle ∧
        ∫⁻ x : UnitAddCircle, ENNReal.ofReal (‖1 - z * conj (toCircle x : ℂ)‖⁻¹)
            ∂haarAddCircle ≤ ENNReal.ofReal (C * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_ordinaryHypergeometric_bounds_zero one_pos
  refine ⟨c, C, hc, hC, fun z hz ↦ ?_⟩
  have e := lintegral_norm_one_sub_mul_conj_rpow_circle 0 hz
  simp only [add_zero, Real.rpow_neg_one] at e
  rw [e]
  exact (h _ (norm_sq_mem_Ico hz)).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-! ## The form with the Lebesgue measure and a free exponent -/

/-- **The exact formula with the Lebesgue measure** `dA`: for `α > -1`, every real `β` and
`|z| < 1`, `∫_𝔻 (1-|w|²)^α / |1 - z w̄|^β dA(w) = π/(α+1) ₂F₁(β/2, β/2; α+2; |z|²)`. -/
theorem setLIntegral_rpow_div_norm_one_sub_mul_conj_rpow (hα : -1 < α) (β : ℝ) (hz : ‖z‖ < 1) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) =
      ENNReal.ofReal (π / (α + 1) * ₂F₁ (β / 2) (β / 2) (α + 2) (‖z‖ ^ 2)) := by
  have hα1 : 0 < α + 1 := by linarith
  have h := lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hα (β - α - 2) hz
  rw [show (α + 2 + (β - α - 2)) / 2 = β / 2 by ring] at h
  rw [ENNReal.ofReal_mul (by positivity), ← h, lintegral_bergmanMeasure,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have h1 : 0 ≤ (1 - ‖w‖ ^ 2) ^ α := Real.rpow_nonneg
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hw)).le _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show -(2 + α + (β - α - 2)) = -β by ring, Real.rpow_neg (norm_nonneg _)]
  congr 1
  field_simp

/-- **Forelli–Rudin with a free exponent, `β < α+2`**: for `α > -1` and `|z| < 1`,
`π/(α+1) ≤ ∫_𝔻 (1-|w|²)^α / |1 - z w̄|^β dA(w) ≤`
`π/(α+1) Γ(α+2) Γ(α+2-β) / Γ(α+2-β/2)²`. The constants are sharp and depend on `α` and `β`
only. -/
theorem forelliRudin_disc_volume_of_lt (hα : -1 < α) (hβ : β < α + 2) (hz : ‖z‖ < 1) :
    ENNReal.ofReal (π / (α + 1)) ≤
        ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) ∧
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) ≤
        ENNReal.ofReal (π / (α + 1) *
          (Real.Gamma (α + 2) * Real.Gamma (α + 2 - β) / Real.Gamma (α + 2 - β / 2) ^ 2)) := by
  have hk : 0 ≤ π / (α + 1) := div_nonneg Real.pi_pos.le (by linarith)
  have h := ordinaryHypergeometric_bounds_of_neg (by linarith : 0 < α + 2)
    (by linarith : β - α - 2 < 0) (norm_sq_mem_Ico hz)
  rw [show (α + 2 + (β - α - 2)) / 2 = β / 2 by ring, show -(β - α - 2) = α + 2 - β by ring,
    show (α + 2 - (β - α - 2)) / 2 = α + 2 - β / 2 by ring] at h
  rw [setLIntegral_rpow_div_norm_one_sub_mul_conj_rpow hα β hz]
  exact ⟨ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hk h.1),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.2 hk)⟩

/-- **Forelli–Rudin with a free exponent, `β = α+2`**: for `α > -1` the integral
`∫_𝔻 (1-|w|²)^α / |1 - z w̄|^β dA(w)` is comparable with `1 + log (1/(1-|z|²))` for `|z| < 1`,
with constants that depend on `α` only. -/
theorem exists_forelliRudin_disc_volume_of_eq (hα : -1 < α) (hβ : β = α + 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) ≤
          ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) ∧
        ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) ≤
          ENNReal.ofReal (C * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_ordinaryHypergeometric_bounds_zero (by linarith : 0 < α + 2)
  have hk : 0 < π / (α + 1) := div_pos Real.pi_pos (by linarith)
  refine ⟨π / (α + 1) * c, π / (α + 1) * C, mul_pos hk hc, mul_pos hk hC, fun z hz ↦ ?_⟩
  rw [setLIntegral_rpow_div_norm_one_sub_mul_conj_rpow hα _ hz, hβ, mul_assoc, mul_assoc]
  have := h (‖z‖ ^ 2) (norm_sq_mem_Ico hz)
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left this.1 hk.le),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left this.2 hk.le)⟩

/-- **Forelli–Rudin with a free exponent, `β > α+2`**: for `α > -1` and `|z| < 1` the integral
`∫_𝔻 (1-|w|²)^α / |1 - z w̄|^β dA(w)` lies between `π/(α+1) (1-|z|²)^(α+2-β)` and
`π/(α+1) Γ(α+2) Γ(β-α-2) / Γ(β/2)² (1-|z|²)^(α+2-β)`. The constants are sharp and depend on `α`
and `β` only. -/
theorem forelliRudin_disc_volume_of_gt (hα : -1 < α) (hβ : α + 2 < β) (hz : ‖z‖ < 1) :
    ENNReal.ofReal (π / (α + 1) * (1 - ‖z‖ ^ 2) ^ (α + 2 - β)) ≤
        ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) ∧
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - z * conj w‖ ^ β) ≤
        ENNReal.ofReal (π / (α + 1) *
          (Real.Gamma (α + 2) * Real.Gamma (β - α - 2) / Real.Gamma (β / 2) ^ 2) *
            (1 - ‖z‖ ^ 2) ^ (α + 2 - β)) := by
  have hk : 0 ≤ π / (α + 1) := div_nonneg Real.pi_pos.le (by linarith)
  have h := ordinaryHypergeometric_bounds_of_pos (by linarith : 0 < α + 2)
    (by linarith : 0 < β - α - 2) (norm_sq_mem_Ico hz)
  rw [show (α + 2 + (β - α - 2)) / 2 = β / 2 by ring,
    show -(β - α - 2) = α + 2 - β by ring] at h
  rw [setLIntegral_rpow_div_norm_one_sub_mul_conj_rpow hα β hz, mul_assoc]
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.1 hk),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.2 hk)⟩

end AnalysisToolkit
