/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.ForelliRudin
import TauCeti.Analysis.Complex.Basic

/-!
# The norms of the Bergman kernel of the disc

The norm in `A^p_β`, `β > -1`, of the kernel `K_α(·, w) = (1 - · w̄)^(-(α+2))`, for `|w| < 1`.
Put `t = p (α+2) - (β+2)`.

## Main results

* `bergmanNorm_bergmanKernel_rpow`: `‖K_α(·,w)‖_{p,β}^p = ₂F₁(b, b; β+2; |w|²)`,
  `b = p (α+2) / 2`.
* `bergmanNorm_bergmanKernel_of_lt`: for `p (α+2) < β+2`, `0 < p < ∞`, the norm lies between `1`
  and an explicit constant.
* `exists_bergmanNorm_bergmanKernel_of_eq`: for `p (α+2) = β+2` it is comparable with
  `(1 + log (1/(1-|w|²)))^(1/p)`.
* `bergmanNorm_bergmanKernel_of_gt`: for `p (α+2) > β+2` it is comparable with
  `(1-|w|²)^((β+2)/p - (α+2))`, with explicit constants.
* `bergmanNorm_top_bergmanKernel`: for `p = ∞`, `α ≥ -2`, it is `(1-|w|)^(-(α+2))`.

**Provenance.** New: a consequence of the exact formula of `Disc/Bergman/ForelliRudin`. General
reference: H. Hedenmalm, B. Korenblum and K. Zhu, *Theory of Bergman Spaces*, 2000.
-/

public section

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal ComplexConjugate Topology

namespace AnalysisToolkit

variable {α β : ℝ} {p : ℝ≥0∞} {w : ℂ}

private theorem norm_sq_mem_Ico (hw : ‖w‖ < 1) : ‖w‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_lt_one₀ (norm_nonneg _) hw two_ne_zero⟩

private theorem hypergeometric_zero_zero (c : ℝ) {x : ℝ} (hx : |x| < 1) : ₂F₁ 0 0 c x = 1 := by
  rw [← (hasSum_multichoose_mul_multichoose_div_mul_pow 0 0 c hx).tsum_eq,
    tsum_eq_single 0 fun k hk ↦ ?_]
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [Ring.multichoose_zero_succ]

private theorem rpow_of_ne (hβ : -1 < β) (hp0 : p ≠ 0) (hp : p ≠ ∞) (hw : ‖w‖ < 1) (α : ℝ) :
    bergmanNorm p β (fun z ↦ bergmanKernel α z w) ^ p.toReal =
      ENNReal.ofReal
        (₂F₁ (p.toReal * (α + 2) / 2) (p.toReal * (α + 2) / 2) (β + 2) (‖w‖ ^ 2)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm := aestronglyMeasurable_bergmanMeasure β
    (differentiableOn_bergmanKernel hw α).continuousOn
  have h : ∫⁻ z, ‖bergmanKernel α z w‖ₑ ^ p.toReal ∂bergmanMeasure β =
      ∫⁻ z, ENNReal.ofReal (‖1 - w * conj z‖ ^
        (-(2 + β + (p.toReal * (α + 2) - (β + 2))))) ∂bergmanMeasure β := by
    refine lintegral_congr fun z ↦ ?_
    have hn : ‖1 - z * conj w‖ = ‖1 - w * conj z‖ := by
      simpa only [mul_comm] using Complex.norm_one_sub_conj_mul_comm z w
    rw [← ofReal_norm, norm_bergmanKernel, hn,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  have e : (β + 2 + (p.toReal * (α + 2) - (β + 2))) / 2 = p.toReal * (α + 2) / 2 := by ring
  rw [bergmanNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, h,
    lintegral_norm_one_sub_mul_conj_rpow_bergmanMeasure hβ _ hw, e]

/-- **The norm of the Bergman kernel**: for `β > -1`, every `p` and `α` and `|w| < 1`,
`‖K_α(·,w)‖_{p,β}^p = ₂F₁(b, b; β+2; |w|²)` with `b = p (α+2) / 2`. For `p = 0` and `p = ∞`
both sides are `1`. -/
theorem bergmanNorm_bergmanKernel_rpow (hβ : -1 < β) (p : ℝ≥0∞) (hw : ‖w‖ < 1) (α : ℝ) :
    bergmanNorm p β (fun z ↦ bergmanKernel α z w) ^ p.toReal =
      ENNReal.ofReal
        (₂F₁ (p.toReal * (α + 2) / 2) (p.toReal * (α + 2) / 2) (β + 2) (‖w‖ ^ 2)) := by
  by_cases h : p = 0 ∨ p = ∞
  · have h0 : p.toReal = 0 := by rcases h with rfl | rfl <;> simp
    have hx := norm_sq_mem_Ico hw
    rw [h0, ENNReal.rpow_zero, zero_mul, zero_div,
      hypergeometric_zero_zero _ (by rw [abs_of_nonneg hx.1]; exact hx.2), ENNReal.ofReal_one]
  · push Not at h
    exact rpow_of_ne hβ h.1 h.2 hw α

private theorem bounds_of_rpow {N : ℝ≥0∞} {q c C G S : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hN : N ^ q = ENNReal.ofReal S) (h : c * G ≤ S ∧ S ≤ C * G) :
    ENNReal.ofReal (c ^ q⁻¹ * G ^ q⁻¹) ≤ N ∧ N ≤ ENNReal.ofReal (C ^ q⁻¹ * G ^ q⁻¹) := by
  have hq' : 0 ≤ q⁻¹ := (inv_pos.2 hq).le
  have e : N = ENNReal.ofReal S ^ q⁻¹ := by rw [← hN, ENNReal.rpow_rpow_inv hq.ne']
  have hS : 0 ≤ S := (mul_nonneg hc hG).trans h.1
  rw [e, ENNReal.ofReal_rpow_of_nonneg hS hq', ← Real.mul_rpow hc hG, ← Real.mul_rpow hC hG]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hc hG) h.1 hq'),
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hS h.2 hq')⟩

/-- **The norm of the Bergman kernel for `p (α+2) < β+2`**: for `β > -1`, `0 < p < ∞` and
`|w| < 1`, `1 ≤ ‖K_α(·,w)‖_{p,β} ≤ (Γ(β+2) Γ(-t) / Γ((β+2-t)/2)²)^(1/p)` with
`t = p (α+2) - (β+2)`. The constants are sharp and depend on `p`, `α`, `β` only. -/
theorem bergmanNorm_bergmanKernel_of_lt (hβ : -1 < β) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (h : p.toReal * (α + 2) < β + 2) (hw : ‖w‖ < 1) :
    1 ≤ bergmanNorm p β (fun z ↦ bergmanKernel α z w) ∧
      bergmanNorm p β (fun z ↦ bergmanKernel α z w) ≤
        ENNReal.ofReal ((Real.Gamma (β + 2) * Real.Gamma (β + 2 - p.toReal * (α + 2)) /
          Real.Gamma (β + 2 - p.toReal * (α + 2) / 2) ^ 2) ^ p.toReal⁻¹) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hS := ordinaryHypergeometric_bounds_of_neg (by linarith : 0 < β + 2) (sub_neg.2 h)
    (norm_sq_mem_Ico hw)
  set t := p.toReal * (α + 2) - (β + 2) with ht
  rw [show (β + 2 + t) / 2 = p.toReal * (α + 2) / 2 by rw [ht]; ring,
    show -t = β + 2 - p.toReal * (α + 2) by rw [ht]; ring,
    show (β + 2 - t) / 2 = β + 2 - p.toReal * (α + 2) / 2 by rw [ht]; ring] at hS
  have hK := zero_le_one.trans (hS.1.trans hS.2)
  have := bounds_of_rpow (c := 1) (G := 1) hq zero_le_one hK zero_le_one
    (bergmanNorm_bergmanKernel_rpow hβ p hw α) (by simpa only [mul_one] using hS)
  simpa only [Real.one_rpow, mul_one, ENNReal.ofReal_one] using this

/-- In the cases `≥` the exponent is neither `0` nor `∞`. -/
private theorem ne_zero_and_ne_top (hβ : -1 < β) (h : β + 2 ≤ p.toReal * (α + 2)) :
    p ≠ 0 ∧ p ≠ ∞ := by
  constructor <;> rintro rfl <;> simp at h <;> linarith

/-- **The norm of the Bergman kernel for `p (α+2) = β+2`**: for `β > -1` it is comparable with
`(1 + log (1/(1-|w|²)))^(1/p)` for `|w| < 1`, with constants that depend on `p` and `β` only. -/
theorem exists_bergmanNorm_bergmanKernel_of_eq (hβ : -1 < β) (h : p.toReal * (α + 2) = β + 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w : ℂ, ‖w‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖w‖ ^ 2)⁻¹) ^ p.toReal⁻¹) ≤
          bergmanNorm p β (fun z ↦ bergmanKernel α z w) ∧
        bergmanNorm p β (fun z ↦ bergmanKernel α z w) ≤
          ENNReal.ofReal (C * (1 + Real.log (1 - ‖w‖ ^ 2)⁻¹) ^ p.toReal⁻¹) := by
  obtain ⟨hp0, hp⟩ := ne_zero_and_ne_top hβ h.ge
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨c, C, hc, hC, hS⟩ :=
    exists_ordinaryHypergeometric_bounds_zero (by linarith : 0 < β + 2)
  refine ⟨c ^ p.toReal⁻¹, C ^ p.toReal⁻¹, Real.rpow_pos_of_pos hc _,
    Real.rpow_pos_of_pos hC _, fun w hw ↦ ?_⟩
  have hx := norm_sq_mem_Ico hw
  have hG : 0 ≤ 1 + Real.log (1 - ‖w‖ ^ 2)⁻¹ := by
    have : 0 ≤ Real.log (1 - ‖w‖ ^ 2)⁻¹ := Real.log_nonneg
      ((one_le_inv₀ (sub_pos.2 hx.2)).2 (sub_le_self _ hx.1))
    linarith
  have e := bergmanNorm_bergmanKernel_rpow hβ p hw α
  rw [h] at e
  exact bounds_of_rpow hq hc.le hC.le hG e (hS _ hx)

/-- **The norm of the Bergman kernel for `p (α+2) > β+2`**: for `β > -1` and `|w| < 1`,
`(1-|w|²)^((β+2)/p - (α+2)) ≤ ‖K_α(·,w)‖_{p,β} ≤ C^(1/p) (1-|w|²)^((β+2)/p - (α+2))` with
`C = Γ(β+2) Γ(t) / Γ(p (α+2)/2)²`, `t = p (α+2) - (β+2)`. The constants are sharp and depend on
`p`, `α`, `β` only. -/
theorem bergmanNorm_bergmanKernel_of_gt (hβ : -1 < β) (h : β + 2 < p.toReal * (α + 2))
    (hw : ‖w‖ < 1) :
    ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ ((β + 2) / p.toReal - (α + 2))) ≤
        bergmanNorm p β (fun z ↦ bergmanKernel α z w) ∧
      bergmanNorm p β (fun z ↦ bergmanKernel α z w) ≤
        ENNReal.ofReal ((Real.Gamma (β + 2) * Real.Gamma (p.toReal * (α + 2) - (β + 2)) /
            Real.Gamma (p.toReal * (α + 2) / 2) ^ 2) ^ p.toReal⁻¹ *
          (1 - ‖w‖ ^ 2) ^ ((β + 2) / p.toReal - (α + 2))) := by
  obtain ⟨hp0, hp⟩ := ne_zero_and_ne_top hβ h.le
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hx := norm_sq_mem_Ico hw
  have hx1 : 0 ≤ 1 - ‖w‖ ^ 2 := (sub_pos.2 hx.2).le
  have hS := ordinaryHypergeometric_bounds_of_pos (by linarith : 0 < β + 2) (sub_pos.2 h) hx
  set t := p.toReal * (α + 2) - (β + 2) with ht
  rw [show (β + 2 + t) / 2 = p.toReal * (α + 2) / 2 by rw [ht]; ring] at hS
  have e : (β + 2) / p.toReal - (α + 2) = -t * p.toReal⁻¹ := by
    rw [ht]
    field_simp
    ring
  have hK : 0 ≤ Real.Gamma (β + 2) * Real.Gamma t /
      Real.Gamma (p.toReal * (α + 2) / 2) ^ 2 :=
    div_nonneg (mul_nonneg (Real.Gamma_nonneg_of_nonneg (by linarith))
      (Real.Gamma_nonneg_of_nonneg (by linarith [sub_pos.2 h]))) (sq_nonneg _)
  have := bounds_of_rpow (c := 1) hq zero_le_one hK (Real.rpow_nonneg hx1 (-t))
    (bergmanNorm_bergmanKernel_rpow hβ p hw α) (by simpa only [one_mul] using hS)
  rwa [Real.one_rpow, one_mul, ← Real.rpow_mul hx1, ← e] at this

/-- **The norm of the Bergman kernel for `p = ∞`**: for `β > -1`, `α ≥ -2` and `|w| < 1` it is
`(1-|w|)^(-(α+2))`. -/
theorem bergmanNorm_top_bergmanKernel (hβ : -1 < β) (hα : -2 ≤ α) (hw : ‖w‖ < 1) :
    bergmanNorm ∞ β (fun z ↦ bergmanKernel α z w) = ENNReal.ofReal ((1 - ‖w‖) ^ (-(α + 2))) := by
  have hd := diffContOnCl_bergmanKernel hw α
  rw [bergmanNorm_top hβ hd.differentiableOn.continuousOn]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_bergmanKernel_le hα (mem_ball_zero_iff.1 hz).le hw)
  -- the value at `r w / |w|`, `r → 1`
  obtain ⟨u, hu, huw⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * conj w = ‖w‖ := by
    rcases eq_or_ne w 0 with rfl | h0
    · exact ⟨1, by simp, by simp⟩
    · have h1 : (‖w‖ : ℂ) ≠ 0 := by simpa using h0
      refine ⟨w / ‖w‖, by simp [h0], ?_⟩
      rw [div_mul_eq_mul_div, Complex.mul_conj', sq, mul_div_cancel_right₀ _ h1]
  have hv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖bergmanKernel α (r * u) w‖ₑ = ENNReal.ofReal ((1 - r * ‖w‖) ^ (-(α + 2))) := by
    have h1 : 0 ≤ 1 - r * ‖w‖ := by nlinarith [hr.1, hr.2, norm_nonneg w]
    rw [← ofReal_norm, norm_bergmanKernel, mul_assoc, huw,
      ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg h1]
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((1 - r * ‖w‖) ^ (-(α + 2)))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal ((1 - ‖w‖) ^ (-(α + 2))))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : ContinuousAt (fun r : ℝ ↦ (1 - r * ‖w‖) ^ (-(α + 2))) 1 :=
      ContinuousAt.rpow_const (by fun_prop) (.inl (by linarith))
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [← hv r hr]
  refine le_iSup₂ (f := fun z (_ : z ∈ ball (0 : ℂ) 1) ↦ ‖bergmanKernel α z w‖ₑ) (r * u : ℂ) ?_
  rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact hr.2

end AnalysisToolkit
