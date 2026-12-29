/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Möbius invariance and the pointwise estimate in the Bergman spaces of the disc

With `φ = discInvolution a`, `J(z) = (1-|a|²) / |1 - ā z|² = |φ'(z)|` and `e = (α+2)/p`:

## Main results

* the change of variables `∫ J^{α+2} F∘φ dA_α = ∫ F dA_α`;
* `f ↦ f∘φ · (1-|a|²)^e (1 - ā z)^{-2e}` is an isometry of `A^p_α`;
* the sharp pointwise estimate `|f(a)|^p (1-|a|²)^{α+2} ≤ ‖f‖_{p,α}^p`, `α > -1`, `0 < p < ∞`,
  and a function which attains it at each point: `(1-|a|²)^e (1 - ā z)^{-2e}`, which has norm `1`
  and is the image of the constant `1` under the isometry.

**Provenance.** `ContractiveBergman/OneVar.lean` of MR3885157 (the sharp estimate) and
`ContractiveHardy/Bergman/Basic.lean` of MR3858278 (same author, Apache-2.0). The proof is new:
Möbius invariance and the sub-mean value property, for every `α > -1`.
-/

public section

open MeasureTheory Metric Set Filter AddCircle Complex
open scoped ENNReal Real Topology ComplexConjugate

namespace AnalysisToolkit

variable {α : ℝ} {p : ℝ≥0∞} {a z : ℂ} {f : ℂ → ℂ}

/-! ## The norm as an integral -/

/-- `‖f‖_{p,α}^p = ∫ |f|^p dA_α` for `0 < p < ∞`. -/
theorem bergmanNorm_rpow_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f (bergmanMeasure α)) :
    bergmanNorm p α f ^ p.toReal = ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂bergmanMeasure α :=
  (lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hf).symm

/-! ## Change of variables -/

private theorem one_sub_conj_mul_re_pos (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < (1 - conj a * z).re := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  exact re_one_sub_pos h.le fun e ↦ by simp [e] at h

private theorem jacobian_nonneg (ha : ‖a‖ < 1) (z : ℂ) :
    0 ≤ (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 :=
  div_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le (sq_nonneg _)

/-- The weight `(1-|z|²)^{α+2}` at the image of `z`. -/
private theorem one_sub_sq_rpow_discInvolution (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) (s : ℝ) :
    (1 - ‖discInvolution a z‖ ^ 2) ^ s =
      ((1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hd := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
  rw [← Real.mul_rpow (jacobian_nonneg ha z)
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le, one_sub_norm_sq_discInvolution hd,
    div_mul_eq_mul_div]

/-- **Möbius change of variables** for `bergmanMeasure α`, for lower integrals:
`∫ J^{α+2} F∘φ dA_α = ∫ F dA_α`. -/
theorem lintegral_bergmanMeasure_comp_discInvolution (ha : ‖a‖ < 1) (α : ℝ) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ (α + 2)) *
        F (discInvolution a z) ∂bergmanMeasure α = ∫⁻ z, F z ∂bergmanMeasure α := by
  set d : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ (α + 2)) with hd
  have hm : Measurable d := by fun_prop
  have h (G : ℂ → ℝ≥0∞) : ∫⁻ z, G z ∂bergmanMeasure α = ∫⁻ z, d z * G z ∂hyperbolicArea := by
    rw [bergmanMeasure_eq_withDensity_hyperbolicArea]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) G
  rw [h, h, ← lintegral_hyperbolicArea_comp_discInvolution ha fun z ↦ d z * F z]
  refine lintegral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun z hz ↦ ?_)
  dsimp only
  rw [← mul_assoc, mul_comm (d z), hd]
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (jacobian_nonneg ha z) _),
    one_sub_sq_rpow_discInvolution ha hz (α + 2), mul_left_comm]

/-- **Möbius change of variables** for `bergmanMeasure α`. -/
theorem integral_bergmanMeasure_comp_discInvolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ha : ‖a‖ < 1) (α : ℝ) (F : ℂ → E) :
    ∫ z, ((1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ (α + 2) • F (discInvolution a z)
        ∂bergmanMeasure α = ∫ z, F z ∂bergmanMeasure α := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanMeasure_of_le_neg_one hα]
  have hc : 0 ≤ (α + 1) / π := div_nonneg (by linarith) Real.pi_pos.le
  set d : ℂ → ℝ := fun z ↦ (α + 1) / π * (1 - ‖z‖ ^ 2) ^ (α + 2) with hd
  have hm : Measurable fun z ↦ ENNReal.ofReal (d z) := by fun_prop
  have h (G : ℂ → E) : ∫ z, G z ∂bergmanMeasure α =
      ∫ z, (ENNReal.ofReal (d z)).toReal • G z ∂hyperbolicArea := by
    rw [bergmanMeasure_eq_withDensity_hyperbolicArea]
    exact integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) G
  rw [h, h, ← integral_hyperbolicArea_comp_discInvolution ha
    fun z ↦ (ENNReal.ofReal (d z)).toReal • F z]
  refine integral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun z hz ↦ ?_)
  have hd0 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : (ENNReal.ofReal (d w)).toReal = d w :=
    ENNReal.toReal_ofReal (mul_nonneg hc (Real.rpow_nonneg
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hw)).le _))
  dsimp only
  rw [smul_smul, hd0 z hz, hd0 _ (mapsTo_discInvolution ha hz), mul_comm (d z), hd]
  dsimp only
  rw [one_sub_sq_rpow_discInvolution ha hz (α + 2), mul_left_comm]

/-! ## The isometries -/

private theorem differentiableOn_weighted (ha : ‖a‖ < 1) (hf : DifferentiableOn ℂ f (ball 0 1))
    (c s : ℂ) : DifferentiableOn ℂ
      (fun z ↦ f (discInvolution a z) * c * (1 - conj a * z) ^ s) (ball 0 1) := by
  refine ((hf.comp (differentiableOn_discInvolution ha)
    (mapsTo_discInvolution ha)).mul_const c).mul ?_
  refine DifferentiableOn.cpow_const (by fun_prop) fun z hz ↦ Or.inl ?_
  exact one_sub_conj_mul_re_pos ha (mem_ball_zero_iff.1 hz).le

private theorem enorm_weighted_rpow (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) {q : ℝ}
    (hq : 0 < q) (α : ℝ) (w : ℂ) :
    ‖w * (((1 - ‖a‖ ^ 2) ^ ((α + 2) / q) : ℝ) : ℂ) *
        (1 - conj a * z) ^ ((-(2 * ((α + 2) / q)) : ℝ) : ℂ)‖ₑ ^ q =
      ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ (α + 2)) * ‖w‖ₑ ^ q := by
  have hA := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
  have hD : 0 < ‖1 - conj a * z‖ := norm_pos_iff.2 <|
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.1 hz).le ha
  have hAe := Real.rpow_nonneg hA ((α + 2) / q)
  rw [← ofReal_norm, ← ofReal_norm (E := ℂ) w,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (jacobian_nonneg ha z) _)]
  congr 1
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hAe, norm_cpow_real,
    Real.mul_rpow (mul_nonneg (norm_nonneg _) hAe) (Real.rpow_nonneg hD.le _),
    Real.mul_rpow (norm_nonneg _) hAe, ← Real.rpow_mul hA, ← Real.rpow_mul hD.le,
    div_mul_cancel₀ _ hq.ne', neg_mul, mul_assoc 2, div_mul_cancel₀ _ hq.ne',
    Real.div_rpow hA (sq_nonneg _), ← Real.rpow_two ‖1 - conj a * z‖, ← Real.rpow_mul hD.le,
    Real.rpow_neg hD.le]
  ring

private theorem continuousOn_weighted (ha : ‖a‖ < 1) (hf : ContinuousOn f (ball 0 1))
    (c s : ℂ) : ContinuousOn
      (fun z ↦ f (discInvolution a z) * c * (1 - conj a * z) ^ s) (ball 0 1) := by
  refine ((hf.comp (differentiableOn_discInvolution ha).continuousOn
    (mapsTo_discInvolution ha)).mul continuousOn_const).mul ?_
  refine (DifferentiableOn.cpow_const (by fun_prop) fun z hz ↦ Or.inl ?_).continuousOn
  exact one_sub_conj_mul_re_pos ha (mem_ball_zero_iff.1 hz).le

private theorem bergmanNorm_comp_discInvolution_of_lt_top (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (ha : ‖a‖ < 1) (hf : ContinuousOn f (ball 0 1)) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f (discInvolution a z) *
        (((1 - ‖a‖ ^ 2) ^ ((α + 2) / p.toReal) : ℝ) : ℂ) *
        (1 - conj a * z) ^ ((-(2 * ((α + 2) / p.toReal)) : ℝ) : ℂ)) = bergmanNorm p α f := by
  have hq := ENNReal.toReal_pos hp0 hp
  refine (ENNReal.rpow_left_injective hq.ne') ?_
  dsimp only
  rw [bergmanNorm_rpow_eq_lintegral hp0 hp (aestronglyMeasurable_bergmanMeasure α
      (continuousOn_weighted ha hf _ _)),
    bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_bergmanMeasure α hf),
    ← lintegral_bergmanMeasure_comp_discInvolution ha α fun z ↦ ‖f z‖ₑ ^ p.toReal]
  exact lintegral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦
    enorm_weighted_rpow ha hz hq α _)

/-- The supremum in the disc is invariant under `discInvolution a`. -/
private theorem iSup_eNorm_comp_discInvolution (ha : ‖a‖ < 1) (f : ℂ → ℂ) :
    ⨆ z ∈ ball (0 : ℂ) 1, ‖f (discInvolution a z)‖ₑ = ⨆ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ := by
  refine le_antisymm (iSup₂_le fun z hz ↦
    le_biSup (fun z ↦ ‖f z‖ₑ) (mapsTo_discInvolution ha hz)) (iSup₂_le fun z hz ↦ ?_)
  have h := le_biSup (fun z ↦ ‖f (discInvolution a z)‖ₑ) (mapsTo_discInvolution ha hz)
  rwa [discInvolution_discInvolution ha (mem_ball_zero_iff.1 hz).le] at h

/-- **The Möbius isometries of `A^p_α`**: with `e = (α+2)/p`, the norm of
`z ↦ f(φ z) (1-|a|²)^e (1 - ā z)^{-2e}` is the norm of `f`. -/
theorem bergmanNorm_comp_discInvolution (ha : ‖a‖ < 1)
    (hf : ContinuousOn f (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f (discInvolution a z) *
        (((1 - ‖a‖ ^ 2) ^ ((α + 2) / p.toReal) : ℝ) : ℂ) *
        (1 - conj a * z) ^ ((-(2 * ((α + 2) / p.toReal)) : ℝ) : ℂ)) = bergmanNorm p α f := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  have hd : ContinuousOn (fun z ↦ f (discInvolution a z)) (ball 0 1) :=
    hf.comp (differentiableOn_discInvolution ha).continuousOn (mapsTo_discInvolution ha)
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [bergmanNorm_exponent_zero (continuousOn_weighted ha hf _ _),
      bergmanNorm_exponent_zero hf]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_zero, neg_zero, ofReal_one,
      ofReal_zero, cpow_zero, mul_one]
    rw [bergmanNorm_top hα hd, bergmanNorm_top hα hf,
      iSup_eNorm_comp_discInvolution ha]
  exact bergmanNorm_comp_discInvolution_of_lt_top hp0 hp ha hf α

/-! ## The pointwise estimate -/

/-- The sub-mean value property for `bergmanMeasure α`: `|g(0)|^q ≤ ∫ |g|^q dA_α`. -/
theorem eNorm_apply_zero_rpow_le_lintegral_bergmanMeasure (hα : -1 < α) {q : ℝ} (hq : 0 < q)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    ‖g 0‖ₑ ^ q ≤ ∫⁻ z, ‖g z‖ₑ ^ q ∂bergmanMeasure α := by
  have := isProbabilityMeasure_bergmanMeasure hα
  have h : ‖g 0‖ₑ ^ q = ∫⁻ _, ‖g 0‖ₑ ^ q ∂bergmanMeasure α := by simp
  rw [h, lintegral_bergmanMeasure_eq_lintegral_circle α measurable_const,
    lintegral_eNorm_rpow_bergmanMeasure α q hg.continuousOn]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_right ?_ _
  have h0 := monotoneOn_lintegral_eNorm_rpow_circle hq hg ⟨le_rfl, one_pos⟩
    (Ioo_subset_Ico_self hr) hr.1.le
  simpa only [ofReal_zero, zero_mul] using h0

/-- **The pointwise estimate** in the Bergman space: `|f(a)|^q (1-|a|²)^{α+2} ≤ ∫ |f|^q dA_α`,
for `α > -1`, `q > 0`, `|a| < 1`. -/
theorem eNorm_rpow_mul_le_lintegral_bergmanMeasure (hα : -1 < α) {q : ℝ} (hq : 0 < q)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ^ q * ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2)) ≤
      ∫⁻ z, ‖f z‖ₑ ^ q ∂bergmanMeasure α := by
  set c : ℂ := (((1 - ‖a‖ ^ 2) ^ ((α + 2) / q) : ℝ) : ℂ) with hc
  set s : ℂ := ((-(2 * ((α + 2) / q)) : ℝ) : ℂ) with hs
  have h := eNorm_apply_zero_rpow_le_lintegral_bergmanMeasure hα hq
    (differentiableOn_weighted ha hf c s)
  rw [← lintegral_bergmanMeasure_comp_discInvolution ha α fun z ↦ ‖f z‖ₑ ^ q]
  refine le_trans (le_of_eq ?_) (h.trans_eq (lintegral_congr_ae
    ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ enorm_weighted_rpow ha hz hq α _)))
  have h0 := enorm_weighted_rpow ha (mem_ball_self one_pos) hq α (f a)
  simp only [mul_zero, sub_zero, norm_one, one_pow, div_one] at h0
  rw [discInvolution_zero_right, mul_comm, ← h0]
  simp only [mul_zero, sub_zero, hc, hs]

/-- **The pointwise estimate** `|f(a)| ≤ (1-|a|²)^{-(α+2)/p} ‖f‖_{p,α}`, for `α > -1`,
`0 < p ≤ ∞`, `f` holomorphic in the disc and `|a| < 1`. It fails for `p = 0`. -/
theorem eNorm_apply_le_mul_bergmanNorm (hα : -1 < α) (hp0 : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ≤ ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-((α + 2) / p.toReal))) * bergmanNorm p α f := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bergmanNorm_top hα hf.continuousOn]
    simpa using le_biSup (fun z ↦ ‖f z‖ₑ) (mem_ball_zero_iff.2 ha)
  have hq := ENNReal.toReal_pos hp0 hp
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have h := eNorm_rpow_mul_le_lintegral_bergmanMeasure hα hq hf ha
  rw [← bergmanNorm_rpow_eq_lintegral hp0 hp
    (aestronglyMeasurable_bergmanMeasure α hf.continuousOn)] at h
  have h' := ENNReal.rpow_le_rpow h (inv_nonneg.2 hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.rpow_rpow_inv hq.ne', ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA.le _)
      (inv_nonneg.2 hq.le), ← Real.rpow_mul hA.le, ← div_eq_mul_inv] at h'
  rw [Real.rpow_neg hA.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hA _), mul_comm]
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using Real.rpow_pos_of_pos hA _)) (Or.inl ENNReal.ofReal_ne_top)).2 h'

/-! ## The extremal functions -/

/-- The function `(1-|a|²)^e (1 - ā z)^{-2e}`, `e = (α+2)/p`, has norm `1` in `A^p_α`, `α > -1`,
`0 < p ≤ ∞`, `|a| < 1`. -/
theorem bergmanNorm_mul_one_sub_conj_mul_cpow (hα : -1 < α) (hp0 : p ≠ 0) (ha : ‖a‖ < 1) :
    bergmanNorm p α (fun z ↦ (((1 - ‖a‖ ^ 2) ^ ((α + 2) / p.toReal) : ℝ) : ℂ) *
      (1 - conj a * z) ^ ((-(2 * ((α + 2) / p.toReal)) : ℝ) : ℂ)) = 1 := by
  have := isProbabilityMeasure_bergmanMeasure hα
  have h := bergmanNorm_comp_discInvolution ha (continuousOn_const (c := (1 : ℂ))) p α
  simp only [one_mul] at h
  rw [h, bergmanNorm, eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _)]
  simp

/-- The function `(1-|a|²)^e (1 - ā z)^{-2e}` takes the value `(1-|a|²)^{-e}` at `a`, in modulus,
`|a| < 1`. With `e = (α+2)/p` this is equality in the pointwise estimate at `a`. -/
theorem eNorm_mul_one_sub_conj_mul_cpow_self (ha : ‖a‖ < 1) (e : ℝ) :
    ‖(((1 - ‖a‖ ^ 2) ^ e : ℝ) : ℂ) * (1 - conj a * a) ^ ((-(2 * e) : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-e)) := by
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  rw [mul_comm (conj a), TauCeti.one_sub_mul_conj_eq_ofReal, ← ofReal_cpow hA.le, ← ofReal_mul,
    ← ofReal_norm, norm_real, ← Real.rpow_add hA,
    Real.norm_of_nonneg (Real.rpow_nonneg hA.le _)]
  congr 2
  ring

/-- The pointwise estimate is sharp at every point: some function of `A^p_α`, `0 < p ≤ ∞`, of norm
`1` has `|f(a)| = (1-|a|²)^{-(α+2)/p}`. -/
theorem exists_memBergman_eNorm_apply_eq (hα : -1 < α) (hp0 : p ≠ 0) (ha : ‖a‖ < 1) :
    ∃ f : ℂ → ℂ, MemBergman p α f ∧ bergmanNorm p α f = 1 ∧
      ‖f a‖ₑ = ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-((α + 2) / p.toReal))) := by
  have h1 := bergmanNorm_mul_one_sub_conj_mul_cpow hα hp0 ha
  refine ⟨_, ⟨?_, h1 ▸ ENNReal.one_lt_top⟩, h1, eNorm_mul_one_sub_conj_mul_cpow_self ha _⟩
  simpa only [one_mul] using differentiableOn_weighted ha (differentiableOn_const (1 : ℂ)) _ _

end AnalysisToolkit
