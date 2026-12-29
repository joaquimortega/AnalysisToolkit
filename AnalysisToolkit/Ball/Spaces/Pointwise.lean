/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Spaces.Bergman
import AnalysisToolkit.Ball.Involution.Basic
import AnalysisToolkit.Ball.Expansion.Sphere
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# The mean value property and the pointwise estimate in the Bergman spaces of the ball

## Main results

* `integral_ballWeightedVolume_eq_apply_zero`: `∫ f dν_α = f(0)` for `f` holomorphic and
  integrable, `α > -1`;
* `eNorm_rpow_mul_le_lintegral_ballWeightedVolume`, `Ball.eNorm_apply_le_mul_bergmanNorm`:
  `‖f(a)‖ (1 - ‖a‖²)^((n+1+α)/p) ≤ ‖f‖_{A^p_α}`;
* `Ball.exists_memBergman_eNorm_apply_eq`: this estimate is sharp at every point;
* `Ball.eNorm_apply_le_mul_hardyNorm`: `‖f(a)‖ (1 - ‖a‖²)^(n/p) ≤ ‖f‖_{H^p}`;
* `Ball.bergmanNorm_top`: for `p = ∞` the norm is the supremum in the ball;
* `Ball.bergmanNorm_eq_zero_iff`, `Ball.hardyNorm_eq_zero_iff`: only `0` has norm `0`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {n : ℕ} {α : ℝ} {p : ℝ≥0∞} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : EuclideanSpace ℂ (Fin n) → F} {a : EuclideanSpace ℂ (Fin n)}

/-- **The mean value property** of the weighted volumes: `∫ f dν_α = f(0)` for `f` holomorphic in
the ball and `ν_α`-integrable, `α > -1`. -/
theorem integral_ballWeightedVolume_eq_apply_zero [CompleteSpace F] (hα : -1 < α)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfi : Integrable f (ballWeightedVolume n α)) :
    ∫ z, f z ∂ballWeightedVolume n α = f 0 := by
  have := isProbabilityMeasure_ballWeightedVolume n hα
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h (z : EuclideanSpace ℂ (Fin 0)) : f z = f 0 := congrArg f (Subsingleton.elim _ _)
    simp [h]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := integral_ballWeightedVolume_polar hn α
    (integrable_const (1 : ℝ) (μ := ballWeightedVolume n α))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rw [integral_ballWeightedVolume_polar hn α hfi,
    integral_congr_ae (g := fun r ↦ (ballWeightConst n α * (1 - r ^ 2) ^ α) • f 0)
      ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦ by
        dsimp only; rw [integral_sphere_apply_smul hn hf hr.1.le hr.2]),
    integral_smul_const, ← h1, one_smul]

namespace Ball

/-- The sub-mean value property for `ν_α` in dimension `n ≥ 1`. -/
private theorem eNorm_apply_zero_rpow_le_of_pos (hn : 1 ≤ n) (hα : -1 < α) {q : ℝ} (hq : 0 < q)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ‖f 0‖ₑ ^ q ≤ ∫⁻ z, ‖f z‖ₑ ^ q ∂ballWeightedVolume n α := by
  have := isProbabilityMeasure_ballWeightedVolume n hα
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  classical
  set g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := (ball 0 1).piecewise (fun z ↦ ‖f z‖ₑ ^ q) 0
  have hgm : Measurable g :=
    (ENNReal.continuous_rpow_const.comp_continuousOn
      (continuous_eNorm.comp_continuousOn hf.continuousOn)).measurable_piecewise
      continuousOn_const measurableSet_ball
  have hgf (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ < 1) : g z = ‖f z‖ₑ ^ q :=
    piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hz)
  have h1 := lintegral_ballWeightedVolume_polar hn α (u := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [lintegral_congr_ae (g := g) ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦
      (hgf z (mem_ball_zero_iff.1 hz)).symm), lintegral_ballWeightedVolume_polar hn α hgm]
  calc ‖f 0‖ₑ ^ q = ∫⁻ r, ENNReal.ofReal (ballWeightConst n α * (1 - r ^ 2) ^ α) *
        ‖f 0‖ₑ ^ q ∂ballRadiusMeasure n := by
        rw [lintegral_mul_const _ (by fun_prop), ← h1, one_mul]
    _ ≤ _ := by
        refine lintegral_mono_ae ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦
          mul_le_mul_right ?_ _)
        refine (eNorm_apply_zero_rpow_le_lintegral_sphere hn hq hf hr).trans_eq
          (lintegral_congr fun ζ ↦ (hgf _ ?_).symm)
        rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr.1.le]
        exact hr.2

/-- **The sub-mean value property** for `ν_α`: `‖f(0)‖^q ≤ ∫ ‖f‖^q dν_α` for `f` holomorphic in the
ball, `α > -1` and `q > 0`. -/
theorem _root_.AnalysisToolkit.eNorm_apply_zero_rpow_le_lintegral_ballWeightedVolume
    (hα : -1 < α) {q : ℝ} (hq : 0 < q) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ‖f 0‖ₑ ^ q ≤ ∫⁻ z, ‖f z‖ₑ ^ q ∂ballWeightedVolume n α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := isProbabilityMeasure_ballWeightedVolume 0 hα
    have h (z : EuclideanSpace ℂ (Fin 0)) : f z = f 0 := congrArg f (Subsingleton.elim _ _)
    simp [h]
  exact eNorm_apply_zero_rpow_le_of_pos hn hα hq hf

/-- The powers of `1 - ⟨a, z⟩` are holomorphic in the ball for `‖a‖ < 1`. -/
private theorem differentiableOn_one_sub_inner_cpow (ha : ‖a‖ < 1) (e : ℂ) :
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 - inner ℂ a z) ^ e) (ball 0 1) := by
  refine DifferentiableOn.cpow_const
    ((differentiableOn_const 1).sub (innerSL ℂ a).differentiable.differentiableOn)
    fun z hz ↦ Or.inl ?_
  have h : ‖inner ℂ a z‖ < 1 := (norm_inner_le_norm a z).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hz).le).trans_lt ha)
  have := (Complex.re_le_norm (inner ℂ a z)).trans_lt h
  -- the value of the difference of the two functions at `z`
  change 0 < (1 - inner ℂ a z).re
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- The norm of the normalized power of `1 - ⟨a, z⟩`. -/
private theorem norm_mul_one_sub_inner_cpow (ha : ‖a‖ < 1) (z : EuclideanSpace ℂ (Fin n))
    (e : ℝ) : ‖(((1 - ‖a‖ ^ 2) ^ e : ℝ) : ℂ) * (1 - inner ℂ a z) ^ ((-(2 * e) : ℝ) : ℂ)‖ =
      (1 - ‖a‖ ^ 2) ^ e * ‖1 - inner ℂ a z‖ ^ (-(2 * e)) := by
  have ht : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht _),
    Complex.norm_cpow_real]

/-- With the exponent `s / q` the `q`-th power of that norm is the Jacobian with exponent `s`. -/
private theorem eNorm_mul_one_sub_inner_cpow_rpow (ha : ‖a‖ < 1) {z : EuclideanSpace ℂ (Fin n)}
    (hz : ‖z‖ < 1) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    ‖(((1 - ‖a‖ ^ 2) ^ (s / q) : ℝ) : ℂ) *
        (1 - inner ℂ a z) ^ ((-(2 * (s / q)) : ℝ) : ℂ)‖ₑ ^ q =
      ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ s) := by
  have ht : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hX : 0 < ‖1 - inner ℂ a z‖ := norm_pos_iff.2 (one_sub_inner_ne_zero ha hz.le)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    norm_mul_one_sub_inner_cpow ha, Real.mul_rpow (Real.rpow_nonneg ht _)
    (Real.rpow_nonneg hX.le _), ← Real.rpow_mul ht, ← Real.rpow_mul hX.le,
    Real.div_rpow ht (sq_nonneg _), div_mul_cancel₀ s hq.ne',
    show -(2 * (s / q)) * q = -(2 * s) by field_simp, Real.rpow_neg hX.le,
    Real.rpow_mul hX.le, Real.rpow_two, div_eq_mul_inv]

/-- **The pointwise estimate** in the Bergman spaces of the ball:
`‖f(a)‖^q (1 - ‖a‖²)^(n+1+α) ≤ ∫ ‖f‖^q dν_α`, `α > -1`, `q > 0`, `‖a‖ < 1`. -/
theorem _root_.AnalysisToolkit.eNorm_rpow_mul_le_lintegral_ballWeightedVolume (hα : -1 < α)
    {q : ℝ} (hq : 0 < q) (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ^ q * ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ ((n : ℝ) + 1 + α)) ≤
      ∫⁻ z, ‖f z‖ₑ ^ q ∂ballWeightedVolume n α := by
  set s : ℝ := (n : ℝ) + 1 + α
  set m : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ (((1 - ‖a‖ ^ 2) ^ (s / q) : ℝ) : ℂ) *
    (1 - inner ℂ a z) ^ ((-(2 * (s / q)) : ℝ) : ℂ)
  have hmd : DifferentiableOn ℂ m (ball 0 1) :=
    (differentiableOn_one_sub_inner_cpow ha _).const_mul _
  have h0 := eNorm_apply_zero_rpow_le_lintegral_ballWeightedVolume (n := n) hα hq
    (hmd.smul (DifferentiableOn.comp_ballInvolution hf ha))
  have hnorm (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ < 1) : ‖m z‖ₑ ^ q =
      ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ s) :=
    eNorm_mul_one_sub_inner_cpow_rpow ha hz s hq
  have h1 : ∫⁻ z, ‖m z • f (ballInvolution a z)‖ₑ ^ q ∂ballWeightedVolume n α =
      ∫⁻ z, ‖f z‖ₑ ^ q ∂ballWeightedVolume n α := by
    rw [← lintegral_ballWeightedVolume_comp_ballInvolution ha α fun z ↦ ‖f z‖ₑ ^ q]
    refine lintegral_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦ ?_)
    replace hz := mem_ball_zero_iff.1 hz
    dsimp only
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq.le, hnorm z hz]
  refine le_of_eq_of_le ?_ (h0.trans_eq h1)
  simp only [Pi.smul_apply', ballInvolution_zero_right]
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq.le, hnorm 0 (by simp), inner_zero_right,
    sub_zero, norm_one, one_pow, div_one, mul_comm]

omit [NormedSpace ℂ F] in
/-- **For `p = ∞`** and `α > -1` the Bergman norm of a function continuous in the ball is the
supremum of `‖f‖` in the ball. -/
theorem bergmanNorm_top (hα : -1 < α) (hf : ContinuousOn f (ball 0 1)) :
    bergmanNorm ∞ α f = ⨆ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f z‖ₑ := by
  have hm := aestronglyMeasurable_ballWeightedVolume α hf
  have hac : volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) 1) ≪
      ballWeightedVolume n α := by
    have h1 : volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) 1) ≪ ballVolume n :=
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 measure_ball_lt_top.ne)
    refine h1.trans (withDensity_absolutelyContinuous' (by fun_prop) ?_)
    refine (ae_mem_ball_ballVolume n).mono fun z hz ↦ ?_
    replace hz := mem_ball_zero_iff.1 hz
    have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact (ENNReal.ofReal_pos.2 (mul_pos (ballWeightConst_pos n hα)
      (Real.rpow_pos_of_pos h0 α))).ne'
  refine le_antisymm ?_ (iSup₂_le fun z hz ↦ ?_)
  · rw [bergmanNorm, eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound ((ae_mem_ball_ballWeightedVolume n α).mono
      fun z hz ↦ le_biSup (fun z ↦ ‖f z‖ₑ) hz)
  · refine (ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict (μ := volume) (hf z hz)
      (isOpen_ball.mem_nhds hz)).trans ?_
    rw [bergmanNorm, eLpNorm_exponent_top hm, eLpNorm_exponent_top (hm.mono_ac hac)]
    exact eLpNormEssSup_mono_measure _ hac

omit [NormedSpace ℂ F] in
/-- For `p = ∞`, `n ≥ 1` and `α > -1` the Bergman and Hardy norms of a function continuous in the
ball agree. -/
theorem bergmanNorm_top_eq_hardyNorm (hn : 1 ≤ n) (hα : -1 < α)
    (hf : ContinuousOn f (ball 0 1)) : bergmanNorm ∞ α f = hardyNorm ∞ f := by
  rw [bergmanNorm_top hα hf, hardyNorm_top hn hf]

/-- **The pointwise estimate** `‖f(a)‖ ≤ (1 - ‖a‖²)^(-(n+1+α)/p) ‖f‖_{p,α}`, for `α > -1`,
`0 < p ≤ ∞`, `f` holomorphic in the ball and `‖a‖ < 1`. It fails for `p = 0`. -/
theorem eNorm_apply_le_mul_bergmanNorm (hα : -1 < α) (hp0 : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ≤ ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-(((n : ℝ) + 1 + α) / p.toReal))) *
      bergmanNorm p α f := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bergmanNorm_top hα hf.continuousOn]
    simp only [ENNReal.toReal_top, div_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact le_biSup (fun z ↦ ‖f z‖ₑ) (mem_ball_zero_iff.2 ha)
  have hq := ENNReal.toReal_pos hp0 hp
  have ht : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h := eNorm_rpow_mul_le_lintegral_ballWeightedVolume (n := n) hα hq hf ha
  rw [← bergmanNorm_rpow_eq_lintegral hp0 hp
    (aestronglyMeasurable_ballWeightedVolume α hf.continuousOn)] at h
  have h2 := ENNReal.rpow_le_rpow h (inv_nonneg.2 hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
    ← div_eq_mul_inv] at h2
  refine le_of_eq_of_le ?_ (mul_le_mul_right h2 _)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]

/-- **The pointwise estimate in `H^p`**, `‖f(a)‖ ≤ (1 - ‖a‖²)^(-n/p) ‖f‖_{H^p}`, for `n ≥ 1`,
`0 < p ≤ ∞`, `f` holomorphic in the ball and `‖a‖ < 1`. -/
theorem eNorm_apply_le_mul_hardyNorm (hn : 1 ≤ n) (hp0 : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ≤ ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-((n : ℝ) / p.toReal))) * hardyNorm p f := by
  have ht : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rcases eq_or_ne (hardyNorm p f) ∞ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)).ne']
    exact le_top
  -- the limit `α ↓ -1` of the estimate in `A^p_α`
  have hlim : Tendsto (fun α : ℝ ↦
      ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-(((n : ℝ) + 1 + α) / p.toReal))) * hardyNorm p f)
      (𝓝[>] (-1)) (𝓝 (ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-((n : ℝ) / p.toReal))) *
        hardyNorm p f)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr h)
    have hc : Continuous fun α : ℝ ↦ (1 - ‖a‖ ^ 2) ^ (-(((n : ℝ) + 1 + α) / p.toReal)) :=
      (Real.continuous_const_rpow ht.ne').comp (by fun_prop)
    simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : -1 < α)
  exact (eNorm_apply_le_mul_bergmanNorm hα hp0 hf ha).trans
    (mul_le_mul_right (bergmanNorm_le_hardyNorm hn hf.continuousOn p α) _)

/-- For `‖a‖ < 1` and a real exponent `e`, the function
`z ↦ (1 - ‖a‖²)^e (1 - ⟨a, z⟩)^(-2e)` has the absolute value `(1 - ‖a‖²)^(-e)` at `a`. -/
theorem eNorm_mul_one_sub_inner_cpow_self (ha : ‖a‖ < 1) (e : ℝ) :
    ‖(((1 - ‖a‖ ^ 2) ^ e : ℝ) : ℂ) * (1 - inner ℂ a a) ^ ((-(2 * e) : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-e)) := by
  have ht : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have haa : inner ℂ a a = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
  rw [← ofReal_norm, norm_mul_one_sub_inner_cpow ha, haa,
    show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg ht.le, ← Real.rpow_add ht]
  congr 2
  ring

/-- **The extremal function has norm one**: for `α > -1`, `p ≠ 0` and `‖a‖ < 1`, the function
`z ↦ (1 - ‖a‖²)^((n+1+α)/p) (1 - ⟨a, z⟩)^(-2(n+1+α)/p)` has `‖·‖_{p,α} = 1`. -/
theorem bergmanNorm_mul_one_sub_inner_cpow (hα : -1 < α) (hp0 : p ≠ 0) (ha : ‖a‖ < 1) :
    bergmanNorm p α (fun z : EuclideanSpace ℂ (Fin n) ↦
      (((1 - ‖a‖ ^ 2) ^ (((n : ℝ) + 1 + α) / p.toReal) : ℝ) : ℂ) *
        (1 - inner ℂ a z) ^ ((-(2 * (((n : ℝ) + 1 + α) / p.toReal)) : ℝ) : ℂ)) = 1 := by
  have := isProbabilityMeasure_ballWeightedVolume n hα
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_zero, neg_zero,
      Complex.ofReal_zero, Complex.cpow_zero, Complex.ofReal_one, mul_one]
    rw [bergmanNorm_const hα hp0, ← ofReal_norm, norm_one, ENNReal.ofReal_one]
  have hq := ENNReal.toReal_pos hp0 hp
  have hm : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦
      (((1 - ‖a‖ ^ 2) ^ (((n : ℝ) + 1 + α) / p.toReal) : ℝ) : ℂ) *
        (1 - inner ℂ a z) ^ ((-(2 * (((n : ℝ) + 1 + α) / p.toReal)) : ℝ) : ℂ)) (ball 0 1) :=
    (differentiableOn_one_sub_inner_cpow ha _).const_mul _
  refine ENNReal.rpow_left_injective hq.ne' (Eq.trans ?_ (ENNReal.one_rpow _).symm)
  dsimp only
  rw [bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_ballWeightedVolume α hm.continuousOn),
    lintegral_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦
      eNorm_mul_one_sub_inner_cpow_rpow ha (mem_ball_zero_iff.1 hz) _ hq)]
  simpa using lintegral_ballWeightedVolume_comp_ballInvolution (n := n) ha α fun _ ↦ 1

/-- **The estimate is sharp**: for `α > -1`, `p ≠ 0` and `‖a‖ < 1` there is a function of norm one
in `A^p_α` with `‖f(a)‖ = (1 - ‖a‖²)^(-(n+1+α)/p)`. -/
theorem exists_memBergman_eNorm_apply_eq (hα : -1 < α) (hp0 : p ≠ 0) (ha : ‖a‖ < 1) :
    ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, MemBergman p α f ∧ bergmanNorm p α f = 1 ∧
      ‖f a‖ₑ = ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-(((n : ℝ) + 1 + α) / p.toReal))) := by
  have h1 := bergmanNorm_mul_one_sub_inner_cpow (n := n) hα hp0 ha
  exact ⟨_, ⟨(differentiableOn_one_sub_inner_cpow ha _).const_mul _, h1 ▸ ENNReal.one_lt_top⟩, h1,
    eNorm_mul_one_sub_inner_cpow_self ha _⟩

/-- For `α > -1` and `p ≠ 0`, the norm of a holomorphic function is `0` only if the function
vanishes in the ball. -/
theorem bergmanNorm_eq_zero_iff (hα : -1 < α) (hp0 : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) : bergmanNorm p α f = 0 ↔ EqOn f 0 (ball 0 1) := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using eNorm_apply_le_mul_bergmanNorm hα hp0 hf (mem_ball_zero_iff.1 hz)
  · rw [bergmanNorm_congr h]
    exact bergmanNorm_zero

/-- For `n ≥ 1` and `p ≠ 0`, the Hardy norm of a holomorphic function is `0` only if the function
vanishes in the ball. -/
theorem hardyNorm_eq_zero_iff (hn : 1 ≤ n) (hp0 : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) : hardyNorm p f = 0 ↔ EqOn f 0 (ball 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (bergmanNorm_eq_zero_iff (α := 0) (by norm_num) hp0 hf).1 (nonpos_iff_eq_zero.1 ?_)
    exact h ▸ bergmanNorm_le_hardyNorm hn hf.continuousOn p 0
  · rw [hardyNorm_congr h]
    exact hardyNorm_zero

end Ball

end AnalysisToolkit
