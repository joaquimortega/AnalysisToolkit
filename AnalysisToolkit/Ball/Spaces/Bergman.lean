/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Measure.Weighted
public import AnalysisToolkit.Ball.Spaces.Hardy

/-!
# Weighted Bergman spaces of the unit ball of `ℂⁿ`

The measure is the probability measure `dν_α = c_α (1 - ‖z‖²)^α dν`, `α > -1`, of
`AnalysisToolkit.ballWeightedVolume`; `α = 0` is the normalized volume. For `α ≤ -1` the measure
is `0`.

## Main definitions

* `AnalysisToolkit.Ball.bergmanNorm p α f = ‖f‖_{L^p(ν_α)}`.
* `AnalysisToolkit.Ball.MemBergman p α f`: `f` is holomorphic in the ball and its norm is finite.

## Main results

* the norm of constants, multiplication by constants, sums, dependence only on the values in the
  ball, comparison of the exponents and of the weights;
* `bergmanNorm_le_hardyNorm`: `‖f‖_{A^p_α} ≤ ‖f‖_{H^p}`, `n ≥ 1`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal

namespace AnalysisToolkit.Ball

variable {n : ℕ} {p q : ℝ≥0∞} {α β : ℝ} {F : Type*} [NormedAddCommGroup F]
  {f g : EuclideanSpace ℂ (Fin n) → F}

/-- The norm (a quasi-norm if `p < 1`) of the weighted Bergman space `A^p_α` of the unit ball of
`ℂⁿ`: the `L^p` norm for the measure `ν_α`, `dν_α = c_α (1 - ‖z‖²)^α dν`.

For `α ≤ -1` the measure is `0`, and so is the norm (`bergmanNorm_of_le_neg_one`). For `α > -1`
and `p = ∞` it is the supremum of `‖f‖` in the ball, for `f` continuous there
(`bergmanNorm_top`). For `p = 0` the norm of a function continuous in the ball is `0`. For `n = 0`
the ball is a point. The norm is meant for holomorphic functions: for others it can vanish
although `f ≠ 0`, as for the indicator function of `{0}`, `n ≥ 1`. -/
def bergmanNorm (p : ℝ≥0∞) (α : ℝ) (f : EuclideanSpace ℂ (Fin n) → F) : ℝ≥0∞ :=
  eLpNorm f p (ballWeightedVolume n α)

/-- `f` belongs to the weighted Bergman space `A^p_α` of the ball: it is holomorphic in the ball and
its norm in `L^p(ν_α)` is finite. For `α ≤ -1` the norm is `0`, and this says only that `f` is
holomorphic in the ball. -/
structure MemBergman [NormedSpace ℂ F] (p : ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → F) : Prop where
  /-- The function is holomorphic in the ball. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The Bergman norm is finite. -/
  bergmanNorm_lt_top : bergmanNorm p α f < ∞

/-- The Bergman norm depends only on the values in the ball. -/
theorem bergmanNorm_congr (h : EqOn f g (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α f = bergmanNorm p α g :=
  eLpNorm_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun _ hz ↦
    h hz)

/-- The Bergman norm of `0` is `0`. -/
@[simp]
theorem bergmanNorm_zero : bergmanNorm p α (0 : EuclideanSpace ℂ (Fin n) → F) = 0 :=
  eLpNorm_zero

/-- `‖-f‖_{A^p_α} = ‖f‖_{A^p_α}`. -/
@[simp]
theorem bergmanNorm_neg (f : EuclideanSpace ℂ (Fin n) → F) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α (fun z ↦ -f z) = bergmanNorm p α f :=
  eLpNorm_neg ..

/-- For `α ≤ -1` the measure is `0`, and so is the norm. -/
theorem bergmanNorm_of_le_neg_one (hα : α ≤ -1) (p : ℝ≥0∞)
    (f : EuclideanSpace ℂ (Fin n) → F) : bergmanNorm p α f = 0 := by
  simp [bergmanNorm, ballWeightedVolume_of_le_neg_one n hα]

/-- For `p = 0` the norm of a function continuous in the ball is `0`. -/
theorem bergmanNorm_exponent_zero (hf : ContinuousOn f (ball 0 1)) (α : ℝ) :
    bergmanNorm 0 α f = 0 :=
  eLpNorm_exponent_zero (aestronglyMeasurable_ballWeightedVolume α hf)

/-- `‖f‖^p_{A^p_α} = ∫ ‖f‖^p dν_α`, `0 < p < ∞`. -/
theorem bergmanNorm_rpow_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f (ballWeightedVolume n α)) :
    bergmanNorm p α f ^ p.toReal = ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂ballWeightedVolume n α := by
  rw [bergmanNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]

/-! ### Constants and the linear structure -/

/-- The Bergman norm of a constant is at most its norm, for every `p` and `α`. -/
theorem bergmanNorm_const_le (c : F) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm (n := n) p α (fun _ ↦ c) ≤ ‖c‖ₑ := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  have := isProbabilityMeasure_ballWeightedVolume n hα
  rcases eq_or_ne p 0 with rfl | hp
  · rw [bergmanNorm, eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact zero_le
  rw [bergmanNorm, eLpNorm_const c hp (IsProbabilityMeasure.ne_zero _), measure_univ,
    ENNReal.one_rpow, mul_one]

/-- The Bergman norm of a constant is its norm, `α > -1` and `p ≠ 0`. -/
theorem bergmanNorm_const (hα : -1 < α) (hp : p ≠ 0) (c : F) :
    bergmanNorm (n := n) p α (fun _ ↦ c) = ‖c‖ₑ := by
  have := isProbabilityMeasure_ballWeightedVolume n hα
  rw [bergmanNorm, eLpNorm_const c hp (IsProbabilityMeasure.ne_zero _), measure_univ,
    ENNReal.one_rpow, mul_one]

/-- Constants are in every Bergman space. -/
theorem memBergman_const [NormedSpace ℂ F] (c : F) (p : ℝ≥0∞) (α : ℝ) :
    MemBergman (n := n) p α fun _ ↦ c :=
  ⟨differentiableOn_const c, (bergmanNorm_const_le c p α).trans_lt eNorm_lt_top⟩

/-- `‖c f‖_{A^p_α} = |c| ‖f‖_{A^p_α}`. -/
theorem bergmanNorm_const_smul [NormedSpace ℂ F] (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → F)
    (p : ℝ≥0∞) (α : ℝ) : bergmanNorm p α (fun z ↦ c • f z) = ‖c‖ₑ * bergmanNorm p α f :=
  eLpNorm_const_smul c f p _

/-- The triangle inequality of the Bergman norm, `p ≥ 1`. -/
theorem bergmanNorm_add_le (hp : 1 ≤ p) (f g : EuclideanSpace ℂ (Fin n) → F) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f z + g z) ≤ bergmanNorm p α f + bergmanNorm p α g :=
  eLpNorm_add_le hp

/-- The quasi-triangle inequality of the Bergman norm, for every `p`. -/
theorem bergmanNorm_add_le_LpAddConst (p : ℝ≥0∞) (f g : EuclideanSpace ℂ (Fin n) → F) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f z + g z) ≤
      ENNReal.LpAddConst p * (bergmanNorm p α f + bergmanNorm p α g) :=
  eLpNorm_add_le' p

/-- Membership in `A^p_α` depends only on the values in the ball. -/
theorem MemBergman.congr [NormedSpace ℂ F] (hf : MemBergman p α f) (h : EqOn f g (ball 0 1)) :
    MemBergman p α g :=
  ⟨hf.differentiableOn.congr h.symm, bergmanNorm_congr h p α ▸ hf.bergmanNorm_lt_top⟩

/-- `A^p_α` is closed under negation. -/
theorem MemBergman.neg [NormedSpace ℂ F] (hf : MemBergman p α f) :
    MemBergman p α (fun z ↦ -f z) :=
  ⟨hf.differentiableOn.neg, (bergmanNorm_neg f p α).symm ▸ hf.bergmanNorm_lt_top⟩

/-- `A^p_α` is closed under sums, for every `p`. -/
theorem MemBergman.add [NormedSpace ℂ F] (hf : MemBergman p α f) (hg : MemBergman p α g) :
    MemBergman p α (fun z ↦ f z + g z) :=
  ⟨hf.differentiableOn.add hg.differentiableOn, (bergmanNorm_add_le_LpAddConst p f g α).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.2 ⟨hf.bergmanNorm_lt_top, hg.bergmanNorm_lt_top⟩))⟩

/-- `A^p_α` is closed under differences. -/
theorem MemBergman.sub [NormedSpace ℂ F] (hf : MemBergman p α f) (hg : MemBergman p α g) :
    MemBergman p α (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A multiple of a function of `A^p_α` is in `A^p_α`. -/
theorem MemBergman.const_smul [NormedSpace ℂ F] (hf : MemBergman p α f) (c : ℂ) :
    MemBergman p α (fun z ↦ c • f z) :=
  ⟨hf.differentiableOn.const_smul c, by
    rw [bergmanNorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.bergmanNorm_lt_top⟩

/-! ### Exponents, weights, bounded functions -/

/-- `‖f‖_{A^p_α} ≤ ‖f‖_{A^q_α}` for `p ≤ q`. -/
theorem bergmanNorm_mono_exponent (hpq : p ≤ q) (f : EuclideanSpace ℂ (Fin n) → F) (α : ℝ) :
    bergmanNorm p α f ≤ bergmanNorm q α f := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  have := isProbabilityMeasure_ballWeightedVolume n hα
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- `A^q_α ⊆ A^p_α` for `p ≤ q`. -/
theorem MemBergman.mono_exponent [NormedSpace ℂ F] (hf : MemBergman q α f) (hpq : p ≤ q) :
    MemBergman p α f :=
  ⟨hf.differentiableOn, (bergmanNorm_mono_exponent hpq f α).trans_lt hf.bergmanNorm_lt_top⟩

/-- For `-1 < α ≤ β` the measure `ν_β` is at most a multiple of `ν_α`. -/
private theorem ballWeightedVolume_le_smul (hα : -1 < α) (hαβ : α ≤ β) :
    ballWeightedVolume n β ≤
      ENNReal.ofReal (ballWeightConst n β / ballWeightConst n α) • ballWeightedVolume n α := by
  have hc := ballWeightConst_pos n hα
  have hr : 0 ≤ ballWeightConst n β / ballWeightConst n α :=
    div_nonneg (ballWeightConst_nonneg n β) hc.le
  rw [ballWeightedVolume, ballWeightedVolume, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono ((ae_mem_ball_ballVolume n).mono fun z hz ↦ ?_)
  replace hz := mem_ball_zero_iff.1 hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hr, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (ballWeightConst_nonneg n β))
  exact Real.rpow_le_rpow_of_exponent_ge h0 (by nlinarith [norm_nonneg z]) hαβ

/-- `A^p_α ⊆ A^p_β` for `-1 < α ≤ β`. -/
theorem MemBergman.mono_weight [NormedSpace ℂ F] (hf : MemBergman p α f) (hα : -1 < α)
    (hαβ : α ≤ β) : MemBergman p β f := by
  refine ⟨hf.differentiableOn, ?_⟩
  have h : MemLp f p (ballWeightedVolume n α) ∨ p = 0 := by
    rcases eq_or_ne p 0 with hp | hp
    · exact .inr hp
    · exact .inl ((memLp_iff_eLpNorm_of_ne_zero hp).2 hf.bergmanNorm_lt_top)
  rcases h with h | rfl
  · exact (h.of_measure_le_smul ENNReal.ofReal_ne_top
      (ballWeightedVolume_le_smul hα hαβ)).eLpNorm_lt_top
  · rw [bergmanNorm_exponent_zero hf.differentiableOn.continuousOn]
    exact ENNReal.zero_lt_top

/-- A bounded holomorphic function of the ball belongs to every Bergman space. -/
theorem memBergman_of_norm_le [NormedSpace ℂ F] (hf : DifferentiableOn ℂ f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) (α : ℝ) :
    MemBergman p α f :=
  ⟨hf, (MemLp.of_bound (aestronglyMeasurable_ballWeightedVolume α hf.continuousOn) M
    ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦
      hM z hz)).eLpNorm_lt_top⟩

/-- A function of `A^p_α`, `p ≠ 0`, is in `L^p(ν_α)`. -/
theorem MemBergman.memLp [NormedSpace ℂ F] (hf : MemBergman p α f) (hp0 : p ≠ 0) :
    MemLp f p (ballWeightedVolume n α) :=
  (memLp_iff_eLpNorm_of_ne_zero hp0).2 hf.bergmanNorm_lt_top

/-- A function of `A^p_α`, `p ≥ 1`, is integrable for `ν_α`. -/
theorem MemBergman.integrable [NormedSpace ℂ F] (hf : MemBergman p α f) (hp : 1 ≤ p) :
    Integrable f (ballWeightedVolume n α) :=
  (hf.memLp (one_pos.trans_le hp).ne').integrable hp

/-! ### Comparison with the Hardy spaces -/

/-- `∫ g dν_α`, `α > -1`, is at most the supremum of the means of `g` on the spheres. -/
private theorem lintegral_ballWeightedVolume_le (hn : 1 ≤ n) (hα : -1 < α)
    {g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0∞}
    (hC : ∀ r ∈ Ioo (0 : ℝ) 1, ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      g (r • (ζ : EuclideanSpace ℂ (Fin n)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ≤ C) :
    ∫⁻ z, g z ∂ballWeightedVolume n α ≤ C := by
  have := isProbabilityMeasure_ballWeightedVolume n hα
  have h1 : ∫⁻ r, ENNReal.ofReal (ballWeightConst n α * (1 - r ^ 2) ^ α)
      ∂ballRadiusMeasure n = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := lintegral_ballWeightedVolume_polar hn α (u := fun _ ↦ 1) measurable_const
    simpa using h.symm
  rw [lintegral_ballWeightedVolume_polar hn α hg]
  refine (lintegral_mono_ae ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦
    mul_le_mul_right (hC r hr) _)).trans_eq ?_
  rw [lintegral_mul_const _ (by fun_prop), h1, one_mul]

/-- The comparison with the Hardy norm for `α > -1` and `p < ∞`. -/
private theorem bergmanNorm_le_hardyNorm_of_lt (hn : 1 ≤ n) (hα : -1 < α) (hp : p ≠ ∞)
    (hf : ContinuousOn f (ball 0 1)) : bergmanNorm p α f ≤ hardyNorm p f := by
  have hm := aestronglyMeasurable_ballWeightedVolume α hf
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [bergmanNorm, eLpNorm_exponent_zero hm]
    exact zero_le
  have hp' := ENNReal.toReal_pos hp0 hp
  rw [bergmanNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    one_div, ENNReal.rpow_inv_le_iff hp']
  classical
  set g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    (ball 0 1).piecewise (fun z ↦ ‖f z‖ₑ ^ p.toReal) 0 with hg
  have hgm : Measurable g :=
    ((ENNReal.continuous_rpow_const.comp_continuousOn
      (continuous_eNorm.comp_continuousOn hf))).measurable_piecewise continuousOn_const
      measurableSet_ball
  have hfg : ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂ballWeightedVolume n α =
      ∫⁻ z, g z ∂ballWeightedVolume n α :=
    lintegral_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦ by
      simp only [hg, piecewise_eq_of_mem _ _ _ hz])
  rw [hfg]
  refine lintegral_ballWeightedVolume_le hn hα hgm fun r hr ↦ ?_
  have h := ENNReal.rpow_le_rpow (eLpNorm_sphere_le_hardyNorm p f hr) hp'.le
  have hmem (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      r • (ζ : EuclideanSpace ℂ (Fin n)) ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere, mul_one]
    exact hr.2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun ζ : sphere
      (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n)))) hp0 hp
      (hf.comp_continuous (by fun_prop) hmem).aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp'.ne', ENNReal.rpow_one] at h
  refine le_of_eq_of_le (lintegral_congr fun ζ ↦ ?_) h
  simp only [hg, piecewise_eq_of_mem _ _ _ (hmem ζ)]

/-- **The comparison with the Hardy spaces**: `‖f‖_{A^p_α} ≤ ‖f‖_{H^p}` for a function continuous
in the ball of `ℂⁿ`, in particular for a holomorphic one, `n ≥ 1`, every `p` and every `α`. -/
theorem bergmanNorm_le_hardyNorm (hn : 1 ≤ n) (hf : ContinuousOn f (ball 0 1)) (p : ℝ≥0∞)
    (α : ℝ) : bergmanNorm p α f ≤ hardyNorm p f := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  rcases ne_or_eq p ∞ with hp | rfl
  · exact bergmanNorm_le_hardyNorm_of_lt hn hα hp hf
  rw [bergmanNorm, eLpNorm_exponent_top (aestronglyMeasurable_ballWeightedVolume α hf),
    hardyNorm_top hn hf]
  exact eLpNormEssSup_le_of_ae_eNorm_bound ((ae_mem_ball_ballWeightedVolume n α).mono
    fun z hz ↦ le_biSup (fun z ↦ ‖f z‖ₑ) hz)

/-- A function of `H^p` is in `A^p_α`, for every `p` and `α`. -/
theorem MemHardy.memBergman [NormedSpace ℂ F] (hf : MemHardy p f) (α : ℝ) :
    MemBergman p α f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact memBergman_of_norm_le hf.differentiableOn (M := ‖f 0‖)
      (fun z _ ↦ by rw [Subsingleton.elim z 0]) p α
  · exact ⟨hf.differentiableOn, (bergmanNorm_le_hardyNorm hn hf.differentiableOn.continuousOn p α
      ).trans_lt hf.hardyNorm_lt_top⟩

end AnalysisToolkit.Ball
