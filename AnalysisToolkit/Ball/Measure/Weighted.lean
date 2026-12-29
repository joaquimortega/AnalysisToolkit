/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Measure.Invariant

/-!
# The weighted probability measures of the unit ball of `ℂⁿ`

## Main definitions

* `AnalysisToolkit.ballWeightConst n α = Γ(n+α+1) / (n! Γ(α+1))` for `α > -1`, and `0` otherwise.
* `AnalysisToolkit.ballWeightedVolume n α`: the measure `dν_α = c_α (1 - ‖z‖²)^α dν`, with `ν` the
  normalized volume and `c_α` the constant above; it is `0` for `α ≤ -1`.

## Main results

* `isProbabilityMeasure_ballWeightedVolume`: `ν_α` is a probability measure for `α > -1`.
* `map_ballInvolution_ballWeightedVolume`: the image of `ν_α` by `φ_a` has the density
  `((1 - ‖a‖²) / |1 - ⟨z, a⟩|²)^(n+1+α)` with respect to `ν_α`.
* `lintegral_ballWeightedVolume_comp_ballInvolution`,
  `integral_ballWeightedVolume_comp_ballInvolution`: invariance with the Jacobian.
* `tendsto_ballWeightConst`: `c_α → 0` as `α ↓ -1`.
* `lintegral_ballWeightedVolume_polar`, `integral_ballWeightedVolume_polar`: polar coordinates.
* `lintegral_norm_pow_ballWeightedVolume`: the moments
  `∫ ‖z‖^(2k) dν_α = Γ(n+k) Γ(n+α+1) / (Γ(n) Γ(n+k+α+1))`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} {α : ℝ}

/-- The constant `c_α = Γ(n+α+1) / (n! Γ(α+1))` of the weighted volume of the ball of `ℂⁿ`, for
`α > -1`. It is `0` for `α ≤ -1`. -/
def ballWeightConst (n : ℕ) (α : ℝ) : ℝ :=
  if -1 < α then Real.Gamma (n + α + 1) / (n.factorial * Real.Gamma (α + 1)) else 0

/-- `c_α = Γ(n+α+1) / (n! Γ(α+1))` for `α > -1`. -/
theorem ballWeightConst_of_neg_one_lt (n : ℕ) (hα : -1 < α) :
    ballWeightConst n α = Real.Gamma (n + α + 1) / (n.factorial * Real.Gamma (α + 1)) :=
  ite_eq_left hα

/-- `c_α = 0` for `α ≤ -1`. -/
theorem ballWeightConst_of_le_neg_one (n : ℕ) (hα : α ≤ -1) : ballWeightConst n α = 0 :=
  ite_eq_right hα.not_gt

/-- `c_α > 0` for `α > -1`. -/
theorem ballWeightConst_pos (n : ℕ) (hα : -1 < α) : 0 < ballWeightConst n α := by
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < n + α + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [ballWeightConst_of_neg_one_lt n hα]
  exact div_pos (Real.Gamma_pos_of_pos h2)
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos h1))

/-- `c_α ≥ 0` for every `α`. -/
theorem ballWeightConst_nonneg (n : ℕ) (α : ℝ) : 0 ≤ ballWeightConst n α := by
  rcases le_or_gt α (-1) with hα | hα
  · rw [ballWeightConst_of_le_neg_one n hα]
  · exact (ballWeightConst_pos n hα).le

/-- `c_0 = 1`. -/
@[simp]
theorem ballWeightConst_zero (n : ℕ) : ballWeightConst n 0 = 1 := by
  rw [ballWeightConst_of_neg_one_lt n (by norm_num), add_zero, zero_add,
    Real.Gamma_nat_eq_factorial, Real.Gamma_one, mul_one, div_self (by positivity)]

/-- The weighted volume `dν_α = c_α (1 - ‖z‖²)^α dν` of the unit ball of `ℂⁿ`. For `α > -1` it is
a probability measure; for `α ≤ -1` it is `0`, as `c_α = 0`. -/
def ballWeightedVolume (n : ℕ) (α : ℝ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (ballVolume n).withDensity fun z ↦
    ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α)

/-- `ν_0` is the normalized volume. -/
@[simp]
theorem ballWeightedVolume_zero (n : ℕ) : ballWeightedVolume n 0 = ballVolume n := by
  simp [ballWeightedVolume]

/-- For `α ≤ -1` the measure `ν_α` is `0`. -/
theorem ballWeightedVolume_of_le_neg_one (n : ℕ) (hα : α ≤ -1) : ballWeightedVolume n α = 0 := by
  simp [ballWeightedVolume, ballWeightConst_of_le_neg_one n hα]

/-- `ν_α`-almost every point is in the open unit ball. -/
theorem ae_mem_ball_ballWeightedVolume (n : ℕ) (α : ℝ) :
    ∀ᵐ z ∂ballWeightedVolume n α, z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_ball_ballVolume n)

/-- A function continuous in the ball is measurable for `ν_α`. -/
theorem aestronglyMeasurable_ballWeightedVolume {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {f : EuclideanSpace ℂ (Fin n) → X} (α : ℝ)
    (hf : ContinuousOn f (ball 0 1)) : AEStronglyMeasurable f (ballWeightedVolume n α) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := ball 0 1)
    (ae_mem_ball_ballWeightedVolume n α)]
  exact hf.aestronglyMeasurable measurableSet_ball

/-- The beta integral that normalizes the weighted volume. -/
private theorem lintegral_beta (hn : 1 ≤ n) (hα : -1 < α) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (n * t ^ (n - 1)) *
      ENNReal.ofReal (ballWeightConst n α * (1 - t) ^ α) = 1 := by
  have h1 : 0 < α + 1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (n.factorial : ℝ) = n * Real.Gamma n := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn'.ne']
  have hB : ballWeightConst n α * n = 1 / beta n (α + 1) := by
    have h2 := (Real.Gamma_pos_of_pos h1).ne'
    have h3 := (Real.Gamma_pos_of_pos hn').ne'
    rw [ballWeightConst_of_neg_one_lt n hα, beta, hfac, one_div_div, ← add_assoc]
    field_simp
  rw [← lintegral_betaPDF_eq_one hn' h1, lintegral_betaPDF]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 := ht.1.le
  rw [← ENNReal.ofReal_mul (mul_nonneg hn'.le (pow_nonneg ht0 _))]
  congr 1
  rw [add_sub_cancel_right, ← hB, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_pred hn],
    Real.rpow_natCast]
  ring

/-- `ν_α` is a probability measure for `α > -1`. -/
theorem isProbabilityMeasure_ballWeightedVolume (n : ℕ) (hα : -1 < α) :
    IsProbabilityMeasure (ballWeightedVolume n α) := by
  refine ⟨?_⟩
  rw [ballWeightedVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h (z : EuclideanSpace ℂ (Fin 0)) : ‖z‖ = 0 := by
      rw [Subsingleton.elim z 0, norm_zero]
    have h1 : ballWeightConst 0 α = 1 := by
      rw [ballWeightConst_of_neg_one_lt 0 hα, Nat.cast_zero, zero_add, Nat.factorial_zero,
        Nat.cast_one, one_mul,
        div_self (Real.Gamma_pos_of_pos (by linarith)).ne']
    simp [h, h1]
  · rw [lintegral_ballVolume_comp_norm_sq (g := fun t ↦ ENNReal.ofReal
      (ballWeightConst n α * (1 - t) ^ α)) hn (by fun_prop)]
    exact lintegral_beta hn hα

/-- `ν_α` is a finite measure for every `α`. -/
instance isFiniteMeasure_ballWeightedVolume (n : ℕ) (α : ℝ) :
    IsFiniteMeasure (ballWeightedVolume n α) := by
  rcases le_or_gt α (-1) with hα | hα
  · rw [ballWeightedVolume_of_le_neg_one n hα]
    infer_instance
  · have := isProbabilityMeasure_ballWeightedVolume n hα
    infer_instance

/-- `dν_α = c_α (1 - ‖z‖²)^α dν`, for lower integrals. -/
theorem lintegral_ballWeightedVolume (n : ℕ) (α : ℝ) (F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ z, F z ∂ballWeightedVolume n α =
      ∫⁻ z, ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α) * F z ∂ballVolume n :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) F

/-- `dν_α = c_α (1 - ‖z‖²)^α dν`, for Bochner integrals. -/
theorem integral_ballWeightedVolume (n : ℕ) (α : ℝ) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : EuclideanSpace ℂ (Fin n) → G) :
    ∫ z, f z ∂ballWeightedVolume n α =
      ∫ z, (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α) • f z ∂ballVolume n := by
  rw [ballWeightedVolume, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_mem_ball_ballVolume n).mono fun z hz ↦ ?_)
  replace hz := mem_ball_zero_iff.1 hz
  have h : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (ballWeightConst_nonneg n α) (Real.rpow_nonneg h _))]

/-- `ν_α = c_α (1 - ‖z‖²)^(n+1+α) dλ`, `λ` the invariant measure. -/
theorem ballWeightedVolume_eq_withDensity (n : ℕ) (α : ℝ) :
    ballWeightedVolume n α = (ballInvariantVolume n).withDensity fun z ↦
      ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ ((n : ℝ) + 1 + α)) := by
  rw [ballWeightedVolume, ballInvariantVolume,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ((ae_mem_ball_ballVolume n).mono fun z hz ↦ ?_)
  replace hz := mem_ball_zero_iff.1 hz
  have ht : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg ht.le _))]
  rw [show (n : ℝ) + 1 + α = ((n + 1 : ℕ) : ℝ) + α by push_cast; ring, Real.rpow_add ht,
    Real.rpow_natCast]
  field_simp

/-- **Invariance with the Jacobian**:
`∫ ((1 - ‖a‖²) / |1 - ⟨z, a⟩|²)^(n+1+α) F(φ_a z) dν_α = ∫ F dν_α`, for `a` in the ball and every
`F`. -/
theorem lintegral_ballWeightedVolume_comp_ballInvolution (ha : ‖a‖ < 1) (α : ℝ)
    (F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ ((n : ℝ) + 1 + α)) *
      F (ballInvolution a z) ∂ballWeightedVolume n α = ∫⁻ z, F z ∂ballWeightedVolume n α := by
  set s : ℝ := (n : ℝ) + 1 + α
  set d : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ s) with hd
  have hdm : Measurable d := by fun_prop
  have key (G : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
      ∫⁻ z, G z ∂ballWeightedVolume n α = ∫⁻ z, d z * G z ∂ballInvariantVolume n := by
    rw [ballWeightedVolume_eq_withDensity]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hdm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) G
  rw [key, key F, ← lintegral_ballInvariantVolume_comp_ballInvolution ha fun z ↦ d z * F z]
  refine lintegral_congr_ae ((ae_mem_ball_ballInvariantVolume n).mono fun z hz ↦ ?_)
  replace hz := mem_ball_zero_iff.1 hz
  have hz0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ha0 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hJ0 : 0 ≤ ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ s :=
    Real.rpow_nonneg (div_nonneg ha0 (sq_nonneg _)) _
  have h : d (ballInvolution a z) =
      d z * ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ s) := by
    simp only [hd]
    rw [one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz.le),
      ← ENNReal.ofReal_mul' hJ0, ← div_mul_eq_mul_div,
      Real.mul_rpow (div_nonneg ha0 (sq_nonneg _)) hz0]
    congr 1
    ring
  dsimp only
  rw [h, mul_assoc]

/-- **Invariance with the Jacobian for vector integrals**:
`∫ ((1 - ‖a‖²) / |1 - ⟨z, a⟩|²)^(n+1+α) • F(φ_a z) dν_α = ∫ F dν_α`, for `a` in the ball and every
`F`. -/
theorem integral_ballWeightedVolume_comp_ballInvolution {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (ha : ‖a‖ < 1) (α : ℝ) (F : EuclideanSpace ℂ (Fin n) → G) :
    ∫ z, ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ ((n : ℝ) + 1 + α) • F (ballInvolution a z)
      ∂ballWeightedVolume n α = ∫ z, F z ∂ballWeightedVolume n α := by
  set d : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun z ↦ ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ ((n : ℝ) + 1 + α) with hd
  have hm : Measurable fun z ↦ ENNReal.ofReal (d z) := by fun_prop
  have h (H : EuclideanSpace ℂ (Fin n) → G) : ∫ z, H z ∂ballWeightedVolume n α =
      ∫ z, (ENNReal.ofReal (d z)).toReal • H z ∂ballInvariantVolume n := by
    rw [ballWeightedVolume_eq_withDensity]
    exact integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) H
  have hd0 (w : EuclideanSpace ℂ (Fin n)) (hw : ‖w‖ < 1) : (ENNReal.ofReal (d w)).toReal = d w :=
    ENNReal.toReal_ofReal (mul_nonneg (ballWeightConst_nonneg n α)
      (Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _))
  rw [h, h, ← integral_ballInvariantVolume_comp_ballInvolution ha
    fun z ↦ (ENNReal.ofReal (d z)).toReal • F z]
  refine integral_congr_ae ((ae_mem_ball_ballInvariantVolume n).mono fun z hz ↦ ?_)
  replace hz := mem_ball_zero_iff.1 hz
  have hz0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ha0 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  dsimp only
  rw [smul_smul, hd0 z hz, hd0 _ (norm_ballInvolution_lt_one ha hz), hd]
  dsimp only
  rw [one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz.le),
    ← div_mul_eq_mul_div, Real.mul_rpow (div_nonneg ha0 (sq_nonneg _)) hz0]
  congr 1
  ring

/-- The Jacobians of `φ_a` at `z` and at `φ_a z` are inverse to each other. -/
private theorem jacobian_mul_jacobian (ha : ‖a‖ < 1) {z : EuclideanSpace ℂ (Fin n)}
    (hz : ‖z‖ < 1) :
    (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 *
      ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a (ballInvolution a z)‖ ^ 2) = 1 := by
  have hz0 : 1 - ‖z‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact this.ne'
  have h1 := one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz.le)
  have h2 := one_sub_norm_sq_ballInvolution ha.le
    (one_sub_inner_ne_zero ha (norm_ballInvolution_lt_one ha hz).le)
  rw [ballInvolution_ballInvolution ha hz.le, h1] at h2
  refine mul_right_cancel₀ hz0 ?_
  rw [one_mul]
  conv_rhs => rw [h2]
  ring

/-- **Change of variables.** The image of `ν_α` by the involution `φ_a` has the density
`((1 - ‖a‖²) / |1 - ⟨z, a⟩|²)^(n+1+α)` with respect to `ν_α`. -/
theorem map_ballInvolution_ballWeightedVolume (ha : ‖a‖ < 1) (α : ℝ) :
    (ballWeightedVolume n α).map (ballInvolution a) =
      (ballWeightedVolume n α).withDensity fun z ↦
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ ((n : ℝ) + 1 + α)) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z :=
    (innerSL ℂ a).continuous.measurable
  have ha0 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [lintegral_map hf (measurable_ballInvolution a),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  refine Eq.trans (lintegral_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦ ?_))
    (lintegral_ballWeightedVolume_comp_ballInvolution ha α _)
  replace hz := mem_ball_zero_iff.1 hz
  dsimp only
  rw [Pi.mul_apply, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ha0 (sq_nonneg _)) _),
    ← Real.mul_rpow (div_nonneg ha0 (sq_nonneg _)) (div_nonneg ha0 (sq_nonneg _)),
    jacobian_mul_jacobian ha hz, Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- `c_α → 0` as `α ↓ -1`, for `n ≥ 1`. -/
theorem tendsto_ballWeightConst (hn : 1 ≤ n) :
    Tendsto (ballWeightConst n) (𝓝[>] (-1)) (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG (s : ℝ) (hs : 0 < s) : ContinuousAt Real.Gamma s :=
    (Real.differentiableAt_Gamma fun m ↦ by
      have := Nat.cast_nonneg (α := ℝ) m; linarith).continuousAt
  set g : ℝ → ℝ := fun α ↦
    Real.Gamma (n + α + 1) * (α + 1) / (n.factorial * Real.Gamma (α + 2)) with hg
  have h1 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (n + α + 1)) (-1) :=
    ContinuousAt.comp (g := Real.Gamma) (hG _ (by linarith))
      (by fun_prop : ContinuousAt (fun α : ℝ ↦ n + α + 1) (-1))
  have h2 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α + 2)) (-1) :=
    ContinuousAt.comp (g := Real.Gamma) (hG _ (by norm_num))
      (by fun_prop : ContinuousAt (fun α : ℝ ↦ α + 2) (-1))
  have h3 : ContinuousAt g (-1) :=
    (h1.mul (by fun_prop)).div (continuousAt_const.mul h2)
      (mul_ne_zero (by positivity) (Real.Gamma_pos_of_pos (by norm_num)).ne')
  have h4 : g (-1) = 0 := by simp [hg]
  refine Tendsto.congr' ?_ (h4 ▸ h3.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with α (hα : -1 < α)
  have h5 : α + 1 ≠ 0 := by intro h; linarith
  rw [hg, ballWeightConst_of_neg_one_lt n hα]
  simp only
  rw [show α + 2 = α + 1 + 1 by ring, Real.Gamma_add_one h5]
  field_simp

/-! ### Polar coordinates and radial moments -/

/-- **Polar coordinates** for the weighted volume of the ball of `ℂⁿ`, `n ≥ 1`:
`∫ u dν_α = ∫ c_α (1 - r²)^α ∫ u(r ζ) dσ(ζ) (2n r^(2n-1) dr)`. -/
theorem lintegral_ballWeightedVolume_polar (hn : 1 ≤ n) (α : ℝ)
    {u : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ z, u z ∂ballWeightedVolume n α =
      ∫⁻ r, ENNReal.ofReal (ballWeightConst n α * (1 - r ^ 2) ^ α) *
        ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, u (r • (ζ : EuclideanSpace ℂ (Fin n)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ∂ballRadiusMeasure n := by
  have hm : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      p.1 • (p.2 : EuclideanSpace ℂ (Fin n)) := by fun_prop
  have hg : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α) * u z :=
    Measurable.mul (by fun_prop) hu
  have hg' : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ENNReal.ofReal (ballWeightConst n α *
        (1 - ‖p.1 • (p.2 : EuclideanSpace ℂ (Fin n))‖ ^ 2) ^ α) *
        u (p.1 • (p.2 : EuclideanSpace ℂ (Fin n))) := hg.comp hm
  rw [lintegral_ballWeightedVolume, ← map_smul_prod_ballVolume hn, lintegral_map hg hm,
    lintegral_prod _ hg'.aemeasurable]
  refine lintegral_congr_ae ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦ ?_)
  have h1 (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr.1.le]
  simp only [h1]
  rw [lintegral_const_mul _ (by fun_prop)]

/-- **Polar coordinates** for an integrable function and the weighted volume of the ball of `ℂⁿ`,
`n ≥ 1`. -/
theorem integral_ballWeightedVolume_polar (hn : 1 ≤ n) (α : ℝ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : EuclideanSpace ℂ (Fin n) → G}
    (hf : Integrable f (ballWeightedVolume n α)) :
    ∫ z, f z ∂ballWeightedVolume n α =
      ∫ r, (ballWeightConst n α * (1 - r ^ 2) ^ α) •
        ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f (r • (ζ : EuclideanSpace ℂ (Fin n)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ∂ballRadiusMeasure n := by
  have hd : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α) := by fun_prop
  have hfin : ∀ᵐ z ∂ballVolume n,
      ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [ballWeightedVolume, integrable_withDensity_iff_integrable_smul' hd hfin] at hf
  have h : ∀ᵐ z ∂ballVolume n,
      (ENNReal.ofReal (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α)).toReal • f z =
        (ballWeightConst n α * (1 - ‖z‖ ^ 2) ^ α) • f z := by
    refine (ae_mem_ball_ballVolume n).mono fun z hz ↦ ?_
    replace hz := mem_ball_zero_iff.1 hz
    have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [ENNReal.toReal_ofReal (mul_nonneg (ballWeightConst_nonneg n α) (Real.rpow_nonneg h0 _))]
  rw [integral_ballWeightedVolume, integral_ballVolume_polar hn (hf.congr h)]
  refine integral_congr_ae ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦ ?_)
  dsimp only
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have h1 : ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr.1.le]
  simp only [h1]

/-- The law of `‖z‖²` for the weighted volume of the ball of `ℂⁿ`, `n ≥ 1`:
`∫ g(‖z‖²) dν_α = ∫₀¹ n t^(n-1) c_α (1-t)^α g(t) dt`. -/
theorem lintegral_ballWeightedVolume_comp_norm_sq (hn : 1 ≤ n) (α : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z : EuclideanSpace ℂ (Fin n), g (‖z‖ ^ 2) ∂ballWeightedVolume n α =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (n * t ^ (n - 1)) *
        (ENNReal.ofReal (ballWeightConst n α * (1 - t) ^ α) * g t) := by
  rw [lintegral_ballWeightedVolume]
  exact lintegral_ballVolume_comp_norm_sq (g := fun t ↦
    ENNReal.ofReal (ballWeightConst n α * (1 - t) ^ α) * g t) hn (by fun_prop)

/-- **The radial moments** of the weighted volume of the ball of `ℂⁿ`, `n ≥ 1`, `α > -1`:
`∫ ‖z‖^(2k) dν_α = Γ(n+k) Γ(n+α+1) / (Γ(n) Γ(n+k+α+1))`. -/
theorem lintegral_norm_pow_ballWeightedVolume (hn : 1 ≤ n) (hα : -1 < α) (k : ℕ) :
    ∫⁻ z : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂ballWeightedVolume n α =
      ENNReal.ofReal (Real.Gamma (n + k) * Real.Gamma (n + α + 1) /
        (Real.Gamma n * Real.Gamma (n + k + α + 1))) := by
  have h1 : 0 < α + 1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk : (0 : ℝ) < n + k := by positivity
  have hB := beta_pos hnk h1
  set C : ℝ := n * ballWeightConst n α * beta (n + k) (α + 1) with hC
  have hc := ballWeightConst_nonneg n α
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg hn'.le hc) hB.le
  have hval : C = Real.Gamma (n + k) * Real.Gamma (n + α + 1) /
      (Real.Gamma n * Real.Gamma (n + k + α + 1)) := by
    have h2 := (Real.Gamma_pos_of_pos h1).ne'
    have h3 := (Real.Gamma_pos_of_pos hn').ne'
    have h4 : (n.factorial : ℝ) = n * Real.Gamma n := by
      rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn'.ne']
    rw [hC, ballWeightConst_of_neg_one_lt n hα, beta, h4, ← add_assoc]
    field_simp
  simp_rw [pow_mul]
  rw [lintegral_ballWeightedVolume_comp_norm_sq (g := fun t ↦ ENNReal.ofReal (t ^ k)) hn α
    (by fun_prop), ← hval, ← mul_one (ENNReal.ofReal C), ← lintegral_betaPDF_eq_one hnk h1,
    lintegral_betaPDF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 := ht.1.le
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hC0]
  congr 1
  rw [add_sub_cancel_right, show (n : ℝ) + k - 1 = ((n - 1 + k : ℕ) : ℝ) by
    rw [Nat.cast_add, Nat.cast_pred hn]; ring, Real.rpow_natCast, pow_add, hC]
  field_simp

/-- **The radial moments**, for the Bochner integral:
`∫ ‖z‖^(2k) dν_α = Γ(n+k) Γ(n+α+1) / (Γ(n) Γ(n+k+α+1))`, `n ≥ 1`, `α > -1`. -/
theorem integral_norm_pow_ballWeightedVolume (hn : 1 ≤ n) (hα : -1 < α) (k : ℕ) :
    ∫ z : EuclideanSpace ℂ (Fin n), ‖z‖ ^ (2 * k) ∂ballWeightedVolume n α =
      Real.Gamma (n + k) * Real.Gamma (n + α + 1) /
        (Real.Gamma n * Real.Gamma (n + k + α + 1)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have _ : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ pow_nonneg (norm_nonneg z) _)
    (by fun_prop : Measurable _).aestronglyMeasurable,
    lintegral_norm_pow_ballWeightedVolume hn hα, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (Real.Gamma_nonneg_of_nonneg (by linarith))
      (Real.Gamma_nonneg_of_nonneg (by linarith)))
    (mul_nonneg (Real.Gamma_nonneg_of_nonneg (by linarith))
      (Real.Gamma_nonneg_of_nonneg (by linarith)))

end AnalysisToolkit
