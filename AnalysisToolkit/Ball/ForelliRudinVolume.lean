/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.ForelliRudin

/-!
# The Forelli–Rudin estimates in the unit ball of `ℂⁿ` for the Lebesgue measure

For `α > -1`, real `β` and `|z| < 1` the integral `∫ (1-|w|²)^α / |1 - ⟨z,w⟩|^β dV(w)` over the
unit ball, `dV` the Lebesgue measure of `ℂⁿ`, is `V ₂F₁(β/2, β/2; n+α+1; |z|²)` with
`V = π^n Γ(α+1) / Γ(n+α+1)`. Here `⟨z,w⟩` is `inner ℂ w z`.

## Main results

* `setLIntegral_rpow_div_norm_one_sub_inner_rpow`: the exact formula.
* `forelliRudin_ball_volume_of_lt`, `exists_forelliRudin_ball_volume_of_eq`,
  `forelliRudin_ball_volume_of_gt`: the bounds for `β < n+α+1`, `β = n+α+1`, `β > n+α+1`.

**Provenance.** New: a consequence of the exact formula of `Ball/ForelliRudin`. General references:
W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*, 1980; K. Zhu, *Spaces of Holomorphic
Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Real

namespace AnalysisToolkit

variable {n : ℕ} {α β : ℝ} {z : EuclideanSpace ℂ (Fin n)}

private theorem norm_sq_mem_Ico (hz : ‖z‖ < 1) : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_lt_one₀ (norm_nonneg _) hz two_ne_zero⟩

private theorem volume_ball_complex (n : ℕ) :
    volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) = ENNReal.ofReal (π ^ n / n.factorial) := by
  have h : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 0)))) := by
      rw [h, mul_zero]
      infer_instance
    rw [← ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 0))).measurePreserving_repr_symm
      ).measure_preimage measurableSet_ball.nullMeasurableSet,
      volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (by simp)]
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [InnerProductSpace.volume_ball_of_dim_even h, ENNReal.ofReal_one, one_pow, one_mul]

/-- `(1-|w|²)^α dV = V dν_α` on the unit ball. -/
private theorem setLIntegral_ball_eq (hα : -1 < α) (β : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) =
      ENNReal.ofReal (π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1)) *
        ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-β)) ∂ballWeightedVolume n α := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc := ballWeightConst_pos n hα
  have hv : ∀ F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞, ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      F w = volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) * ∫⁻ w, F w ∂ballVolume n := by
    intro F
    rw [ballVolume, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne,
      one_mul]
  have e : π ^ n / n.factorial =
      π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) * ballWeightConst n α := by
    have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
    have h2 := (Real.Gamma_pos_of_pos (by linarith : 0 < n + α + 1)).ne'
    have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    rw [ballWeightConst_of_neg_one_lt n hα]
    field_simp
  have hK : 0 ≤ π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) :=
    div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le _)
      (Real.Gamma_nonneg_of_nonneg (by linarith))) (Real.Gamma_nonneg_of_nonneg (by linarith))
  rw [hv, volume_ball_complex, e, ENNReal.ofReal_mul hK, mul_assoc, lintegral_ballWeightedVolume,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (lintegral_congr_ae ((ae_mem_ball_ballVolume n).mono fun w hw ↦ ?_))
  replace hw := mem_ball_zero_iff.1 hw
  have h1 : 0 ≤ (1 - ‖w‖ ^ 2) ^ α :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _
  dsimp only
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (mul_nonneg hc.le h1),
    Real.rpow_neg (norm_nonneg _), div_eq_mul_inv, mul_assoc]

/-- **The exact formula in the ball with the Lebesgue measure** `dV`: for `α > -1`, every real `β`
and `|z| < 1`, `∫ (1-|w|²)^α / |1 - ⟨z,w⟩|^β dV(w) = V ₂F₁(β/2, β/2; n+α+1; |z|²)` with
`V = π^n Γ(α+1) / Γ(n+α+1)`. -/
theorem setLIntegral_rpow_div_norm_one_sub_inner_rpow (hα : -1 < α) (β : ℝ) (hz : ‖z‖ < 1) :
    ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) =
      ENNReal.ofReal (π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) *
        ₂F₁ (β / 2) (β / 2) (n + α + 1) (‖z‖ ^ 2)) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := lintegral_norm_one_sub_inner_rpow_ballWeightedVolume (n := n) hα
    (β - n - 1 - α) hz
  rw [show ((n : ℝ) + α + 1 + (β - n - 1 - α)) / 2 = β / 2 by ring,
    show -((n : ℝ) + 1 + α + (β - n - 1 - α)) = -β by ring] at h
  have hK : 0 ≤ π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) :=
    div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le _)
      (Real.Gamma_nonneg_of_nonneg (by linarith))) (Real.Gamma_nonneg_of_nonneg (by linarith))
  rw [setLIntegral_ball_eq hα, h, ← ENNReal.ofReal_mul hK]

private theorem const_pos (n : ℕ) (hα : -1 < α) :
    0 < π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact div_pos (mul_pos (pow_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- **Forelli–Rudin, ball, Lebesgue measure, `β < n+α+1`**: for `α > -1` and `|z| < 1`, with
`V = π^n Γ(α+1) / Γ(n+α+1)`,
`V ≤ ∫ (1-|w|²)^α / |1 - ⟨z,w⟩|^β dV(w) ≤ V Γ(n+α+1) Γ(n+α+1-β) / Γ(n+α+1-β/2)²`.
The constants are sharp and depend on `n`, `α` and `β` only. -/
theorem forelliRudin_ball_volume_of_lt (hα : -1 < α) (hβ : β < n + α + 1) (hz : ‖z‖ < 1) :
    ENNReal.ofReal (π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1)) ≤
        ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) ∧
      ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) ≤
        ENNReal.ofReal (π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) *
          (Real.Gamma (n + α + 1) * Real.Gamma (n + α + 1 - β) /
            Real.Gamma (n + α + 1 - β / 2) ^ 2)) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK := (const_pos n hα).le
  have h := ordinaryHypergeometric_bounds_of_neg (by linarith : (0 : ℝ) < n + α + 1)
    (by linarith : β - n - 1 - α < 0) (norm_sq_mem_Ico hz)
  rw [show ((n : ℝ) + α + 1 + (β - n - 1 - α)) / 2 = β / 2 by ring,
    show -(β - n - 1 - α) = n + α + 1 - β by ring,
    show ((n : ℝ) + α + 1 - (β - n - 1 - α)) / 2 = n + α + 1 - β / 2 by ring] at h
  rw [setLIntegral_rpow_div_norm_one_sub_inner_rpow hα β hz]
  exact ⟨ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hK h.1),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.2 hK)⟩

/-- **Forelli–Rudin, ball, Lebesgue measure, `β = n+α+1`**: for `α > -1` the integral
`∫ (1-|w|²)^α / |1 - ⟨z,w⟩|^β dV(w)` is comparable with `1 + log (1/(1-|z|²))` for `|z| < 1`,
with constants that depend on `n` and `α` only. -/
theorem exists_forelliRudin_ball_volume_of_eq (n : ℕ) (hα : -1 < α) (hβ : β = n + α + 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) ≤
          ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) ∧
        ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) ≤
          ENNReal.ofReal (C * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_ordinaryHypergeometric_bounds_zero (by linarith : (0 : ℝ) < n + α + 1)
  have hK := const_pos n hα
  refine ⟨_, _, mul_pos hK hc, mul_pos hK hC, fun z hz ↦ ?_⟩
  rw [setLIntegral_rpow_div_norm_one_sub_inner_rpow hα _ hz, hβ, mul_assoc, mul_assoc]
  have := h (‖z‖ ^ 2) (norm_sq_mem_Ico hz)
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left this.1 hK.le),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left this.2 hK.le)⟩

/-- **Forelli–Rudin, ball, Lebesgue measure, `β > n+α+1`**: for `α > -1` and `|z| < 1`, with
`V = π^n Γ(α+1) / Γ(n+α+1)`, the integral `∫ (1-|w|²)^α / |1 - ⟨z,w⟩|^β dV(w)` lies between
`V (1-|z|²)^(n+α+1-β)` and `V Γ(n+α+1) Γ(β-n-α-1) / Γ(β/2)² (1-|z|²)^(n+α+1-β)`. The constants
are sharp and depend on `n`, `α` and `β` only. -/
theorem forelliRudin_ball_volume_of_gt (hα : -1 < α) (hβ : n + α + 1 < β) (hz : ‖z‖ < 1) :
    ENNReal.ofReal (π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) *
          (1 - ‖z‖ ^ 2) ^ ((n : ℝ) + α + 1 - β)) ≤
        ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) ∧
      ∫⁻ w in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α / ‖1 - inner ℂ w z‖ ^ β) ≤
        ENNReal.ofReal (π ^ n * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) *
          (Real.Gamma (n + α + 1) * Real.Gamma (β - n - α - 1) / Real.Gamma (β / 2) ^ 2) *
            (1 - ‖z‖ ^ 2) ^ ((n : ℝ) + α + 1 - β)) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK := (const_pos n hα).le
  have h := ordinaryHypergeometric_bounds_of_pos (by linarith : (0 : ℝ) < n + α + 1)
    (by linarith : 0 < β - n - 1 - α) (norm_sq_mem_Ico hz)
  rw [show ((n : ℝ) + α + 1 + (β - n - 1 - α)) / 2 = β / 2 by ring,
    show -(β - n - 1 - α) = n + α + 1 - β by ring,
    show β - n - 1 - α = β - n - α - 1 by ring] at h
  rw [setLIntegral_rpow_div_norm_one_sub_inner_rpow hα β hz, mul_assoc]
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.1 hK),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.2 hK)⟩

end AnalysisToolkit
