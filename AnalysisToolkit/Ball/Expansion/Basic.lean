/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.TaylorCoeff
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The homogeneous expansion of a holomorphic map of the unit ball

## Main definitions

* `AnalysisToolkit.homogeneousPart h j`: the homogeneous part of degree `j` of `h` at the origin,
  `h_j(z) = D^j h(0) (z, …, z) / j!`.

## Main results

* `hasSum_homogeneousPart`: a map holomorphic in the unit ball of a finite dimensional space, with
  values in a Banach space, is the sum of its homogeneous parts in the ball.
* `exists_norm_homogeneousPart_le`, `norm_homogeneousPart_le`: the Cauchy estimates of the
  homogeneous parts.
* `homogeneousPart_eq_taylorCoeff_mul_pow`: in one variable they are the Taylor terms.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open Metric Set Filter
open scoped Topology

namespace AnalysisToolkit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {h : E → F} {z : E}

/-- The homogeneous part `h_j(z) = D^j h(0) (z, …, z) / j!` of degree `j` of `h` at the origin.

Mathlib's `HasFPowerSeriesOnBall.hasSum_iteratedFDeriv` sums these terms on a ball on which `h` has
a power series. For `h` holomorphic in the unit ball of a space of several variables such a series
on the whole ball is not given directly, and `hasSum_homogeneousPart` sums the expansion on each
complex line through the origin instead. -/
def homogeneousPart (h : E → F) (j : ℕ) (z : E) : F :=
  (j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j h 0 fun _ ↦ z

/-- The homogeneous part of degree `0` is the value at the origin. -/
@[simp]
theorem homogeneousPart_zero (h : E → F) (z : E) : homogeneousPart h 0 z = h 0 := by
  simp [homogeneousPart]

/-- The homogeneous parts are continuous. -/
theorem continuous_homogeneousPart (h : E → F) (j : ℕ) : Continuous (homogeneousPart h j) := by
  unfold homogeneousPart
  fun_prop

/-- In one variable the homogeneous part is the term of the Taylor series:
`h_j(z) = a_j z^j`. -/
theorem homogeneousPart_eq_taylorCoeff_mul_pow (f : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    homogeneousPart f j z = taylorCoeff f j * z ^ j := by
  rw [homogeneousPart, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, taylorCoeff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- `h_j(w z) = w^j h_j(z)`. -/
theorem homogeneousPart_smul (h : E → F) (j : ℕ) (w : ℂ) (z : E) :
    homogeneousPart h j (w • z) = w ^ j • homogeneousPart h j z := by
  have h1 := (iteratedFDeriv ℂ j h 0).map_smul_univ (fun _ ↦ w) fun _ ↦ z
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [homogeneousPart, homogeneousPart, h1, smul_comm]

/-- The restriction of `h` to the complex line through `z` is holomorphic where it stays in the
ball. -/
private theorem differentiableOn_comp_line (hh : DifferentiableOn ℂ h (ball 0 1)) {ρ : ℝ}
    (hρ : ρ * ‖z‖ < 1) : DifferentiableOn ℂ (fun w : ℂ ↦ h (w • z)) (ball 0 ρ) :=
  hh.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ w • z).differentiableOn fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)).trans_lt hρ

variable [FiniteDimensional ℂ E] [CompleteSpace F]

/-- The Taylor coefficients of `h` on a complex line are its homogeneous parts. -/
private theorem iteratedDeriv_comp_line (hh : DifferentiableOn ℂ h (ball 0 1)) (z : E) (j : ℕ) :
    (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun w : ℂ ↦ h (w • z)) 0 = homogeneousPart h j z := by
  set L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight z with hL
  have h0 : (0 : E) ∈ ball (0 : E) 1 := by simp
  have ho : IsOpen (L ⁻¹' ball (0 : E) 1) := isOpen_ball.preimage L.continuous
  have h0' : (0 : ℂ) ∈ L ⁻¹' ball (0 : E) 1 := by simp [hL]
  have hc : ContDiffOn ℂ j h (ball 0 1) :=
    (hh.analyticOnNhd_of_finiteDimensional isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  have key := L.iteratedFDerivWithin_comp_right (f := h) hc isOpen_ball.uniqueDiffOn
    ho.uniqueDiffOn (x := 0) (by simp) (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j ho h0', map_zero,
    iteratedFDerivWithin_of_isOpen j isOpen_ball h0] at key
  have hfun : (fun w : ℂ ↦ h (w • z)) = h ∘ L := rfl
  rw [homogeneousPart, iteratedDeriv_eq_iteratedFDeriv, hfun, key]
  simp [hL]

/-- **The homogeneous expansion on a complex line**: `h(w z) = ∑ w^j h_j(z)` if `|w| ‖z‖ < 1`. -/
theorem hasSum_homogeneousPart_smul (hh : DifferentiableOn ℂ h (ball 0 1)) {w : ℂ}
    (hw : ‖w‖ * ‖z‖ < 1) : HasSum (fun j ↦ w ^ j • homogeneousPart h j z) (h (w • z)) := by
  obtain ⟨ρ, hwρ, hρ⟩ : ∃ ρ : ℝ, ‖w‖ < ρ ∧ ρ * ‖z‖ < 1 := by
    have h1 : 0 < ‖z‖ + 1 := by positivity
    refine ⟨‖w‖ + (1 - ‖w‖ * ‖z‖) / (‖z‖ + 1), lt_add_of_pos_right _
      (div_pos (by linarith) h1), ?_⟩
    have h2 : (1 - ‖w‖ * ‖z‖) / (‖z‖ + 1) * ‖z‖ < 1 - ‖w‖ * ‖z‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
      nlinarith
    linarith
  have key := Complex.hasSum_taylorSeries_on_ball (differentiableOn_comp_line hh hρ)
    (z := w) (by simpa using hwρ)
  refine key.congr_fun fun j ↦ ?_
  rw [← iteratedDeriv_comp_line hh, sub_zero, smul_comm]

/-- **The homogeneous expansion.** A map holomorphic in the unit ball is the sum of its homogeneous
parts in the ball. -/
theorem hasSum_homogeneousPart (hh : DifferentiableOn ℂ h (ball 0 1)) (hz : ‖z‖ < 1) :
    HasSum (fun j ↦ homogeneousPart h j z) (h z) := by
  simpa using hasSum_homogeneousPart_smul hh (w := 1) (z := z) (by simpa using hz)

/-- **The Cauchy estimate** of the homogeneous parts: for `0 < s < 1` there is `M` with
`‖h_j(z)‖ ≤ M / s^j` for all `j` and all `z` in the closed ball. -/
theorem exists_norm_homogeneousPart_le (hh : DifferentiableOn ℂ h (ball 0 1)) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) (z : E), ‖z‖ ≤ 1 → ‖homogeneousPart h j z‖ ≤ M / s ^ j := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hsub : closedBall (0 : E) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) s).exists_bound_of_continuousOn
    (hh.continuousOn.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hs.le]))
  refine ⟨M, hM0, fun j z hz ↦ ?_⟩
  have hmaps : MapsTo (fun w : ℂ ↦ w • z) (closedBall 0 s) (closedBall (0 : E) s) :=
    fun w hw ↦ by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans hw
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ h (w • z)) (ball 0 s) := by
    refine ⟨differentiableOn_comp_line hh ((mul_le_of_le_one_right hs.le hz).trans_lt hs1), ?_⟩
    rw [closure_ball _ hs.ne']
    exact (hh.continuousOn.mono hsub).comp (by fun_prop) hmaps
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hs hd
    fun w hw ↦ hM _ (hmaps (sphere_subset_closedBall hw))
  rw [← iteratedDeriv_comp_line hh, norm_smul, norm_inv, RCLike.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

/-- **The Cauchy estimate for bounded maps**: if `‖h‖ ≤ K` in the unit ball then
`‖h_j(z)‖ ≤ K ‖z‖^j` for all `j` and all `z`. -/
theorem norm_homogeneousPart_le (hh : DifferentiableOn ℂ h (ball 0 1)) {K : ℝ}
    (hK : ∀ z ∈ ball (0 : E) 1, ‖h z‖ ≤ K) (j : ℕ) (z : E) :
    ‖homogeneousPart h j z‖ ≤ K * ‖z‖ ^ j := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne j 0 with rfl | hj
    · simpa using hK 0 (mem_ball_self one_pos)
    have h1 := homogeneousPart_smul h j 0 (0 : E)
    rw [zero_smul, zero_pow hj, zero_smul] at h1
    rw [h1, norm_zero, norm_zero, zero_pow hj, mul_zero]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb : ∀ᶠ r : ℝ in 𝓝[<] ‖z‖⁻¹, ‖homogeneousPart h j z‖ ≤ K / r ^ j := by
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hz0)] with r hr
    have hr1 : r * ‖z‖ < 1 := by
      calc r * ‖z‖ < ‖z‖⁻¹ * ‖z‖ := mul_lt_mul_of_pos_right hr.2 hz0
        _ = 1 := inv_mul_cancel₀ hz0.ne'
    have hmaps : MapsTo (fun w : ℂ ↦ w • z) (closedBall 0 r) (ball (0 : E) 1) := fun w hw ↦ by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, norm_smul]
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_lt hr1
    have hd : DiffContOnCl ℂ (fun w : ℂ ↦ h (w • z)) (ball 0 r) := by
      refine ⟨differentiableOn_comp_line hh hr1, ?_⟩
      rw [closure_ball _ hr.1.ne']
      exact hh.continuousOn.comp (by fun_prop) hmaps
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr.1 hd
      fun w hw ↦ hK _ (hmaps (sphere_subset_closedBall hw))
    rw [← iteratedDeriv_comp_line hh, norm_smul, norm_inv, RCLike.norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    exact h1.trans_eq (by ring)
  have hlim : Tendsto (fun r : ℝ ↦ K / r ^ j) (𝓝[<] ‖z‖⁻¹) (𝓝 (K / ‖z‖⁻¹ ^ j)) :=
    (tendsto_const_nhds.div (tendsto_id.pow j) (pow_pos (inv_pos.2 hz0) j).ne').mono_left
      nhdsWithin_le_nhds
  exact (ge_of_tendsto hlim hb).trans_eq (by rw [inv_pow, div_inv_eq_mul])

end AnalysisToolkit
