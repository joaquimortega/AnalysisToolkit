/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Weights.LocalApprox

/-!
# Local estimates of holomorphic functions in weighted spaces

`(φ, μ)` is a continuous subharmonic weight (`IsSubharmonicWeight`, `Δφ = μ` with the standard
Laplacian), `ball a R` a disc in its domain and `f` holomorphic on it, with values in a complex
normed space.

## Main results

* `IsSubharmonicWeight.ofReal_norm_rpow_mul_exp_le_setLIntegral_ball` (and
  `…_of_potential_le`): sub-mean-value inequality for `‖f‖ ^ p e^{-pφ}`, `p ≥ 0`.
* `IsSubharmonicWeight.ofReal_abs_norm_rpow_mul_exp_sub_le_setLIntegral_ball`,
  `.ofReal_norm_fderiv_norm_rpow_mul_exp_le_setLIntegral_ball`: Lipschitz and gradient estimates of
  `‖f‖ ^ p e^{-pφ}`, `p ≥ 1`.
* `IsSubharmonicWeight.tsum_ofReal_norm_rpow_mul_exp_le_setLIntegral`: the **Plancherel–Pólya**
  inequality for separated sets.

**Provenance.** `BerndtssonOrtegaCerda/Complex/LocalApprox.lean` (`norm_sq_mul_exp_le`) and
`BeurlingDensity/LocalEstimates.lean` (both MR1655834), `SamplingMeasures/LocalEstimates.lean`
(MR1676043); same author, Apache-2.0.  Stated once, for every exponent, vector values and every
radius, with explicit constants; the proofs no longer mollify the weight.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace AnalysisToolkit

variable {Ω : Set ℂ} {φ : ℂ → ℝ} {μ : Measure ℂ} {a : ℂ} {R : ℝ} {M : ℝ≥0}

/-! ### Pointwise estimates of `‖f‖ ^ p * exp (-p * φ)` -/

/-- `|x ^ p - y ^ p| ≤ p B ^ (p - 1) |x - y|` on `[0, B]`, `p ≥ 1`. -/
private theorem abs_rpow_sub_rpow_le {x y B p : ℝ} (hp : 1 ≤ p) (hx : x ∈ Icc 0 B)
    (hy : y ∈ Icc 0 B) : |x ^ p - y ^ p| ≤ p * B ^ (p - 1) * |x - y| := by
  have hb : ∀ t ∈ Icc (0 : ℝ) B, ‖p * t ^ (p - 1)‖ ≤ p * B ^ (p - 1) := fun t ht ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith)
  exact (convex_Icc 0 B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt) hb hy hx

/-- `exp` is `exp C`-Lipschitz on `(-∞, C]`. -/
private theorem abs_exp_sub_exp_le {x y C : ℝ} (hx : x ≤ C) (hy : y ≤ C) :
    |Real.exp x - Real.exp y| ≤ Real.exp C * |x - y| := by
  have key : ∀ s t : ℝ, s ≤ C → Real.exp s - Real.exp t ≤ Real.exp C * |s - t| := by
    intro s t hs
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s)) (Real.exp_pos s).le
    rw [← Real.exp_add, add_sub_cancel] at h
    calc Real.exp s - Real.exp t ≤ Real.exp s * (s - t) := by linarith
      _ ≤ Real.exp s * |s - t| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
      _ ≤ Real.exp C * |s - t| :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs) (abs_nonneg _)
  exact abs_sub_le_iff.2 ⟨key x y hx, abs_sub_comm x y ▸ key y x hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {p : ℝ}

private theorem norm_cexp_neg_smul_rpow (g : ℂ → ℂ) (z : ℂ) (p : ℝ) :
    ‖Complex.exp (-g z) • f z‖ ^ p = ‖f z‖ ^ p * Real.exp (-p * (g z).re) := by
  rw [norm_smul, Complex.norm_exp, Complex.neg_re,
    Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul, mul_comm]
  ring_nf

/-- The integral of `‖f e^{-g}‖ ^ p` is at most the weighted integral if `φ ≤ Re g`. -/
private theorem lintegral_cexp_neg_smul_le {g : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hp : 0 ≤ p) (hle : ∀ z ∈ s, φ z ≤ (g z).re) :
    ∫⁻ z in s, ENNReal.ofReal (‖Complex.exp (-g z) • f z‖ ^ p) ≤
      ∫⁻ z in s, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) := by
  refine setLIntegral_mono' hs fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  rw [norm_cexp_neg_smul_rpow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  exact mul_le_mul_of_nonpos_left (hle z hz) (neg_nonpos.2 hp)

private theorem norm_rpow_mul_exp_le_of_approx {g : ℂ → ℂ} {C : ℝ} (hR : 0 < R) (hp : 0 ≤ p)
    (hg : DifferentiableOn ℂ g (ball a R)) (hf : DifferentiableOn ℂ f (ball a R))
    (happ : ∀ z ∈ ball a R, (g z).re - C ≤ φ z ∧ φ z ≤ (g z).re) :
    ENNReal.ofReal (π * R ^ 2 * (‖f a‖ ^ p * Real.exp (-p * φ a))) ≤
      ENNReal.ofReal (Real.exp (p * C)) *
        ∫⁻ z in ball a R, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) := by
  have hF : DifferentiableOn ℂ (fun z ↦ Complex.exp (-g z) • f z) (ball a R) :=
    hg.neg.cexp.smul hf
  have hpt : ‖f a‖ ^ p * Real.exp (-p * φ a) ≤
      Real.exp (p * C) * ‖Complex.exp (-g a) • f a‖ ^ p := by
    rw [norm_cexp_neg_smul_rpow, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
    have := mul_le_mul_of_nonneg_left (happ a (mem_ball_self hR)).1 hp
    linarith
  calc ENNReal.ofReal (π * R ^ 2 * (‖f a‖ ^ p * Real.exp (-p * φ a)))
      ≤ ENNReal.ofReal (Real.exp (p * C) * (π * R ^ 2 * ‖Complex.exp (-g a) • f a‖ ^ p)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_left_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left hpt (by positivity)
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact (ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball hR hF hp).trans
          (lintegral_cexp_neg_smul_le measurableSet_ball hp fun z hz ↦ (happ z hz).2)

/-- A Lipschitz bound of relative size `L` for `a ∈ [0, B]` passes to `a ^ p`, `p ≥ 1`. -/
private theorem abs_rpow_sub_rpow_le_of_abs_sub_le {x y B L d p : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) (h : |x - y| ≤ B * L * d) :
    |x ^ p - y ^ p| ≤ p * B ^ p * L * d := by
  have hp0 : p ≠ 0 := by linarith
  have hB1 : B ^ (p - 1) * B = B ^ p := by
    rcases hB.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow hp0]
    · rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
  refine (abs_rpow_sub_rpow_le hp hx hy).trans ?_
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith)
    (Real.rpow_nonneg hB _))).trans_eq ?_
  rw [← hB1]
  ring

/-- The pointwise bound of `e^{-g} f` on the disc of half radius from the weighted integral, if
`φ ≤ Re g`. -/
private theorem norm_le_of_lintegral_weight_ne_top {g : ℂ → ℂ} (hR : 0 < R) (hp : 0 < p)
    (hg : DifferentiableOn ℂ g (ball a R)) (hf : DifferentiableOn ℂ f (ball a R))
    (hle : ∀ z ∈ ball a R, φ z ≤ (g z).re)
    (hI : ∫⁻ u in ball a R, ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u)) ≠ ∞) {ζ : ℂ}
    (hζ : ζ ∈ closedBall a (R / 2)) :
    ‖Complex.exp (-g ζ) • f ζ‖ ≤ (4 * (∫⁻ u in ball a R,
      ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u))).toReal / (π * R ^ 2)) ^ p⁻¹ := by
  set I := ∫⁻ u in ball a R, ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u)) with hIdef
  set F : ℂ → E := fun u ↦ Complex.exp (-g u) • f u
  have hF : DifferentiableOn ℂ F (ball a R) := hg.neg.cexp.smul hf
  have hball : ball ζ (R / 2) ⊆ ball a R :=
    ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith)
  have h1 := (ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball (half_pos hR)
    (hF.mono hball) hp.le).trans ((lintegral_mono_set hball).trans
      (lintegral_cexp_neg_smul_le measurableSet_ball hp.le hle))
  rw [← hIdef, ENNReal.ofReal_le_iff_le_toReal hI] at h1
  have h3 : ‖F ζ‖ ^ p ≤ 4 * I.toReal / (π * R ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linear_combination 4 * h1
  have h5 := Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.2 hp.le)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h5

/-- `‖f‖ e^{-φ}` is bounded and Lipschitz on the disc of radius `R / 4`, if `φ` is close to the
real part of a holomorphic `g` and `e^{-g} f` is bounded by `B` on the disc of radius `R / 2`. -/
private theorem norm_mul_exp_neg_mem_Icc_and_lipschitz {g : ℂ → ℂ} {B : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball a R)) (hf : DifferentiableOn ℂ f (ball a R))
    (hB : 0 ≤ B) (hFB : ∀ ζ ∈ closedBall a (R / 2), ‖Complex.exp (-g ζ) • f ζ‖ ≤ B)
    (happ : ∀ z ∈ ball a R, (g z).re - M * R ^ 2 ≤ φ z)
    (hlip : LipschitzOnWith (4 * M * R.toNNReal) (fun u ↦ φ u - (g u).re) (ball a R)) {z w : ℂ}
    (hz : z ∈ closedBall a (R / 4)) (hw : w ∈ closedBall a (R / 4)) :
    (‖f z‖ * Real.exp (-φ z) ∈ Icc 0 (B * Real.exp (M * R ^ 2)) ∧
        ‖f w‖ * Real.exp (-φ w) ∈ Icc 0 (B * Real.exp (M * R ^ 2))) ∧
      |‖f z‖ * Real.exp (-φ z) - ‖f w‖ * Real.exp (-φ w)| ≤
        B * Real.exp (M * R ^ 2) * (4 * (1 + M * R ^ 2) / R) * dist z w := by
  set F : ℂ → E := fun u ↦ Complex.exp (-g u) • f u
  set α : ℂ → ℝ := fun u ↦ φ u - (g u).re
  have hF : DifferentiableOn ℂ F (ball a R) := hg.neg.cexp.smul hf
  have h4 : closedBall a (R / 4) ⊆ closedBall a (R / 2) :=
    closedBall_subset_closedBall (by linarith)
  have h2 : closedBall a (R / 2) ⊆ ball a R := closedBall_subset_ball (by linarith)
  have hu : ∀ u, ‖f u‖ * Real.exp (-φ u) = ‖F u‖ * Real.exp (-α u) := fun u ↦ by
    simp only [F, α, norm_smul, Complex.norm_exp, Complex.neg_re]
    rw [mul_right_comm, ← Real.exp_add, mul_comm]
    ring_nf
  have hα : ∀ u ∈ ball a R, -α u ≤ M * R ^ 2 := fun u hu ↦ by
    have := happ u hu
    simp only [α]
    linarith
  have hmem : ∀ u ∈ closedBall a (R / 4),
      ‖f u‖ * Real.exp (-φ u) ∈ Icc 0 (B * Real.exp (M * R ^ 2)) := fun u hu' ↦
    ⟨by positivity, by
      rw [hu]
      exact mul_le_mul (hFB u (h4 hu')) (Real.exp_le_exp.2 (hα u (h2 (h4 hu'))))
        (Real.exp_pos _).le hB⟩
  refine ⟨⟨hmem z hz, hmem w hw⟩, ?_⟩
  have hFlip : ‖F z - F w‖ ≤ B / (R / 2 - R / 4) * dist z w := by
    rw [dist_eq_norm]
    exact norm_sub_le_of_norm_le_closedBall (by linarith) (hF.diffContOnCl_ball h2) hFB hz hw
  have hαlip : |α z - α w| ≤ 4 * M * R * dist z w := by
    have := hlip.dist_le_mul z (h2 (h4 hz)) w (h2 (h4 hw))
    rwa [Real.dist_eq, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal R hR.le,
      NNReal.coe_ofNat] at this
  have hexp : |Real.exp (-α z) - Real.exp (-α w)| ≤
      Real.exp (M * R ^ 2) * (4 * M * R * dist z w) := by
    refine (abs_exp_sub_exp_le (hα z (h2 (h4 hz))) (hα w (h2 (h4 hw)))).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hαlip (Real.exp_pos _).le
  rw [hu, hu, show ‖F z‖ * Real.exp (-α z) - ‖F w‖ * Real.exp (-α w) =
    (‖F z‖ - ‖F w‖) * Real.exp (-α z) + ‖F w‖ * (Real.exp (-α z) - Real.exp (-α w)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (norm_nonneg (F w))]
  refine (add_le_add (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hFlip)
    (Real.exp_le_exp.2 (hα z (h2 (h4 hz)))) (Real.exp_pos _).le (by
      rw [show R / 2 - R / 4 = R / 4 by ring]; positivity))
    (mul_le_mul (hFB w (h4 hw)) hexp (abs_nonneg _) hB)).trans_eq ?_
  field_simp
  ring

namespace IsSubharmonicWeight

/-- **Sub-mean-value inequality** for `‖f‖ ^ p e^{-pφ}`, `p ≥ 0`, when the local logarithmic
potential of the measure is at most `A`. -/
theorem ofReal_norm_rpow_mul_exp_le_setLIntegral_ball_of_potential_le
    (h : IsSubharmonicWeight Ω φ μ) (hR : 0 < R) (hsub : ball a R ⊆ Ω)
    {A : ℝ} (hA : 0 ≤ A)
    (hpot : ∀ z ∈ ball a R,
      ∫⁻ ζ in ball a R, ENNReal.ofReal (Real.log (2 * R / ‖z - ζ‖)) ∂μ ≤ ENNReal.ofReal A)
    (hf : DifferentiableOn ℂ f (ball a R)) (hp : 0 ≤ p) :
    ENNReal.ofReal (π * R ^ 2 * (‖f a‖ ^ p * Real.exp (-p * φ a))) ≤
      ENNReal.ofReal (Real.exp (p * (A / (2 * π)))) *
        ∫⁻ z in ball a R, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) := by
  obtain ⟨g, hg, happ⟩ := h.exists_differentiableOn_re_approx hsub hA hpot
  exact norm_rpow_mul_exp_le_of_approx hR hp hg hf happ

/-- **Sub-mean-value inequality** for `‖f‖ ^ p e^{-pφ}`, `p ≥ 0`, when `Δφ ≤ M` on the disc. -/
theorem ofReal_norm_rpow_mul_exp_le_setLIntegral_ball
    (h : IsSubharmonicWeight Ω φ μ) (hR : 0 < R) (hsub : ball a R ⊆ Ω)
    (hM : μ.restrict (ball a R) ≤ M • volume) (hf : DifferentiableOn ℂ f (ball a R))
    (hp : 0 ≤ p) :
    ENNReal.ofReal (π * R ^ 2 * (‖f a‖ ^ p * Real.exp (-p * φ a))) ≤
      ENNReal.ofReal (Real.exp (p * (M * R ^ 2))) *
        ∫⁻ z in ball a R, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) := by
  obtain ⟨g, hg, happ, -⟩ := h.exists_differentiableOn_re_approx_of_le_smul hsub hM
  exact norm_rpow_mul_exp_le_of_approx hR hp hg hf happ

/-- **Lipschitz estimate** for `‖f‖ ^ p e^{-pφ}`, `p ≥ 1`, when `Δφ ≤ M` on the disc: on the
closed disc of radius `R / 4` the Lipschitz constant is controlled by the weighted integral over
the disc of radius `R`. -/
theorem ofReal_abs_norm_rpow_mul_exp_sub_le_setLIntegral_ball
    (h : IsSubharmonicWeight Ω φ μ) (hR : 0 < R) (hsub : ball a R ⊆ Ω)
    (hM : μ.restrict (ball a R) ≤ M • volume)
    (hf : DifferentiableOn ℂ f (ball a R)) (hp : 1 ≤ p) {z w : ℂ}
    (hz : z ∈ closedBall a (R / 4)) (hw : w ∈ closedBall a (R / 4)) :
    ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
      ENNReal.ofReal (16 * p * (1 + M * R ^ 2) * Real.exp (p * (M * R ^ 2)) / (π * R ^ 3) *
          dist z w) *
        ∫⁻ u in ball a R, ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u)) := by
  set I := ∫⁻ u in ball a R, ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u)) with hIdef
  set K := 16 * p * (1 + M * R ^ 2) * Real.exp (p * (M * R ^ 2)) / (π * R ^ 3)
  have hp0 : 0 < p := by linarith
  have hK : 0 < K := by positivity
  rcases eq_or_ne z w with rfl | hzw
  · simp
  by_cases hI : I = ∞
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hK (dist_pos.2 hzw))).ne']
    exact le_top
  obtain ⟨g, hg, happ, hlip⟩ := h.exists_differentiableOn_re_approx_of_le_smul hsub hM
  set F : ℂ → E := fun u ↦ Complex.exp (-g u) • f u
  set α : ℂ → ℝ := fun u ↦ φ u - (g u).re
  set B := (4 * I.toReal / (π * R ^ 2)) ^ p⁻¹
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hFB : ∀ ζ ∈ closedBall a (R / 2), ‖F ζ‖ ≤ B := fun ζ hζ ↦
    norm_le_of_lintegral_weight_ne_top hR hp0 hg hf (fun u hu ↦ (happ u hu).2) (hIdef ▸ hI) hζ
  -- `u = ‖f‖ e^{-φ}` is bounded and Lipschitz
  set B' := B * Real.exp (M * R ^ 2)
  obtain ⟨hmem, hdiff⟩ := norm_mul_exp_neg_mem_Icc_and_lipschitz (f := f) (φ := φ) hR
    (hg := hg) (hf := hf) (hB := hB) (hFB := hFB) (fun u hu ↦ (happ u hu).1) hlip hz hw
  have hfin : |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
      K * dist z w * I.toReal := by
    have e : ∀ u, ‖f u‖ ^ p * Real.exp (-p * φ u) = (‖f u‖ * Real.exp (-φ u)) ^ p := fun u ↦ by
      rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
      ring_nf
    have hBp : B' ^ p = 4 * I.toReal / (π * R ^ 2) * Real.exp (p * (M * R ^ 2)) := by
      rw [Real.mul_rpow hB (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (M * R ^ 2 : ℝ),
        Real.rpow_inv_rpow (by positivity) hp0.ne']
    rw [e, e]
    refine (abs_rpow_sub_rpow_le_of_abs_sub_le hp (mul_nonneg hB (Real.exp_pos _).le)
      hmem.1 hmem.2 hdiff).trans_eq ?_
    rw [hBp]
    simp only [K]
    field_simp
    ring
  refine (ENNReal.ofReal_le_ofReal hfin).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hK.le dist_nonneg), ENNReal.ofReal_toReal hI]

/-- **Gradient estimate** for `‖f‖ ^ p e^{-pφ}`, `p ≥ 1`, when `Δφ ≤ M` on the disc. Where the
function is not differentiable `fderiv` is `0`. -/
theorem ofReal_norm_fderiv_norm_rpow_mul_exp_le_setLIntegral_ball
    (h : IsSubharmonicWeight Ω φ μ) (hR : 0 < R) (hsub : ball a R ⊆ Ω)
    (hM : μ.restrict (ball a R) ≤ M • volume)
    (hf : DifferentiableOn ℂ f (ball a R)) (hp : 1 ≤ p) :
    ENNReal.ofReal ‖fderiv ℝ (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z)) a‖ ≤
      ENNReal.ofReal (16 * p * (1 + M * R ^ 2) * Real.exp (p * (M * R ^ 2)) / (π * R ^ 3)) *
        ∫⁻ u in ball a R, ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u)) := by
  set I := ∫⁻ u in ball a R, ENNReal.ofReal (‖f u‖ ^ p * Real.exp (-p * φ u)) with hIdef
  set K := 16 * p * (1 + M * R ^ 2) * Real.exp (p * (M * R ^ 2)) / (π * R ^ 3)
  have : 0 < p := by linarith
  have hK : 0 < K := by positivity
  by_cases hI : I = ∞
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  have hlip : LipschitzOnWith (K * I.toReal).toNNReal
      (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z)) (closedBall a (R / 4)) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
    have h1 := h.ofReal_abs_norm_rpow_mul_exp_sub_le_setLIntegral_ball hR hsub hM hf hp hz hw
    rw [← hIdef, ← ENNReal.ofReal_toReal hI,
      ← ENNReal.ofReal_mul (mul_nonneg hK.le dist_nonneg),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hK.le dist_nonneg)
        ENNReal.toReal_nonneg)] at h1
    rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hK.le ENNReal.toReal_nonneg),
      mul_right_comm]
    exact h1
  have h1 := norm_fderiv_le_of_lipschitzOn ℝ (closedBall_mem_nhds a (by positivity)) hlip
  rw [Real.coe_toNNReal _ (mul_nonneg hK.le ENNReal.toReal_nonneg)] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hI]

/-- **Plancherel–Pólya inequality**: the sum of `‖f‖ ^ p e^{-pφ}`, `p ≥ 0`, over a `δ`-separated
set is controlled by the weighted integral over the `δ / 2`-neighbourhood of the set, if
`Δφ ≤ M` on the discs of radius `δ / 2` centred at its points. -/
theorem tsum_ofReal_norm_rpow_mul_exp_le_setLIntegral
    (h : IsSubharmonicWeight Ω φ μ) {Γ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : Γ.Pairwise fun z w ↦ δ ≤ dist z w) (hsub : ∀ γ ∈ Γ, ball γ (δ / 2) ⊆ Ω)
    (hM : ∀ γ ∈ Γ, μ.restrict (ball γ (δ / 2)) ≤ M • volume)
    (hf : ∀ γ ∈ Γ, DifferentiableOn ℂ f (ball γ (δ / 2))) (hp : 0 ≤ p) :
    ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) ≤
      ENNReal.ofReal (4 * Real.exp (p * (M * (δ / 2) ^ 2)) / (π * δ ^ 2)) *
        ∫⁻ z in ⋃ γ ∈ Γ, ball γ (δ / 2), ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) := by
  have hdisj : Γ.PairwiseDisjoint fun γ ↦ ball γ (δ / 2) := fun x hx y hy hxy ↦
    ball_disjoint_ball (by linarith [hsep hx hy hxy])
  have hΓ : Γ.Countable :=
    hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball) fun _ _ ↦
      nonempty_ball.2 (half_pos hδ)
  rw [lintegral_biUnion hΓ (fun _ _ ↦ measurableSet_ball) hdisj,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun γ ↦ ?_
  have h1 := h.ofReal_norm_rpow_mul_exp_le_setLIntegral_ball (half_pos hδ) (hsub γ γ.property)
    (hM γ γ.property) (hf γ γ.property) hp
  have hπ : 0 < π * (δ / 2) ^ 2 := by positivity
  rw [ENNReal.ofReal_mul hπ.le, mul_comm (ENNReal.ofReal (π * (δ / 2) ^ 2))] at h1
  refine ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hπ).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 h1).trans_eq ?_
  rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos hπ]
  congr 2
  ring

end IsSubharmonicWeight

end AnalysisToolkit
