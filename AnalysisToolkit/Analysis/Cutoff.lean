/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Weights.AveragingKernel

/-!
# Smooth cut-off functions with bounds of the derivatives

Cut-offs on real inner product spaces whose first and second derivatives are bounded by constants
that depend only on the function `Real.smoothTransition` of Mathlib: they do not depend on the
space, its dimension, the centre or the radii.

## Main results

* `exists_abs_deriv_smoothCutoff_le`: the first two derivatives of `smoothCutoff a b` are bounded
  by `C / (b - a)` and `C / (b - a)²`.
* `exists_contDiff_cutoff_closedBall`: for `0 ≤ r < R` a smooth `χ` with values in `[0, 1]`, equal
  to `1` on the closed ball of radius `r`, supported in that of radius `R`, with
  `‖∇χ‖ ≤ C / (R - r)`, `‖∇²χ‖ ≤ C / (R - r)²` and `‖∇χ‖² ≤ C χ / (R - r)²`.
* `exists_contDiff_cutoff_seq`: in finite dimension, compactly supported cut-offs `χₖ` equal to
  `1` on the ball of radius `k + 1`, with `‖∇χₖ‖ ≤ C / (k + 1)`.

**Provenance.** Cut-offs of this kind are used in the formalizations of MR3459956, MR2538941 and
MR2217685 (among others), each for its own space and with fewer bounds; the proofs here are new.
-/

public section

open Filter Metric Set
open scoped Topology ContDiff

namespace AnalysisToolkit

/-! ### The cut-off on the line -/

private theorem exists_abs_deriv_smoothTransition_le : ∃ M : ℝ, 0 ≤ M ∧
    (∀ t, |deriv Real.smoothTransition t| ≤ M) ∧
    ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ M := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 hsm).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) :=
    (contDiff_infty_iff_deriv.1 hd).2
  have hcs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
    rcases not_and_or.1 ht with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 :=
        (eventually_lt_nhds (not_le.1 h)).mono fun s hs ↦
          Real.smoothTransition.zero_of_nonpos hs.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 :=
        (eventually_gt_nhds (not_le.1 h)).mono fun s hs ↦
          Real.smoothTransition.one_of_one_le hs.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨M₁, h₁⟩ := hd.continuous.bounded_above_of_compact_support hcs
  obtain ⟨M₂, h₂⟩ := hdd.continuous.bounded_above_of_compact_support hcs.deriv
  have hM : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0)
  exact ⟨max M₁ M₂, hM.trans (le_max_left _ _), fun t ↦ (h₁ t).trans (le_max_left _ _),
    fun t ↦ (h₂ t).trans (le_max_right _ _)⟩

private theorem deriv_smoothCutoff (a b : ℝ) :
    deriv (smoothCutoff a b) =
      fun t ↦ -(deriv Real.smoothTransition ((t - a) / (b - a)) / (b - a)) := by
  funext t
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((t - a) / (b - a))).hasDerivAt
  exact ((h.comp t (((hasDerivAt_id t).sub_const a).div_const (b - a))).const_sub 1).deriv.trans
    (by rw [mul_one_div])

private theorem deriv_deriv_smoothCutoff (a b : ℝ) :
    deriv (deriv (smoothCutoff a b)) =
      fun t ↦ -(deriv (deriv Real.smoothTransition) ((t - a) / (b - a)) / (b - a) ^ 2) := by
  rw [deriv_smoothCutoff]
  funext t
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2
  have h := (hd.differentiable (by simp) ((t - a) / (b - a))).hasDerivAt
  exact ((h.comp t (((hasDerivAt_id t).sub_const a).div_const (b - a))).div_const (b - a)).neg
    |>.deriv.trans (by rw [mul_one_div, div_div, ← sq])

/-- The first two derivatives of `smoothCutoff a b` are bounded by `C / (b - a)` and
`C / (b - a)²`, where the constant `C` does not depend on `a`, `b`. -/
theorem exists_abs_deriv_smoothCutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b t : ℝ, a < b →
    |deriv (smoothCutoff a b) t| ≤ C / (b - a) ∧
      |deriv (deriv (smoothCutoff a b)) t| ≤ C / (b - a) ^ 2 := by
  obtain ⟨M, hM, h₁, h₂⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M, hM, fun a b t hab ↦ ?_⟩
  have h : 0 < b - a := sub_pos.2 hab
  rw [deriv_deriv_smoothCutoff, deriv_smoothCutoff]
  simp only [abs_neg, abs_div, abs_pow, abs_of_pos h]
  exact ⟨by gcongr; exact h₁ _, by gcongr; exact h₂ _⟩

private theorem deriv_smoothCutoff_of_gt {a b t : ℝ} (hab : a < b) (ht : b < t) :
    deriv (smoothCutoff a b) t = 0 := by
  have : smoothCutoff a b =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (eventually_gt_nhds ht).mono fun s hs ↦ smoothCutoff_of_ge hab hs.le
  rw [this.deriv_eq, deriv_const]

private theorem deriv_deriv_smoothCutoff_of_gt {a b t : ℝ} (hab : a < b) (ht : b < t) :
    deriv (deriv (smoothCutoff a b)) t = 0 := by
  have : deriv (smoothCutoff a b) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (eventually_gt_nhds ht).mono fun s hs ↦ deriv_smoothCutoff_of_gt hab hs
  rw [this.deriv_eq, deriv_const]

/-! ### Cut-offs of balls -/

/-- **Cut-off between two concentric balls.** There is a constant `C`, which does not depend on the
space, the centre `c` or the radii, such that for `0 ≤ r < R` some smooth function `χ` with values
in `[0, 1]` is `1` on `closedBall c r`, is supported in `closedBall c R`, and satisfies
`‖∇χ‖ ≤ C / (R - r)`, `‖∇²χ‖ ≤ C / (R - r)²` and `‖∇χ‖² ≤ C χ / (R - r)²`. -/
theorem exists_contDiff_cutoff_closedBall : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) {r R : ℝ},
      0 ≤ r → r < R → ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        EqOn χ 1 (closedBall c r) ∧ tsupport χ ⊆ closedBall c R ∧
        ∀ x, ‖fderiv ℝ χ x‖ ≤ C / (R - r) ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C / (R - r) ^ 2 ∧
          ‖fderiv ℝ χ x‖ ^ 2 ≤ C * χ x / (R - r) ^ 2 := by
  obtain ⟨M, hM, hσ⟩ := exists_abs_deriv_smoothCutoff_le
  refine ⟨16 * M + 16 * M ^ 2, by positivity, ?_⟩
  intro E _ _ c r R hr hrR
  have hR : 0 < R := hr.trans_lt hrR
  have hd : 0 < R - r := sub_pos.2 hrR
  have hab : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr two_ne_zero
  have hab' : 0 < R ^ 2 - r ^ 2 := sub_pos.2 hab
  set σ := smoothCutoff (r ^ 2) (R ^ 2) with hσdef
  have hσs : ContDiff ℝ ∞ σ := contDiff_smoothCutoff _ _
  have hσ1 : ContDiff ℝ ∞ (deriv σ) := (contDiff_infty_iff_deriv.1 hσs).2
  set g : E → ℝ := fun x ↦ σ (‖x - c‖ ^ 2)
  have hgs : ContDiff ℝ ∞ g := hσs.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  -- the two derivatives of `g`
  obtain ⟨B, hB, hBn⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ x, B x = innerSL ℝ x) ∧ ‖B‖ ≤ 1 :=
    ⟨innerSL ℝ, fun _ ↦ rfl, norm_innerSL_le ℝ⟩
  set L : E → E →L[ℝ] ℝ := fun x ↦ (2 : ℝ) • B (x - c) with hL
  have hLd : ∀ x, HasFDerivAt L ((2 : ℝ) • B) x := fun x ↦
    (B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)
  have hn : ∀ x, HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) (L x) x := fun x ↦ by
    have h := ((hasFDerivAt_id x).sub_const c).norm_sq
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hL, hB, two_smul]
  have hg1 : ∀ x, HasFDerivAt g (deriv σ (‖x - c‖ ^ 2) • L x) x := fun x ↦
    ((hσs.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hn x)
  have hg2 : ∀ x, HasFDerivAt (fun y ↦ deriv σ (‖y - c‖ ^ 2) • L y)
      (deriv σ (‖x - c‖ ^ 2) • ((2 : ℝ) • B) +
        (deriv (deriv σ) (‖x - c‖ ^ 2) • L x).smulRight (L x)) x := fun x ↦
    (((hσ1.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hn x)).smul (hLd x)
  have hLn : ∀ x, ‖L x‖ = 2 * ‖x - c‖ := fun x ↦ by
    simp only [hL, hB, norm_smul, Real.norm_ofNat, innerSL_apply_norm]
  have hLL : ‖(2 : ℝ) • B‖ ≤ 2 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_ofNat]
    linarith
  -- bounds of the two derivatives of `g`
  have hbound : ∀ x, ‖deriv σ (‖x - c‖ ^ 2) • L x‖ ≤ 2 * M / (R - r) ∧
      ‖deriv σ (‖x - c‖ ^ 2) • ((2 : ℝ) • B) +
        (deriv (deriv σ) (‖x - c‖ ^ 2) • L x).smulRight (L x)‖ ≤ 6 * M / (R - r) ^ 2 := by
    intro x
    rcases lt_or_ge R ‖x - c‖ with h | h
    · have h' : R ^ 2 < ‖x - c‖ ^ 2 := pow_lt_pow_left₀ h hR.le two_ne_zero
      rw [hσdef, deriv_smoothCutoff_of_gt hab h', deriv_deriv_smoothCutoff_of_gt hab h']
      refine ⟨?_, (ContinuousLinearMap.opNorm_add_le _ _).trans
        ((add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) le_rfl).trans ?_)⟩
      · rw [norm_smul, norm_zero, zero_mul]
        exact div_nonneg (by positivity) hd.le
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul (0 : ℝ) (L x), norm_zero, zero_mul,
          zero_mul, zero_mul, add_zero]
        exact div_nonneg (by positivity) (sq_nonneg _)
    · obtain ⟨h1, h2⟩ := hσ _ _ (‖x - c‖ ^ 2) hab
      rw [← hσdef, ← Real.norm_eq_abs] at h1 h2
      have hsq : (R - r) ^ 2 ≤ R ^ 2 - r ^ 2 := by nlinarith
      have hmul : R * (R - r) ≤ R ^ 2 - r ^ 2 := by nlinarith
      constructor
      · calc ‖deriv σ (‖x - c‖ ^ 2) • L x‖ ≤ M / (R ^ 2 - r ^ 2) * (2 * R) := by
              rw [norm_smul, hLn]
              gcongr
          _ ≤ 2 * M / (R - r) := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hab' hd]
              nlinarith [mul_le_mul_of_nonneg_left hmul hM]
      · have h3 : ‖deriv σ (‖x - c‖ ^ 2) • ((2 : ℝ) • B)‖ ≤
            2 * M / (R - r) ^ 2 := by
          calc _ ≤ M / (R ^ 2 - r ^ 2) * 2 := by
                refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
                gcongr
            _ ≤ M / (R - r) ^ 2 * 2 := by gcongr
            _ = 2 * M / (R - r) ^ 2 := by ring
        have h4 : ‖(deriv (deriv σ) (‖x - c‖ ^ 2) • L x).smulRight (L x)‖ ≤
            4 * M / (R - r) ^ 2 := by
          calc _ ≤ M / (R ^ 2 - r ^ 2) ^ 2 * (2 * R) * (2 * R) := by
                rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, hLn]
                gcongr
            _ ≤ 4 * M / (R - r) ^ 2 := by
                rw [mul_assoc, div_mul_eq_mul_div,
                  div_le_div_iff₀ (pow_pos hab' 2) (pow_pos hd 2)]
                have := pow_le_pow_left₀ (mul_pos hR hd).le hmul 2
                nlinarith [mul_le_mul_of_nonneg_left this hM]
        refine (ContinuousLinearMap.opNorm_add_le _ _).trans ((add_le_add h3 h4).trans_eq ?_)
        ring
  -- the cut-off is the square of `g`
  have h01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x ↦ smoothCutoff_mem_Icc _ _ _
  have hχ1 : ∀ x, HasFDerivAt (fun y ↦ g y * g y)
      ((2 * g x) • (deriv σ (‖x - c‖ ^ 2) • L x)) x := fun x ↦ by
    have h := (hg1 x).mul (hg1 x)
    rwa [← add_smul, ← two_mul] at h
  have hD : fderiv ℝ (fun y ↦ g y * g y) =
      fun x ↦ (2 * g x) • (deriv σ (‖x - c‖ ^ 2) • L x) :=
    funext fun x ↦ (hχ1 x).fderiv
  refine ⟨fun y ↦ g y * g y, hgs.mul hgs, fun x ↦ ?_, fun x hx ↦ ?_, ?_, fun x ↦ ?_⟩
  · exact ⟨mul_nonneg (h01 x).1 (h01 x).1, by nlinarith [(h01 x).1, (h01 x).2]⟩
  · rw [mem_closedBall, dist_eq_norm] at hx
    have : g x = 1 := smoothCutoff_of_le hab (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    simp [this]
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra! h
    have : g x = 0 := smoothCutoff_of_ge hab (pow_le_pow_left₀ hR.le h.le 2)
    exact hx (by simp [this])
  obtain ⟨hb1, hb2⟩ := hbound x
  have hg0 := (h01 x).1
  have h2g : ‖2 * g x‖ = 2 * g x := by rw [Real.norm_of_nonneg (by positivity)]
  have hMM : 0 ≤ M ^ 2 := sq_nonneg M
  have hn1 : ‖fderiv ℝ (fun y ↦ g y * g y) x‖ ≤ 2 * g x * (2 * M / (R - r)) := by
    rw [hD]
    simp only [norm_smul _ (_ • L x), h2g]
    exact mul_le_mul_of_nonneg_left hb1 (by positivity)
  obtain ⟨d, hdd⟩ : ∃ d, d = R - r := ⟨_, rfl⟩
  rw [← hdd] at hb1 hb2 hn1 ⊢
  have hd0 : 0 < d := hdd ▸ hd
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ 2 * 1 * (2 * M / d) := hn1.trans (by gcongr; exact (h01 x).2)
      _ = 4 * M / d := by ring
      _ ≤ (16 * M + 16 * M ^ 2) / d := by gcongr ?_ / _; linarith
  · have h : HasFDerivAt (fun y ↦ (2 * g y) • (deriv σ (‖y - c‖ ^ 2) • L y)) _ x :=
      ((hg1 x).const_mul 2).smul (hg2 x)
    rw [hD, h.fderiv]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans
      ((add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) le_rfl).trans ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul (2 : ℝ) (_ • L x), h2g,
      Real.norm_ofNat]
    calc _ ≤ 2 * 1 * (6 * M / d ^ 2) + 2 * (2 * M / d) * (2 * M / d) := by
          gcongr
          exact (h01 x).2
      _ = (12 * M + 8 * M ^ 2) / d ^ 2 := by ring
      _ ≤ (16 * M + 16 * M ^ 2) / d ^ 2 := by gcongr ?_ / _; linarith
  · calc _ ≤ (2 * g x * (2 * M / d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      _ = 16 * M ^ 2 * (g x * g x) / d ^ 2 := by ring
      _ ≤ (16 * M + 16 * M ^ 2) * (g x * g x) / d ^ 2 := by
          gcongr
          linarith

/-- **Exhausting sequence of cut-offs.** There is a constant `C`, which does not depend on the
space, such that on every finite-dimensional real inner product space there are smooth compactly
supported functions `χ k` with values in `[0, 1]`, equal to `1` on the closed ball of radius
`k + 1`, with `‖∇χₖ‖ ≤ C / (k + 1)`, `‖∇²χₖ‖ ≤ C / (k + 1)²` and
`‖∇χₖ‖² ≤ C χₖ / (k + 1)²`. -/
theorem exists_contDiff_cutoff_seq : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      ∃ χ : ℕ → E → ℝ, (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k, HasCompactSupport (χ k)) ∧
        (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, EqOn (χ k) 1 (closedBall 0 (k + 1))) ∧
        ∀ (k : ℕ) x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1) ∧
          ‖fderiv ℝ (fderiv ℝ (χ k)) x‖ ≤ C / (k + 1) ^ 2 ∧
          ‖fderiv ℝ (χ k) x‖ ^ 2 ≤ C * χ k x / (k + 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_contDiff_cutoff_closedBall
  refine ⟨C, hC, ?_⟩
  intro E _ _ _
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k ↦ by positivity
  choose χ hs h01 h1 hsupp hb using fun k : ℕ ↦
    h (0 : E) (r := k + 1) (R := 2 * (k + 1)) (hk k).le (by linarith [hk k])
  have he : ∀ k : ℕ, (2 * ((k : ℝ) + 1) - (k + 1)) = k + 1 := fun k ↦ by ring
  simp only [he] at hb
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ⟨χ, hs, fun k ↦ .of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans (hsupp k)), h01, h1, hb⟩

end AnalysisToolkit
