/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Pointwise
public import AnalysisToolkit.Disc.Bergman.Weight

/-!
# Elementary properties of the Bergman spaces of the disc

## Main results

* the norm is homogeneous, and `MemBergman p α` is closed under sums, differences and multiples;
* `bergmanNorm_add_le` (`1 ≤ p`), `bergmanNorm_mul_le` and `MemBergman.mul` (by a function of
  `H^∞`);
* the spaces decrease with `p` and increase with `α > -1`;
* for `α > -1` and `p ≠ 0`, only the zero function has norm `0`;
* bounded holomorphic functions, in particular constants and polynomials, belong to every `A^p_α`;
* a function of `A^p_α` is in `L^p(dA_α)`, and integrable if `p ≥ 1`.

**Provenance.** Written for this library.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace AnalysisToolkit

variable {α β : ℝ} {p q : ℝ≥0∞} {f g : ℂ → ℂ}

/-! ## The linear structure -/

/-- The Bergman norms are homogeneous: `‖c f‖_{p,α} = |c| ‖f‖_{p,α}`. -/
theorem bergmanNorm_const_mul (c : ℂ) (f : ℂ → ℂ) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α (fun z ↦ c * f z) = ‖c‖ₑ * bergmanNorm p α f :=
  eLpNorm_const_smul c f p (bergmanMeasure α)

/-- `‖-f‖_{p,α} = ‖f‖_{p,α}`. -/
@[simp]
theorem bergmanNorm_neg (f : ℂ → ℂ) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α (fun z ↦ -f z) = bergmanNorm p α f :=
  eLpNorm_neg f p (bergmanMeasure α)

/-- The triangle inequality for the Bergman norm, `1 ≤ p ≤ ∞`. -/
theorem bergmanNorm_add_le (hp : 1 ≤ p) (f g : ℂ → ℂ) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f z + g z) ≤ bergmanNorm p α f + bergmanNorm p α g :=
  eLpNorm_add_le hp

/-- The quasi-triangle inequality for the Bergman norm, for every `p`. -/
theorem bergmanNorm_add_le_LpAddConst (p : ℝ≥0∞) (f g : ℂ → ℂ) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f z + g z) ≤
      ENNReal.LpAddConst p * (bergmanNorm p α f + bergmanNorm p α g) :=
  eLpNorm_add_le' p

/-- The Bergman spaces are closed under multiplication by constants. -/
theorem MemBergman.const_mul (hf : MemBergman p α f) (c : ℂ) :
    MemBergman p α fun z ↦ c * f z :=
  ⟨hf.differentiableOn.const_mul c, by
    rw [bergmanNorm_const_mul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.bergmanNorm_lt_top⟩

/-- The Bergman spaces are closed under negation. -/
theorem MemBergman.neg (hf : MemBergman p α f) : MemBergman p α fun z ↦ -f z :=
  ⟨hf.differentiableOn.neg, by
    rw [bergmanNorm_neg]
    exact hf.bergmanNorm_lt_top⟩

/-- The Bergman spaces are closed under sums. -/
theorem MemBergman.add (hf : MemBergman p α f) (hg : MemBergman p α g) :
    MemBergman p α fun z ↦ f z + g z :=
  ⟨hf.differentiableOn.add hg.differentiableOn, (bergmanNorm_add_le_LpAddConst p f g α).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.2 ⟨hf.bergmanNorm_lt_top, hg.bergmanNorm_lt_top⟩))⟩

/-- The Bergman spaces are closed under differences. -/
theorem MemBergman.sub (hf : MemBergman p α f) (hg : MemBergman p α g) :
    MemBergman p α fun z ↦ f z - g z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `MemBergman` depends only on the values in the disc. -/
theorem MemBergman.congr (hf : MemBergman p α f) (h : EqOn f g (ball 0 1)) : MemBergman p α g :=
  ⟨hf.differentiableOn.congr fun _ hz ↦ (h hz).symm,
    bergmanNorm_congr h p α ▸ hf.bergmanNorm_lt_top⟩

/-! ## Products -/

/-- `‖f g‖_{p,α} ≤ ‖g‖_{∞,α} ‖f‖_{p,α}` for `g` continuous in the disc. -/
theorem bergmanNorm_mul_le (hg : ContinuousOn g (ball 0 1)) (f : ℂ → ℂ) (p : ℝ≥0∞) (α : ℝ) :
    bergmanNorm p α (fun z ↦ f z * g z) ≤ bergmanNorm ∞ α g * bergmanNorm p α f := by
  refine le_trans (le_of_eq ?_) (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (p := p) (f := f)
    (aestronglyMeasurable_bergmanMeasure α hg))
  simp only [bergmanNorm]
  congr 1
  funext t
  simp [mul_comm]

/-- The product of a function of `A^p_α` and a function of `H^∞` belongs to `A^p_α`. -/
theorem MemBergman.mul (hf : MemBergman p α f) (hg : MemHardy ∞ g) :
    MemBergman p α fun z ↦ f z * g z := by
  refine ⟨hf.differentiableOn.mul hg.differentiableOn, ?_⟩
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  have hgc := hg.differentiableOn.continuousOn
  refine (bergmanNorm_mul_le hgc f p α).trans_lt (ENNReal.mul_lt_top ?_ hf.bergmanNorm_lt_top)
  rw [bergmanNorm_top hα hgc, ← hardyNorm_top hgc]
  exact hg.hardyNorm_lt_top

/-! ## Inclusions -/

/-- The Bergman norms increase with `p`. -/
theorem bergmanNorm_mono_exponent (hpq : p ≤ q) (f : ℂ → ℂ) (α : ℝ) :
    bergmanNorm p α f ≤ bergmanNorm q α f := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  · have := isProbabilityMeasure_bergmanMeasure hα
    exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- `A^q_α ⊆ A^p_α` for `p ≤ q`. -/
theorem MemBergman.mono_exponent (hf : MemBergman q α f) (hpq : p ≤ q) : MemBergman p α f :=
  ⟨hf.differentiableOn, (bergmanNorm_mono_exponent hpq f α).trans_lt hf.bergmanNorm_lt_top⟩

/-- `A^p_α ⊆ A^p_β` for `-1 < α ≤ β`. -/
theorem MemBergman.mono_weight (hf : MemBergman p α f) (hα : -1 < α) (hαβ : α ≤ β) :
    MemBergman p β f :=
  ⟨hf.differentiableOn, (antitoneOn_bergmanNorm hf.differentiableOn p hα (hα.trans_le hαβ)
    hαβ).trans_lt hf.bergmanNorm_lt_top⟩

/-! ## The zero function, bounded functions, integrability -/

/-- For `α > -1` and `p ≠ 0`, the norm of a holomorphic function is `0` only if the function
vanishes in the disc. -/
theorem bergmanNorm_eq_zero_iff (hα : -1 < α) (hp0 : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) : bergmanNorm p α f = 0 ↔ EqOn f 0 (ball 0 1) := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using
      eNorm_apply_le_mul_bergmanNorm hα hp0 hf (mem_ball_zero_iff.1 hz)
  · rw [bergmanNorm_congr h]
    exact eLpNorm_zero

/-- A holomorphic function bounded in the disc belongs to every Bergman space. -/
theorem memBergman_of_norm_le (hf : DifferentiableOn ℂ f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) (α : ℝ) : MemBergman p α f :=
  ⟨hf, (MemLp.of_bound (aestronglyMeasurable_bergmanMeasure α hf.continuousOn) M
    ((ae_mem_ball_bergmanMeasure α).mono hM)).eLpNorm_lt_top⟩

/-- The polynomials belong to every Bergman space. -/
theorem memBergman_polynomial (P : Polynomial ℂ) (p : ℝ≥0∞) (α : ℝ) :
    MemBergman p α fun z ↦ P.eval z := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  exact memBergman_of_norm_le P.differentiable.differentiableOn
    (fun z hz ↦ hM z (ball_subset_closedBall hz)) p α

/-- The constants belong to every Bergman space. -/
theorem memBergman_const (c : ℂ) (p : ℝ≥0∞) (α : ℝ) : MemBergman p α fun _ ↦ c := by
  simpa using memBergman_polynomial (Polynomial.C c) p α

/-- A function of `A^p_α` is in `L^p` for `bergmanMeasure α`. -/
theorem MemBergman.memLp (hf : MemBergman p α f) : MemLp f p (bergmanMeasure α) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.2 ⟨aestronglyMeasurable_bergmanMeasure α
      hf.differentiableOn.continuousOn, measure_lt_top _ _⟩
  · exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 hf.bergmanNorm_lt_top

/-- A function of `A^p_α`, `p ≥ 1`, is integrable for `bergmanMeasure α`. -/
theorem MemBergman.integrable (hf : MemBergman p α f) (hp : 1 ≤ p) :
    Integrable f (bergmanMeasure α) :=
  hf.memLp.integrable hp

end AnalysisToolkit
