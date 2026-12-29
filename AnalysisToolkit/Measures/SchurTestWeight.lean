/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Schur's test with a weight

Let `k ≥ 0` be a measurable kernel, `1/p + 1/q = 1`, and suppose that there are positive weights
`h₁`, `h₂` with `∫ k(x,y) h₂(y)^q dν(y) ≤ A h₁(x)^q` and `∫ k(x,y) h₁(x)^p dμ(x) ≤ B h₂(y)^p`.
Then `g ↦ ∫ k(·,y) g(y) dν(y)` maps `L^p(ν)` to `L^p(μ)` with norm at most `A^(1/q) B^(1/p)`.
The same holds for a kernel with values in a normed field and functions with values in a normed
space over it, with `‖k‖` in the two conditions.

The case `h₁ = h₂ = 1`, with `1 ≤ p ≤ ∞`, is `TauCeti.eLpNorm_lintegral_mul_le`.

## Main results

* `AnalysisToolkit.lintegral_rpow_lintegral_mul_le_of_weight`: the inequality for the integrals of
  the `p`-th powers.
* `AnalysisToolkit.eLpNorm_lintegral_mul_le_of_weight`: the inequality of the norms.
* `AnalysisToolkit.eLpNorm_integral_smul_le_of_weight`: the same for Bochner integrals.

**Provenance.** The test with one weight and one measure is in MR1405591 (`lemma26`,
`Operators.lean`) and in MR1612330 (`schur_test_weighted`, `Disc/Projection.lean`). New here: two
weights and two measures, a.e. measurable data and values in normed spaces. General reference:
K. Zhu, *Operator Theory in Function Spaces*, 2007.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnalysisToolkit

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {k : X → Y → ℝ≥0∞} {h₁ : X → ℝ≥0∞} {h₂ g : Y → ℝ≥0∞} {p q : ℝ} {A B : ℝ≥0∞}

omit [MeasurableSpace X] in
/-- Hölder's inequality on one row of the kernel. -/
private theorem lintegral_mul_le_row (hpq : p.HolderConjugate q) (x : X)
    (hk : Measurable (k x)) (hh : Measurable h₂) (hg : AEMeasurable g ν)
    (h0 : ∀ᵐ y ∂ν, h₂ y ≠ 0 ∧ h₂ y ≠ ∞) :
    ∫⁻ y, k x y * g y ∂ν ≤ (∫⁻ y, k x y * h₂ y ^ q ∂ν) ^ (1 / q) *
      (∫⁻ y, k x y * (g y / h₂ y) ^ p ∂ν) ^ (1 / p) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hsum : q⁻¹ + p⁻¹ = 1 := by rw [add_comm]; exact hpq.inv_add_inv_eq_one
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
    (f := fun y ↦ k x y ^ q⁻¹ * h₂ y) (g := fun y ↦ k x y ^ p⁻¹ * (g y / h₂ y))
    (by fun_prop) (by fun_prop)
  have e1 (y : Y) : (k x y ^ q⁻¹ * h₂ y) ^ q = k x y * h₂ y ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne']
  have e2 (y : Y) : (k x y ^ p⁻¹ * (g y / h₂ y)) ^ p = k x y * (g y / h₂ y) ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne']
  simp only [Pi.mul_apply, e1, e2] at h
  refine le_of_eq_of_le (lintegral_congr_ae (h0.mono fun y hy ↦ ?_)) h
  dsimp only
  rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.2 hq.le)
    (inv_nonneg.2 hp.le), hsum, ENNReal.rpow_one, ENNReal.mul_div_cancel hy.1 hy.2]

/-- The inequality for measurable data. -/
private theorem lintegral_rpow_le_of_measurable [SFinite μ] [SFinite ν]
    (hpq : p.HolderConjugate q) (hk : Measurable (Function.uncurry k)) (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) (h0 : ∀ᵐ y ∂ν, h₂ y ≠ 0 ∧ h₂ y ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y * h₂ y ^ q ∂ν ≤ A * h₁ x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h₁ x ^ p ∂μ ≤ B * h₂ y ^ p) (hg : AEMeasurable g ν) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p / q) * B * ∫⁻ y, g y ^ p ∂ν := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  set G : Y → ℝ≥0∞ := fun y ↦ (g y / h₂ y) ^ p
  have hG : AEMeasurable G ν := by fun_prop
  have hkx (x : X) : Measurable (k x) := hk.comp measurable_prodMk_left
  have hky (y : Y) : Measurable fun x ↦ k x y := hk.comp measurable_prodMk_right
  have hj : AEMeasurable (Function.uncurry fun x y ↦ h₁ x ^ p * (k x y * G y)) (μ.prod ν) :=
    (hh₁.pow_const p).aemeasurable.comp_fst.mul (hk.aemeasurable.mul hG.comp_snd)
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, k x y * g y ∂ν) ^ p ≤
      A ^ (p / q) * ∫⁻ y, h₁ x ^ p * (k x y * G y) ∂ν := by
    filter_upwards [hA] with x hx
    have h := (lintegral_mul_le_row hpq x (hkx x) hh₂ hg h0).trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow hx (one_div_nonneg.2 hq.le)) _)
    refine (ENNReal.rpow_le_rpow h hp.le).trans_eq ?_
    have e1 : q * (1 / q * p) = p := by field_simp
    have e2 : 1 / q * p = p / q := one_div_mul_eq_div q p
    rw [lintegral_const_mul'' _ (f := fun y ↦ k x y * G y) ((hkx x).aemeasurable.mul hG),
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg (one_div_nonneg.2 hq.le) hp.le),
      ← ENNReal.rpow_mul, e1, e2, mul_assoc]
  refine (lintegral_mono_ae hrow).trans ?_
  rw [lintegral_const_mul'' _ (f := fun x ↦ ∫⁻ y, h₁ x ^ p * (k x y * G y) ∂ν)
    hj.lintegral_prod_right', lintegral_lintegral_swap hj, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul'' _ (hg.pow_const p)]
  refine lintegral_mono_ae ?_
  filter_upwards [hB, h0] with y hy hy0
  have e : ∫⁻ x, h₁ x ^ p * (k x y * G y) ∂μ = (∫⁻ x, k x y * h₁ x ^ p ∂μ) * G y := by
    rw [← lintegral_mul_const _ (f := fun x ↦ k x y * h₁ x ^ p)
      ((hky y).mul (hh₁.pow_const p))]
    exact lintegral_congr fun x ↦ by ring
  rw [e]
  refine (mul_le_mul_left hy _).trans_eq ?_
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_div_cancel hy0.1 hy0.2]

/-- **Schur's test with a weight**: if `∫ k(x,y) h₂(y)^q dν(y) ≤ A h₁(x)^q` for almost every `x`
and `∫ k(x,y) h₁(x)^p dμ(x) ≤ B h₂(y)^p` for almost every `y`, with `p`, `q` conjugate exponents
and `0 < h₂ < ∞` almost everywhere, then
`∫ (∫ k(x,y) g(y) dν(y))^p dμ(x) ≤ A^(p/q) B ∫ g^p dν`. -/
theorem lintegral_rpow_lintegral_mul_le_of_weight [SFinite μ] [SFinite ν]
    (hpq : p.HolderConjugate q) (hk : AEMeasurable (Function.uncurry k) (μ.prod ν))
    (hh₁ : AEMeasurable h₁ μ) (hh₂ : AEMeasurable h₂ ν) (h0 : ∀ᵐ y ∂ν, h₂ y ≠ 0 ∧ h₂ y ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y * h₂ y ^ q ∂ν ≤ A * h₁ x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h₁ x ^ p ∂μ ≤ B * h₂ y ^ p) (hg : AEMeasurable g ν) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p / q) * B * ∫⁻ y, g y ^ p ∂ν := by
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, k x y = hk.mk _ (x, y) := Measure.ae_ae_of_ae_prod hk.ae_eq_mk
  have hcol : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, k x y = hk.mk _ (x, y) := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hk.ae_eq_mk)
  have e : ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ =
      ∫⁻ x, (∫⁻ y, hk.mk _ (x, y) * g y ∂ν) ^ p ∂μ :=
    lintegral_congr_ae (hrow.mono fun x hx ↦ congrArg (· ^ p)
      (lintegral_congr_ae (hx.mono fun y hy ↦ by simp only [hy])))
  rw [e]
  refine lintegral_rpow_le_of_measurable (k := fun x y ↦ hk.mk _ (x, y)) (h₁ := hh₁.mk h₁)
    (h₂ := hh₂.mk h₂) hpq hk.measurable_mk hh₁.measurable_mk hh₂.measurable_mk ?_ ?_ ?_ hg
  · filter_upwards [h0, hh₂.ae_eq_mk] with y hy e
    rwa [← e]
  · filter_upwards [hA, hrow, hh₁.ae_eq_mk] with x hx h1 e1
    rw [← e1]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hx
    filter_upwards [h1, hh₂.ae_eq_mk] with y h2 e2
    rw [h2, e2]
  · filter_upwards [hB, hcol, hh₂.ae_eq_mk] with y hy h1 e1
    rw [← e1]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hy
    filter_upwards [h1, hh₁.ae_eq_mk] with x h2 e2
    rw [h2, e2]

/-- **Schur's test with a weight**, as an `L^p` bound: under the hypotheses of
`lintegral_rpow_lintegral_mul_le_of_weight` with the exponent `p.toReal`,
`‖∫ k(·,y) g(y) dν(y)‖_{L^p(μ)} ≤ A^(1/q) B^(1/p) ‖g‖_{L^p(ν)}`. -/
theorem eLpNorm_lintegral_mul_le_of_weight [SFinite μ] [SFinite ν] {p : ℝ≥0∞}
    (hpq : p.toReal.HolderConjugate q) (hk : AEMeasurable (Function.uncurry k) (μ.prod ν))
    (hh₁ : AEMeasurable h₁ μ) (hh₂ : AEMeasurable h₂ ν) (h0 : ∀ᵐ y ∂ν, h₂ y ≠ 0 ∧ h₂ y ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y * h₂ y ^ q ∂ν ≤ A * h₁ x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h₁ x ^ p.toReal ∂μ ≤ B * h₂ y ^ p.toReal)
    (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * g y ∂ν) p μ ≤
      A ^ q⁻¹ * B ^ p.toReal⁻¹ * eLpNorm g p ν := by
  have hr := hpq.pos
  obtain ⟨hp0, hp⟩ := ENNReal.toReal_pos_iff.1 hr
  have hm : AEMeasurable (fun x ↦ ∫⁻ y, k x y * g y ∂ν) μ :=
    (hk.mul hg.comp_snd).lintegral_prod_right'
  have h := ENNReal.rpow_le_rpow
    (lintegral_rpow_lintegral_mul_le_of_weight hpq hk hh₁ hh₂ h0 hA hB hg)
    (inv_nonneg.2 hr.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp.ne hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp.ne hg.aestronglyMeasurable]
  simp only [eNorm_eq_self, one_div]
  refine h.trans_eq ?_
  have e : p.toReal / q * p.toReal⁻¹ = q⁻¹ := by field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.rpow_mul, e]

/-- **Schur's test with a weight** for Bochner integrals: for a kernel `K` with values in a normed
field and `f` with values in a normed space over it, if `k = ‖K‖` satisfies the two conditions of
`lintegral_rpow_lintegral_mul_le_of_weight` with the exponent `p.toReal`, then
`‖∫ K(·,y) • f(y) dν(y)‖_{L^p(μ)} ≤ A^(1/q) B^(1/p) ‖f‖_{L^p(ν)}`. -/
theorem eLpNorm_integral_smul_le_of_weight [SFinite μ] [SFinite ν] {p : ℝ≥0∞}
    {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {K : X → Y → 𝕜} {f : Y → E} (hpq : p.toReal.HolderConjugate q)
    (hk : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν)) (hh₁ : AEMeasurable h₁ μ)
    (hh₂ : AEMeasurable h₂ ν) (h0 : ∀ᵐ y ∂ν, h₂ y ≠ 0 ∧ h₂ y ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * h₂ y ^ q ∂ν ≤ A * h₁ x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ * h₁ x ^ p.toReal ∂μ ≤ B * h₂ y ^ p.toReal)
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun x ↦ ∫ y, K x y • f y ∂ν) p μ ≤
      A ^ q⁻¹ * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
  have h := eLpNorm_lintegral_mul_le_of_weight (k := fun x y ↦ ‖K x y‖ₑ) (g := fun y ↦ ‖f y‖ₑ)
    hpq hk.eNorm hh₁ hh₂ h0 hA hB hf.eNorm
  rw [eLpNorm_eNorm f hf] at h
  have hT : AEStronglyMeasurable (fun x ↦ ∫ y, K x y • f y ∂ν) μ :=
    (hk.smul hf.comp_snd).integral_prod_right'
  refine (eLpNorm_mono_eNorm hT fun x ↦ ?_).trans h
  rw [eNorm_eq_self]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ eNorm_smul _ _)

end AnalysisToolkit
