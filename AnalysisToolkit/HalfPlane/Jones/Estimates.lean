/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.Jones.Kernel
public import AnalysisToolkit.Measures.LayerCakeExp
public import AnalysisToolkit.Sequences.CarlesonLine

/-!
# Bounds of P. Jones's solution of `∂̄u = θρ` in the half-plane

Let `h > 0` and let `ρ` be a finite measure carried by `{h ≤ Im w}`, and `‖θ‖ ≤ 1`.

## Main results

* `norm_jonesDbarSol_le_of_isCarlesonWith`: if `ρ (D(x, r)) ≤ K r` for `x ∈ ℝ` and `r ≥ h`, then
  `‖u z‖ ≤ (3/π) e^{6K}` on the strip `0 ≤ Im z ≤ h/5`.  The bound does not depend on `h`.
* `norm_jonesDbarSol_le_div_norm_sq`: decay, `‖u z‖ ≤ (8R/π) e^{ρ(ℂ)/(2h)} ρ(ℂ) / ‖z‖²` for
  `0 ≤ Im z`, `‖z‖ ≥ 2R`, if `ρ` is carried by `{‖w‖ ≤ R}`.
* `norm_jonesDbarKernel_le_div`: `‖K(z, ζ)‖ ≤ (2/π) e^{ρ(ℂ)/(2h)} / ‖z - ζ‖` in the closed upper
  half-plane, with no Carleson condition.
* `IsCarlesonWith.lintegral_poisson_le_three_mul_of_le`: Poisson integrals at heights `t ≥ h` of a
  measure which is Carleson at the scales `r ≥ h`.

**Provenance.** `OrtegaCerdaSeip/Jones/{Basic, Estimates}.lean` of MR2500512 (same author,
Apache-2.0).  Changes: support in `{h ≤ Im w}` and strip `Im z ≤ h/5` for every `h > 0` (the source
has `h = 10`); the constant `e^{12K}` of the source is improved to `e^{6K}`; the decay has explicit
constants.
-/

public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

namespace AnalysisToolkit

/-- **Poisson bound above height `h`.**  If `ν (D(x, r)) ≤ K r` for `x ∈ ℝ` and `r ≥ h > 0`, then
`∫ t/(|w - s|² + t²) dν w ≤ 3K` for `s ∈ ℝ` and `t ≥ h`. -/
theorem IsCarlesonWith.lintegral_poisson_le_three_mul_of_le {ν : Measure ℂ} {K : ℝ≥0} {h : ℝ}
    (hC : IsCarlesonWith (range ofReal) h ν K) (hh : 0 < h) (s : ℝ) {t : ℝ} (ht : h ≤ t) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ 3 * K := by
  set f : ℂ → ℂ := fun w ↦ ((h⁻¹ : ℝ) : ℂ) * w
  have hf : Measurable f := by fun_prop
  set ν' := ENNReal.ofReal h⁻¹ • ν.map f
  have hC' : IsCarlesonWith (range ofReal) 1 ν' K := by
    rintro _ ⟨x, rfl⟩ r hr0 hr1
    have hsub : f ⁻¹' ball (x : ℂ) r ⊆ ball ((h * x : ℝ) : ℂ) (h * r) := by
      intro w hw
      rw [mem_preimage, mem_ball, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm]
      have : w - ((h * x : ℝ) : ℂ) = (h : ℂ) * (f w - x) := by
        have : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
        simp only [f]
        push_cast
        field_simp
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      exact mul_lt_mul_of_pos_left hw hh
    have h1 := hC _ (mem_range_self (h * x)) (h * r) (mul_pos hh hr0)
      (le_mul_of_one_le_right hh.le hr1)
    rw [smul_apply, Measure.map_apply hf measurableSet_ball, smul_eq_mul]
    refine (mul_le_mul_right ((measure_mono hsub).trans h1) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hh.le, ENNReal.ofReal_inv_of_pos hh, mul_left_comm, ← mul_assoc,
      ← mul_assoc, mul_assoc (K : ℝ≥0∞), ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top, mul_one]
  have key := hC'.lintegral_poisson_le_three_mul (s / h) (t := t / h) ((one_le_div hh).2 ht)
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) hf, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key
  refine le_of_eq_of_le (lintegral_congr fun w ↦ ?_) key
  have hfw : f w - ((s / h : ℝ) : ℂ) = ((h⁻¹ : ℝ) : ℂ) * (w - s) := by
    simp only [f]; push_cast; ring
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hh.le), hfw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  congr 1
  field_simp

/-! ## The modulus of the exponential factor -/

/-- The weight `(Im z + Im w)/|z - w̄|²`, the real part of `i/(z - w̄)`. -/
private def weight (z w : ℂ) : ℝ := (z.im + w.im) / ‖z - conj w‖ ^ 2

/-- `P(z, t) = ∫_{Im w ≤ t} weight z w dρ w`. -/
private def pot (ρ : Measure ℂ) (z : ℂ) (t : ℝ) : ℝ := ∫ w in {w : ℂ | w.im ≤ t}, weight z w ∂ρ

private theorem add_im_le_norm (z w : ℂ) : z.im + w.im ≤ ‖z - conj w‖ := by
  simpa using Complex.im_le_norm (z - conj w)

private theorem measurableSet_im_le (t : ℝ) : MeasurableSet {w : ℂ | w.im ≤ t} :=
  measurableSet_le Complex.measurable_im measurable_const

private theorem measurable_weight (z : ℂ) : Measurable (weight z) := by
  unfold weight; fun_prop

private theorem weight_nonneg {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) : 0 ≤ weight z w :=
  div_nonneg (add_nonneg hz hw) (sq_nonneg _)

private theorem norm_weight_le {z w : ℂ} {c : ℝ} (hc : 0 < c) (h : c ≤ z.im + w.im) :
    ‖weight z w‖ ≤ 1 / c := by
  have hpos : 0 < z.im + w.im := hc.trans_le h
  have hn := add_im_le_norm z w
  have h1 : weight z w ≤ 1 / (z.im + w.im) := by
    rw [weight, div_le_div_iff₀ (pow_pos (hpos.trans_le hn) 2) hpos]
    nlinarith
  rw [Real.norm_of_nonneg (show 0 ≤ weight z w from div_nonneg hpos.le (sq_nonneg _))]
  exact h1.trans (one_div_le_one_div_of_le hc h)

private theorem weight_le_poisson {ζ w : ℂ} (hw : 0 ≤ w.im) (hwζ : w.im ≤ ζ.im)
    (hζ : 0 < ζ.im) : weight ζ w ≤ 2 * (ζ.im / (‖w - (ζ.re : ℂ)‖ ^ 2 + ζ.im ^ 2)) := by
  have h1 : ‖ζ - conj w‖ ^ 2 = (w.re - ζ.re) ^ 2 + (ζ.im + w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖w - (ζ.re : ℂ)‖ ^ 2 = (w.re - ζ.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hp1 : 0 < (w.re - ζ.re) ^ 2 + (ζ.im + w.im) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (by linarith) 2)
  have hp2 : 0 < (w.re - ζ.re) ^ 2 + w.im ^ 2 + ζ.im ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (pow_pos hζ 2)
  rw [weight, h1, h2, mul_div_assoc', div_le_div_iff₀ hp1 hp2]
  nlinarith [mul_nonneg (sq_nonneg (w.re - ζ.re)) (sub_nonneg.2 hwζ),
    mul_nonneg (mul_nonneg hζ.le hw) (add_nonneg hζ.le hw),
    mul_nonneg hw (mul_nonneg hw (sub_nonneg.2 hwζ))]

section Measure

variable {ρ : Measure ℂ} {h : ℝ}

private theorem ae_restrict_im_le (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) (t : ℝ) :
    ∀ᵐ w ∂ρ.restrict {w : ℂ | w.im ≤ t}, h ≤ w.im ∧ w.im ≤ t := by
  filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem (measurableSet_im_le t)] with w hw hwt
  exact ⟨hw, hwt⟩

private theorem integrable_weight {μ : Measure ℂ} [IsFiniteMeasure μ] {z : ℂ} {c : ℝ}
    (hc : 0 < c) (hμ : ∀ᵐ w ∂μ, c ≤ z.im + w.im) : Integrable (weight z) μ :=
  Integrable.of_bound (measurable_weight z).aestronglyMeasurable (1 / c)
    (hμ.mono fun _ hw ↦ norm_weight_le hc hw)

private theorem pot_nonneg (hh : 0 ≤ h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im)
    (t : ℝ) : 0 ≤ pot ρ z t :=
  integral_nonneg_of_ae <| (ae_restrict_of_ae hρ).mono fun _ hw ↦
    weight_nonneg hz (hh.trans hw)

private theorem re_exponent [IsFiniteMeasure ρ] (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    {z ζ : ℂ} (hz : 0 ≤ z.im) (hζ : 0 ≤ ζ.im) :
    (jonesDbarExponent ρ z ζ).re = pot ρ ζ ζ.im - pot ρ z ζ.im := by
  set S := {w : ℂ | w.im ≤ ζ.im}
  have hb {a : ℂ} (ha : 0 ≤ a.im) : ∀ᵐ w ∂ρ.restrict S, h ≤ a.im + w.im :=
    (ae_restrict_im_le hρ ζ.im).mono fun w hw ↦ by linarith [hw.1]
  have hint {a : ℂ} (ha : 0 ≤ a.im) : Integrable (fun w ↦ I / (a - conj w)) (ρ.restrict S) := by
    refine Integrable.of_bound (by fun_prop : Measurable fun w : ℂ ↦
      I / (a - conj w)).aestronglyMeasurable (1 / h) ((hb ha).mono fun w hw ↦ ?_)
    rw [norm_div, Complex.norm_I]
    exact one_div_le_one_div_of_le hh (hw.trans (add_im_le_norm a w))
  have hre := integral_re ((hint hζ).sub (hint hz))
  simp only [RCLike.re_to_complex, Pi.sub_apply] at hre
  rw [jonesDbarExponent, ← hre, pot, pot,
    ← integral_sub (integrable_weight hh (hb hζ)) (integrable_weight hh (hb hz))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [weight, Complex.div_re, Complex.normSq_eq_norm_sq]

private theorem norm_kernel_eq [IsFiniteMeasure ρ] (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    {z ζ : ℂ} (hz : 0 ≤ z.im) (hζ : 0 ≤ ζ.im) :
    ‖jonesDbarKernel ρ z ζ‖ = 2 / Real.pi * (ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖)) *
      Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im) := by
  rw [jonesDbarKernel, norm_mul, norm_mul, Complex.norm_exp, re_exponent hh hρ hz hζ, norm_div,
    norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
    Real.norm_of_nonneg hζ, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

/-- Crude bound, with no Carleson condition: `P(ζ, Im ζ) ≤ ρ(ℂ)/(2h)`. -/
private theorem pot_self_le_mass [IsFiniteMeasure ρ] (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    (ζ : ℂ) : pot ρ ζ ζ.im ≤ ρ.real univ / (2 * h) := by
  have hb : ∀ᵐ w ∂ρ.restrict {w : ℂ | w.im ≤ ζ.im}, ‖weight ζ w‖ ≤ 1 / (2 * h) :=
    (ae_restrict_im_le hρ ζ.im).mono fun w hw ↦
      norm_weight_le (by positivity) (by linarith [hw.1, hw.2])
  calc pot ρ ζ ζ.im ≤ ‖pot ρ ζ ζ.im‖ := Real.le_norm_self _
    _ ≤ 1 / (2 * h) * (ρ.restrict {w : ℂ | w.im ≤ ζ.im}).real univ :=
        norm_integral_le_of_norm_le_const hb
    _ ≤ 1 / (2 * h) * ρ.real univ := by
        gcongr
        exact ENNReal.toReal_mono (measure_ne_top ρ univ) (Measure.restrict_le_self _)
    _ = ρ.real univ / (2 * h) := by ring

/-- **Carleson bound** for the positive part of the exponent: `P(ζ, Im ζ) ≤ 6K`. -/
private theorem pot_self_le (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {K : ℝ≥0}
    (hC : IsCarlesonWith (range ofReal) h ρ K) (ζ : ℂ) : pot ρ ζ ζ.im ≤ 6 * K := by
  by_cases ht : ζ.im < h
  · have h0 : ρ.restrict {w : ℂ | w.im ≤ ζ.im} = 0 := by
      rw [Measure.restrict_eq_zero]
      exact measure_mono_null (fun w (hw : w.im ≤ ζ.im) ↦ not_le.2 (hw.trans_lt ht))
        (ae_iff.1 hρ)
    rw [pot, h0, integral_zero_measure]
    positivity
  replace ht := not_lt.1 ht
  have hζ : 0 < ζ.im := hh.trans_le ht
  have hae := ae_restrict_im_le hρ ζ.im
  have hnn : ∀ᵐ w ∂ρ.restrict {w : ℂ | w.im ≤ ζ.im}, 0 ≤ weight ζ w :=
    hae.mono fun w hw ↦ weight_nonneg hζ.le (hh.le.trans hw.1)
  rw [pot, integral_eq_lintegral_of_nonneg_ae hnn (measurable_weight ζ).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ w in {w : ℂ | w.im ≤ ζ.im}, ENNReal.ofReal (weight ζ w) ∂ρ
      ≤ ∫⁻ w in {w : ℂ | w.im ≤ ζ.im}, ENNReal.ofReal 2 *
          ENNReal.ofReal (ζ.im / (‖w - (ζ.re : ℂ)‖ ^ 2 + ζ.im ^ 2)) ∂ρ := by
        refine lintegral_mono_ae (hae.mono fun w hw ↦ ?_)
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (weight_le_poisson (hh.le.trans hw.1) hw.2 hζ)
    _ ≤ ∫⁻ w, ENNReal.ofReal 2 *
          ENNReal.ofReal (ζ.im / (‖w - (ζ.re : ℂ)‖ ^ 2 + ζ.im ^ 2)) ∂ρ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (ζ.im / (‖w - (ζ.re : ℂ)‖ ^ 2 + ζ.im ^ 2)) ∂ρ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 * (3 * K) := by
        gcongr; exact hC.lintegral_poisson_le_three_mul_of_le hh ζ.re ht
    _ = ENNReal.ofReal (6 * K) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal,
          show ENNReal.ofReal 6 = 2 * 3 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num,
          mul_assoc]

/-! ## Bounds of the kernel and of the solution -/

/-- Geometry of the strip: for `0 ≤ Im z ≤ h/5` and `Im ζ ≥ h` one has `|z - ζ| ≥ (2/3)|z - ζ̄|`,
hence `Im ζ / (|z - ζ| |z - ζ̄|) ≤ (3/2) (Im z + Im ζ)/|z - ζ̄|²`. -/
private theorem im_div_le_weight (hh : 0 < h) {z ζ : ℂ} (hz0 : 0 ≤ z.im) (hz : z.im ≤ h / 5)
    (hζ : h ≤ ζ.im) : ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) ≤ 3 / 2 * weight z ζ := by
  set a := ‖z - ζ‖
  set b := ‖z - conj ζ‖
  have hb0 : 0 < b := by linarith [add_im_le_norm z ζ]
  have ha2 : a ^ 2 = (z.re - ζ.re) ^ 2 + (z.im - ζ.im) ^ 2 := by
    simp only [a, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hb2 : b ^ 2 = (z.re - ζ.re) ^ 2 + (z.im + ζ.im) ^ 2 := by
    simp only [b, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]; ring
  have ha : 2 / 3 * b ≤ a := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, ha2, hb2]
    nlinarith [sq_nonneg (z.re - ζ.re),
      mul_nonneg (by linarith : 0 ≤ ζ.im - 5 * z.im) (by linarith : 0 ≤ 5 * ζ.im - z.im)]
  calc ζ.im / (a * b) ≤ ζ.im / ((2 / 3 * b) * b) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_right ha hb0.le)
    _ = 3 / 2 * (ζ.im / b ^ 2) := by field_simp
    _ ≤ 3 / 2 * weight z ζ := by
        rw [weight]; gcongr; linarith

/-- Bound of Jones's kernel on the strip `0 ≤ Im z ≤ h/5`. -/
private theorem norm_kernel_le_strip [IsFiniteMeasure ρ] (hh : 0 < h)
    (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {K : ℝ≥0} (hC : IsCarlesonWith (range ofReal) h ρ K) {z ζ : ℂ}
    (hz0 : 0 ≤ z.im) (hz : z.im ≤ h / 5) (hζ : h ≤ ζ.im) :
    ‖jonesDbarKernel ρ z ζ‖ ≤
      3 / Real.pi * Real.exp (6 * K) * (weight z ζ * Real.exp (-pot ρ z ζ.im)) := by
  have hζ0 : 0 ≤ ζ.im := hh.le.trans hζ
  rw [norm_kernel_eq hh hρ hz0 hζ0]
  have h1 := im_div_le_weight hh hz0 hz hζ
  have h2 : Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im) ≤
      Real.exp (6 * K) * Real.exp (-pot ρ z ζ.im) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [pot_self_le hh hρ hC ζ])
  have h0 : 0 ≤ ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) := div_nonneg hζ0 (by positivity)
  calc 2 / Real.pi * (ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖)) *
        Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im)
      ≤ 2 / Real.pi * (3 / 2 * weight z ζ) *
        (Real.exp (6 * K) * Real.exp (-pot ρ z ζ.im)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (Real.exp_pos _).le
          (mul_nonneg (by positivity) (h0.trans h1))
    _ = _ := by field_simp

/-- **P. Jones's estimate on the strip.** Let `ρ` be a finite measure carried by `{h ≤ Im w}`,
`h > 0`, with `ρ (D(x, r)) ≤ K r` for `x ∈ ℝ`, `r ≥ h`, and let `‖θ‖ ≤ 1`. Then
`‖jonesDbarSol ρ θ z‖ ≤ (3/π) e^{6K}` for `0 ≤ Im z ≤ h/5`. -/
theorem norm_jonesDbarSol_le_of_isCarlesonWith [IsFiniteMeasure ρ] (hh : 0 < h)
    (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {K : ℝ≥0} (hC : IsCarlesonWith (range ofReal) h ρ K)
    {θ : ℂ → ℂ} (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) {z : ℂ} (hz0 : 0 ≤ z.im) (hz : z.im ≤ h / 5) :
    ‖jonesDbarSol ρ θ z‖ ≤ 3 / Real.pi * Real.exp (6 * K) := by
  set C := 3 / Real.pi * Real.exp (6 * K)
  have hC0 : 0 ≤ C := by positivity
  set ρz := ρ.withDensity fun w ↦ ENNReal.ofReal (weight z w)
  have hρz : IsFiniteMeasure ρz := isFiniteMeasure_withDensity_ofReal
    (integrable_weight hh (hρ.mono fun w hw ↦ by linarith)).2
  have hpot (t : ℝ) : pot ρ z t = (ρz {w | w.im ≤ t}).toReal := by
    rw [withDensity_apply _ (measurableSet_im_le t), pot,
      integral_eq_lintegral_of_nonneg_ae _ (measurable_weight z).aestronglyMeasurable]
    exact (ae_restrict_of_ae hρ).mono fun w hw ↦ weight_nonneg hz0 (hh.le.trans hw)
  have hpt : ∀ᵐ ζ ∂ρ, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (weight z ζ) * ENNReal.ofReal (Real.exp (-pot ρ z ζ.im))) := by
    filter_upwards [hρ, hθ] with ζ hζ hθζ
    rw [← ENNReal.ofReal_mul (weight_nonneg hz0 (hh.le.trans hζ)), ← ENNReal.ofReal_mul hC0,
      ← ofReal_norm, norm_mul]
    exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (norm_nonneg _) hθζ).trans
      (norm_kernel_le_strip hh hρ hC hz0 hz hζ))
  have hlc := lintegral_exp_neg_measure_sublevel_le_one ρz Complex.measurable_im
  simp_rw [← hpot] at hlc
  have key : ‖jonesDbarSol ρ θ z‖ₑ ≤ ENNReal.ofReal C :=
    calc ‖jonesDbarSol ρ θ z‖ₑ ≤ ∫⁻ ζ, ‖jonesDbarKernel ρ z ζ * θ ζ‖ₑ ∂ρ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ ζ, ENNReal.ofReal C * (ENNReal.ofReal (weight z ζ) *
            ENNReal.ofReal (Real.exp (-pot ρ z ζ.im))) ∂ρ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal C * ∫⁻ ζ, ENNReal.ofReal (Real.exp (-pot ρ z ζ.im)) ∂ρz := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_withDensity_eq_lintegral_mul_non_measurable ρ
              (measurable_weight z).ennreal_ofReal
              (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          rfl
      _ ≤ ENNReal.ofReal C * 1 := by gcongr
      _ = ENNReal.ofReal C := mul_one _
  rw [← ofReal_norm] at key
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 key

/-- Bound of Jones's kernel in the closed upper half-plane, with no Carleson condition: if `ρ` is
a finite measure carried by `{h ≤ Im w}`, `h > 0`, then
`‖jonesDbarKernel ρ z ζ‖ ≤ (2/π) e^{ρ(ℂ)/(2h)} / ‖z - ζ‖`. -/
theorem norm_jonesDbarKernel_le_div [IsFiniteMeasure ρ] (hh : 0 < h) (hρ : ∀ᵐ w ∂ρ, h ≤ w.im)
    {z ζ : ℂ} (hz : 0 ≤ z.im) (hζ : 0 ≤ ζ.im) :
    ‖jonesDbarKernel ρ z ζ‖ ≤
      2 / Real.pi * Real.exp (ρ.real univ / (2 * h)) / ‖z - ζ‖ := by
  rw [norm_kernel_eq hh hρ hz hζ]
  have hb : ζ.im ≤ ‖z - conj ζ‖ := by linarith [add_im_le_norm z ζ]
  have h1 : ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) ≤ 1 / ‖z - ζ‖ := by
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_one_of_le₀ hb (norm_nonneg _)) (norm_nonneg _)
  have h2 : Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im) ≤ Real.exp (ρ.real univ / (2 * h)) :=
    Real.exp_le_exp.2 (by linarith [pot_self_le_mass hh hρ ζ, pot_nonneg hh.le hρ hz ζ.im])
  calc 2 / Real.pi * (ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖)) *
        Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im)
      ≤ 2 / Real.pi * (1 / ‖z - ζ‖) * Real.exp (ρ.real univ / (2 * h)) := by gcongr
    _ = _ := by ring

/-- **Decay of Jones's solution.** If `ρ` is a finite measure carried by `{h ≤ Im w}`, `h > 0`, and
by the disc `{‖w‖ ≤ R}`, and `‖θ‖ ≤ 1`, then
`‖jonesDbarSol ρ θ z‖ ≤ (8R/π) e^{ρ(ℂ)/(2h)} ρ(ℂ) / ‖z‖²` for `0 ≤ Im z` and `2R ≤ ‖z‖`. -/
theorem norm_jonesDbarSol_le_div_norm_sq [IsFiniteMeasure ρ] (hh : 0 < h)
    (hρ : ∀ᵐ w ∂ρ, h ≤ w.im) {R : ℝ} (hR : ∀ᵐ w ∂ρ, ‖w‖ ≤ R) {θ : ℂ → ℂ}
    (hθ : ∀ᵐ w ∂ρ, ‖θ w‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.im) (hzR : 2 * R ≤ ‖z‖) :
    ‖jonesDbarSol ρ θ z‖ ≤
      8 * R / Real.pi * Real.exp (ρ.real univ / (2 * h)) * ρ.real univ / ‖z‖ ^ 2 := by
  rcases eq_or_ne ρ 0 with rfl | h0
  · simp [jonesDbarSol]
  have : NeZero ρ := ⟨h0⟩
  obtain ⟨w, hw1, hw2⟩ := (hρ.and hR).exists
  have hR0 : 0 < R := (hh.trans_le hw1).trans_le ((Complex.im_le_norm w).trans hw2)
  have hzpos : 0 < ‖z‖ := by linarith
  set M := Real.exp (ρ.real univ / (2 * h))
  have hk : ∀ᵐ ζ ∂ρ, ‖jonesDbarKernel ρ z ζ * θ ζ‖ ≤ 8 * R / Real.pi * M / ‖z‖ ^ 2 := by
    filter_upwards [hρ, hR, hθ] with ζ hζh hζR hθζ
    have hζ0 : 0 ≤ ζ.im := hh.le.trans hζh
    have ha : ‖z‖ / 2 ≤ ‖z - ζ‖ := by
      have := norm_sub_norm_le z ζ; linarith
    have hb : ‖z‖ / 2 ≤ ‖z - conj ζ‖ := by
      have := norm_sub_norm_le z (conj ζ); rw [Complex.norm_conj] at this; linarith
    have hi : ζ.im ≤ R := (Complex.im_le_norm ζ).trans hζR
    have hq : ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) ≤ 4 * R / ‖z‖ ^ 2 := by
      calc ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) ≤ R / ((‖z‖ / 2) * (‖z‖ / 2)) := by gcongr
        _ = 4 * R / ‖z‖ ^ 2 := by field_simp; ring
    have h2 : Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im) ≤ M :=
      Real.exp_le_exp.2 (by linarith [pot_self_le_mass hh hρ ζ, pot_nonneg hh.le hρ hz ζ.im])
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hθζ).trans ?_
    rw [norm_kernel_eq hh hρ hz hζ0]
    calc 2 / Real.pi * (ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖)) *
          Real.exp (pot ρ ζ ζ.im - pot ρ z ζ.im)
        ≤ 2 / Real.pi * (4 * R / ‖z‖ ^ 2) * M := by gcongr
      _ = 8 * R / Real.pi * M / ‖z‖ ^ 2 := by ring
  calc ‖jonesDbarSol ρ θ z‖ ≤ 8 * R / Real.pi * M / ‖z‖ ^ 2 * ρ.real univ :=
        norm_integral_le_of_norm_le_const hk
    _ = 8 * R / Real.pi * M * ρ.real univ / ‖z‖ ^ 2 := by ring

end Measure

end AnalysisToolkit
