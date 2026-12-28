/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.CirclePolynomials.Basic
public import AnalysisToolkit.CirclePolynomials.Mahler

/-!
# Bernstein's inequality for polynomials on the circle, `0 < p ≤ ∞`

The inequality `‖q'‖_p ≤ n ‖q‖_p` for the polynomials `q` of degree at most `n`, with the sharp
constant `n` (equality for `q = X ^ n`), in `L^p` of the unit circle for all `p > 0` and in the sup
norm, from Mahler's inequality `M(q') ≤ n M(q)` (`mahlerMeasure_derivative_le`).

## Main results

* `circleAverage_posLog_norm_eval_derivative_le`: the inequality for `log⁺`.
* `circleAverage_norm_eval_derivative_rpow_le`: the inequality in `L^p`, `0 < p < ∞`.
* `norm_eval_derivative_le_of_forall_circle`: the inequality in the sup norm.

Tau Ceti has the `L²` case for trigonometric polynomials (`TauCeti.bernstein_fourierPoly`) and
inequalities on the torus for `1 ≤ p` with an unspecified constant.

For trigonometric polynomials `u(θ) = ∑_{|k| ≤ n} c_k e^{ikθ}` the statements of this file, applied
to `z ^ n u`, of degree `2 n`, give `‖u'‖ ≤ 3 n ‖u‖` in the sup norm and in `L^p`, `1 ≤ p`. The
sharp constant `n` in the sup norm is `IsTrigPolyLE.norm_deriv_le`
(`AnalysisToolkit.CirclePolynomials.Trigonometric`); the sharp constant in `L^p`, `p < ∞`, is not
proved here.

## Implementation notes

* In the formula `u ^ p = p² ∫ a^{p-1} log⁺ (u / a) da` the antiderivative is used directly.

**Provenance.** `MarcinkiewiczZygmund/Bernstein.lean` of MR2312468 (same author, Apache-2.0); the
statements are written with `Real.circleAverage`, and Mathlib's formula for the circle average of
`log ‖· - a‖` replaces Tau Ceti's.
-/

public section

open MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

/-! ## The inequality for `log⁺` -/

/-- The mean of `φ ↦ log |u - a e^{iφ}|`. -/
private lemma integral_log_norm_sub_circleMap {a : ℝ} (ha : 0 < a) (u : ℂ) :
    ∫ φ in (0 : ℝ)..2 * π, Real.log ‖u - circleMap 0 a φ‖ =
      2 * π * (Real.log a + Real.posLog (‖u‖ / a)) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := u) (c := 0) ha.ne'
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne',
    zero_sub, norm_neg] at h
  simp only [norm_sub_rev u]
  rwa [div_eq_inv_mul]

/-- `θ ↦ log⁺ (|U θ| / a)` is continuous. -/
private lemma continuous_posLog_norm_div {U : ℝ → ℂ} (hU : Continuous U) (a : ℝ) :
    Continuous fun θ ↦ Real.posLog (‖U θ‖ / a) :=
  Real.continuous_posLog.comp (hU.norm.div_const a)

/-- `(θ, φ) ↦ log |U θ - a e^{iφ}|` is integrable on the square. -/
private lemma integrable_log_norm_sub_circleMap {U : ℝ → ℂ} (hU : Continuous U) {a : ℝ}
    (ha : 0 < a) :
    Integrable (Function.uncurry fun θ φ : ℝ ↦ Real.log ‖U θ - circleMap 0 a φ‖)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ioc 0 (2 * π)))) := by
  have hm : Measurable (Function.uncurry fun θ φ : ℝ ↦ Real.log ‖U θ - circleMap 0 a φ‖) :=
    Real.measurable_log.comp ((hU.comp continuous_fst).sub
      ((continuous_circleMap 0 a).comp continuous_snd)).norm.measurable
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π))
    hU.continuousOn
  set K := Real.log (1 + a + B) ⊔ 0
  have hsec (θ : ℝ) : IntervalIntegrable
      (fun φ ↦ Real.log ‖U θ - circleMap 0 a φ‖) volume 0 (2 * π) := by
    have : CircleIntegrable (fun z ↦ Real.log ‖U θ - z‖) 0 a :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun z ↦ U θ - z) (by fun_prop)
    exact this
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun θ ↦ (hsec θ).1, ?_⟩
  refine Integrable.of_bound (C := 2 * π * (2 * K) - 2 * π * Real.log a)
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hle (φ : ℝ) : ‖Real.log ‖U θ - circleMap 0 a φ‖‖ ≤
      2 * K - Real.log ‖U θ - circleMap 0 a φ‖ := by
    have hK0 : 0 ≤ K := le_sup_right
    have h1 : Real.log ‖U θ - circleMap 0 a φ‖ ≤ K := by
      rcases eq_or_lt_of_le (norm_nonneg (U θ - circleMap 0 a φ)) with h | h
      · rw [← h, Real.log_zero]
        exact hK0
      refine le_trans (Real.log_le_log h ?_) le_sup_left
      refine (norm_sub_le _ _).trans ?_
      rw [norm_circleMap_zero, abs_of_pos ha]
      linarith [hB θ (Ioc_subset_Icc_self hθ)]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hint : IntervalIntegrable (fun φ ↦ 2 * K - Real.log ‖U θ - circleMap 0 a φ‖)
      volume 0 (2 * π) := intervalIntegrable_const.sub (hsec θ)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Function.uncurry_apply_pair]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hsec θ).norm hint
    fun φ _ ↦ hle φ).trans ?_
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hsec θ),
    intervalIntegral.integral_const, integral_log_norm_sub_circleMap ha, smul_eq_mul, sub_zero,
    mul_add]
  have : 0 ≤ 2 * π * Real.posLog (‖U θ‖ / a) :=
    mul_nonneg Real.two_pi_pos.le Real.posLog_nonneg
  linarith

/-- The comparison of the integrals of `log |U - w|` for `Q = X q' / n` and for `q`, at one `w`:
Bernstein's inequality for the Mahler measure applied to `q - w X ^ n`. -/
private theorem integral_log_norm_sub_le_of_derivative {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {w : ℂ} (hQ : C (n : ℂ)⁻¹ * (X * q.derivative) ≠ C w * X ^ n) :
    ∫ θ in (0 : ℝ)..2 * π, Real.log ‖(C (n : ℂ)⁻¹ * (X * q.derivative)).eval (Circle.exp θ : ℂ) *
        ((Circle.exp θ : ℂ) ^ n)⁻¹ - w‖ ≤
      ∫ θ in (0 : ℝ)..2 * π,
        Real.log ‖q.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ - w‖ := by
  set Q : ℂ[X] := C (n : ℂ)⁻¹ * (X * q.derivative) with hQdef
  set P := q - C w * X ^ n with hP
  have hrel : Q - C w * X ^ n = C (n : ℂ)⁻¹ * (X * P.derivative) := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hXn : (X : ℂ[X]) * X ^ (n - 1) = X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hC : C (n : ℂ)⁻¹ * C (n : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hn0, C_1]
    rw [hP, derivative_sub, derivative_C_mul_X_pow, hQdef, C_mul]
    linear_combination (C w * X ^ n) * hC + (C (n : ℂ)⁻¹ * C w * C (n : ℂ)) * hXn
  have hQw : Q - C w * X ^ n ≠ 0 := sub_ne_zero.2 hQ
  have hPdeg : P.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hq (natDegree_C_mul_X_pow_le _ _))
  have hM : (Q - C w * X ^ n).mahlerMeasure ≤ P.mahlerMeasure := by
    have hX : (X : ℂ[X]).mahlerMeasure = 1 := by
      simpa using mahlerMeasure_X_sub_C 0
    rw [hrel, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_const, hX, one_mul, norm_inv,
      Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hn)]
    exact mahlerMeasure_derivative_le hPdeg
  have hlog := Real.log_le_log (mahlerMeasure_pos_of_ne_zero hQw) hM
  rw [← logMahlerMeasure_eq_log_MahlerMeasure, ← logMahlerMeasure_eq_log_MahlerMeasure,
    logMahlerMeasure_def, logMahlerMeasure_def, Real.circleAverage_def,
    Real.circleAverage_def, smul_eq_mul, smul_eq_mul] at hlog
  have hlog' := le_of_mul_le_mul_left hlog (inv_pos.2 Real.two_pi_pos)
  have hval (f : ℂ[X]) (θ : ℝ) :
      ‖f.eval (circleMap 0 1 θ) - w * circleMap 0 1 θ ^ n‖ =
        ‖f.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ - w‖ := by
    have h0 : (Circle.exp θ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
    have : f.eval (Circle.exp θ : ℂ) - w * (Circle.exp θ : ℂ) ^ n =
        (f.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ - w) *
          (Circle.exp θ : ℂ) ^ n := by
      rw [sub_mul, inv_mul_cancel_right₀ h0]
    rw [circleMap_zero_eq_mul_circleExp, Complex.ofReal_one, one_mul, this, norm_mul, norm_pow,
      Circle.norm_coe, one_pow, mul_one]
  simpa only [hP, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hval] using hlog'

/-- The average over `|w| = a` of the integrals of `log |W - w|`, computed by Fubini. -/
private theorem integral_integral_log_norm_sub_circleMap {W : ℝ → ℂ} (hW : Continuous W) {a : ℝ}
    (ha : 0 < a) :
    ∫ φ in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π), Real.log ‖W θ - circleMap 0 a φ‖ =
      2 * π * (2 * π * Real.log a + ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖W θ‖ / a)) := by
  rw [← integral_integral_swap (integrable_log_norm_sub_circleMap hW ha),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_log_norm_sub_circleMap ha]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const ((continuous_posLog_norm_div hW a).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- The inequality `∫ log⁺ (|q'| / (n a)) ≤ ∫ log⁺ (|q| / a)`. -/
private theorem integral_posLog_derivative_le {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n)
    {a : ℝ} (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a)) ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖q.eval (Circle.exp θ : ℂ)‖ / a) := by
  set Q : ℂ[X] := C (n : ℂ)⁻¹ * (X * q.derivative) with hQ
  set U : ℝ → ℂ := fun θ ↦ Q.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ with hUdef
  set V : ℝ → ℂ := fun θ ↦ q.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ with hVdef
  have hexp : Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  have hcont (f : ℂ[X]) : Continuous fun θ : ℝ ↦
      f.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ :=
    (f.continuous.comp hexp).mul
      ((hexp.pow n).inv₀ fun θ ↦ pow_ne_zero _ (Circle.coe_ne_zero _))
  have hU : Continuous U := hcont Q
  have hV : Continuous V := hcont q
  have hUn (θ : ℝ) : ‖U θ‖ / a = ‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a) := by
    simp only [hUdef, hQ, eval_mul, eval_C, eval_X, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast, Circle.norm_coe, one_pow, inv_one, mul_one, one_mul]
    rw [inv_mul_eq_div, div_div]
  have hVn (θ : ℝ) : ‖V θ‖ = ‖q.eval (Circle.exp θ : ℂ)‖ := by simp [hVdef]
  -- average over `w` and exchange the integrals
  have hIU := integrable_log_norm_sub_circleMap hU ha
  have hIV := integrable_log_norm_sub_circleMap hV ha
  have hcount : {φ : ℝ | Q = C (circleMap 0 a φ) * X ^ n}.Countable := by
    have hsub : {w : ℂ | Q = C w * X ^ n}.Subsingleton := fun w hw w' hw' ↦ by
      have := congrArg (fun f : ℂ[X] ↦ f.coeff n) (hw.symm.trans hw')
      simpa using this
    exact hsub.countable.preimage_circleMap 0 ha.ne'
  have hmono : ∫ φ in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π), Real.log ‖U θ - circleMap 0 a φ‖ ≤
      ∫ φ in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π), Real.log ‖V θ - circleMap 0 a φ‖ := by
    refine integral_mono_ae hIU.integral_prod_right hIV.integral_prod_right ?_
    filter_upwards [ae_restrict_of_ae (hcount.ae_notMem volume)] with φ hφ
    simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_log_norm_sub_le_of_derivative hn hq hφ
  rw [integral_integral_log_norm_sub_circleMap hU ha,
    integral_integral_log_norm_sub_circleMap hV ha] at hmono
  have := le_of_add_le_add_left (le_of_mul_le_mul_left hmono Real.two_pi_pos)
  simpa only [hUn, hVn] using this

/-! ## From `log⁺` to `L^p` -/

/-- `p² ∫₀^u a^{p-1} (log u - log a) da = u ^ p`. -/
private lemma integrableOn_and_integral_rpow_mul_log_sub {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    IntegrableOn (fun a ↦ p ^ 2 * a ^ (p - 1) * (Real.log u - Real.log a)) (Ioc 0 u) ∧
      ∫ a in (0 : ℝ)..u, p ^ 2 * a ^ (p - 1) * (Real.log u - Real.log a) = u ^ p := by
  set F : ℝ → ℝ := fun a ↦ a ^ p * (1 + p * Real.log u) - p * (Real.log a * a ^ p) with hF
  set f : ℝ → ℝ := fun a ↦ p ^ 2 * a ^ (p - 1) * (Real.log u - Real.log a) with hf
  have hderiv : ∀ a ∈ Ioo 0 u, HasDerivAt F (f a) a := fun a ha ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * a ^ (p - 1)) a :=
      Real.hasDerivAt_rpow_const (Or.inl ha.1.ne')
    have h2 := (h1.mul_const (1 + p * Real.log u)).sub
      (((Real.hasDerivAt_log ha.1.ne').mul h1).const_mul p)
    refine h2.congr_deriv ?_
    have e : a⁻¹ * a ^ p = a ^ (p - 1) := by
      rw [Real.rpow_sub_one ha.1.ne', div_eq_inv_mul]
    rw [e, hf]
    ring
  have hcont : ContinuousOn F (Icc 0 u) := by
    have h1 : Continuous fun x : ℝ ↦ x ^ p := Real.continuous_rpow_const hp.le
    refine (h1.mul continuous_const).continuousOn.sub (continuousOn_const.mul fun x hx ↦ ?_)
    rcases hx.1.eq_or_lt with rfl | hx0
    · have h2 : ContinuousWithinAt (fun x ↦ Real.log x * x ^ p) (Ioi 0) 0 := by
        have := tendsto_log_mul_rpow_nhdsGT_zero hp
        simpa [ContinuousWithinAt, Real.zero_rpow hp.ne'] using this
      exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono Icc_subset_Ici_self
    · exact ((Real.continuousAt_log hx0.ne').mul h1.continuousAt).continuousWithinAt
  have hnonneg : ∀ a ∈ Ioo 0 u, 0 ≤ f a := fun a ha ↦
    mul_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha.1.le _))
      (sub_nonneg.2 (Real.log_le_log ha.1 ha.2.le))
  have hint : IntegrableOn f (Ioc 0 u) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2 hint)]
  simp only [hF, Real.zero_rpow hp.ne']
  ring

/-- `u ^ p = p² ∫₀^∞ a^{p-1} log⁺ (u / a) da`. -/
private lemma lintegral_rpow_mul_posLog {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (p ^ 2 * a ^ (p - 1) * Real.posLog (u / a)) =
      ENNReal.ofReal (u ^ p) := by
  have hzero : ∀ a, u ≤ a → 0 < a → Real.posLog (u / a) = 0 := fun a hua ha ↦ by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity), div_le_one ha]
    exact hua
  rcases hu.eq_or_lt with rfl | hu
  · simp [Real.zero_rpow hp.ne']
  obtain ⟨hint, hftc⟩ := integrableOn_and_integral_rpow_mul_log_sub hp hu
  have hlog : ∀ a ∈ Ioc 0 u, Real.posLog (u / a) = Real.log u - Real.log a := fun a ha ↦ by
    rw [Real.posLog_eq_log, Real.log_div hu.ne' ha.1.ne']
    rw [abs_of_pos (div_pos hu ha.1), one_le_div ha.1]
    exact ha.2
  rw [← Ioc_union_Ioi_eq_Ioi hu.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_eq_zero measurableSet_Ioi, add_zero]
  swap
  · intro a ha
    simp [hzero a (le_of_lt ha) (hu.trans ha)]
  rw [← hftc, intervalIntegral.integral_of_le hu.le, ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    simp only [hlog a ha]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact mul_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha.1.le _))
      (sub_nonneg.2 (Real.log_le_log ha.1 ha.2))

/-- If the integrals of `log⁺ (A / a)` are dominated by those of `log⁺ (B / a)` for all `a > 0`,
then `∫ A ^ p ≤ ∫ B ^ p`. -/
private lemma integral_rpow_le_of_posLog {p s t : ℝ} (hp : 0 < p) (hst : s ≤ t) {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hA0 : ∀ θ, 0 ≤ A θ) (hB0 : ∀ θ, 0 ≤ B θ)
    (h : ∀ a, 0 < a → ∫ θ in s..t, Real.posLog (A θ / a) ≤
      ∫ θ in s..t, Real.posLog (B θ / a)) :
    ∫ θ in s..t, A θ ^ p ≤ ∫ θ in s..t, B θ ^ p := by
  have key : ∀ D : ℝ → ℝ, Continuous D → (∀ θ, 0 ≤ D θ) →
      ENNReal.ofReal (∫ θ in s..t, D θ ^ p) =
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (p ^ 2 * a ^ (p - 1)) *
          ENNReal.ofReal (∫ θ in s..t, Real.posLog (D θ / a)) := by
    intro D hD hD0
    have hofReal : ∀ g : ℝ → ℝ, Continuous g → (∀ θ, 0 ≤ g θ) →
        ENNReal.ofReal (∫ θ in s..t, g θ) = ∫⁻ θ in Ioc s t, ENNReal.ofReal (g θ) := by
      intro g hg hg0
      rw [intervalIntegral.integral_of_le hst,
        ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Ioc) (ae_of_all _ hg0)]
    rw [hofReal _ (hD.rpow_const fun _ ↦ Or.inr hp.le) fun θ ↦ Real.rpow_nonneg (hD0 θ) _]
    simp only [← lintegral_rpow_mul_posLog hp (hD0 _)]
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
      have hc : 0 ≤ p ^ 2 * a ^ (p - 1) := mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha.le _)
      simp only [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hofReal (fun θ ↦ Real.posLog (D θ / a))
          (Real.continuous_posLog.comp (hD.div_const a)) fun _ ↦ Real.posLog_nonneg]
    · refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
      exact (measurable_const.mul (measurable_snd.pow_const _)).mul
        (Real.continuous_posLog.measurable.comp
          ((hD.measurable.comp measurable_fst).div measurable_snd))
  have hle : ENNReal.ofReal (∫ θ in s..t, A θ ^ p) ≤
      ENNReal.ofReal (∫ θ in s..t, B θ ^ p) := by
    rw [key A hA hA0, key B hB hB0]
    exact setLIntegral_mono' measurableSet_Ioi fun a ha ↦
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (h a ha)) _
  exact (ENNReal.ofReal_le_ofReal_iff
    (intervalIntegral.integral_nonneg hst fun θ _ ↦ Real.rpow_nonneg (hB0 θ) _)).1 hle

/-! ## Bernstein's inequality -/

/-- **Bernstein's inequality for `log⁺`**: `avg log⁺ (|q'| / (n a)) ≤ avg log⁺ (|q| / a)` on the
unit circle, for every `a > 0` and every polynomial `q` of degree at most `n`. -/
theorem circleAverage_posLog_norm_eval_derivative_le {n : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {a : ℝ} (ha : 0 < a) :
    Real.circleAverage (fun z ↦ Real.posLog (‖q.derivative.eval z‖ / (n * a))) 0 1 ≤
      Real.circleAverage (fun z ↦ Real.posLog (‖q.eval z‖ / a)) 0 1 := by
  rw [circleAverage_zero_one_eq_integral_circleExp, circleAverage_zero_one_eq_integral_circleExp]
  refine smul_le_smul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
    simp only [eval_zero, norm_zero, zero_div, Real.posLog_zero, intervalIntegral.integral_zero]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ Real.posLog_nonneg
  · exact integral_posLog_derivative_le hn hq ha

/-- **Bernstein's inequality in `L^p` of the circle** (Zygmund for `p ≥ 1`, Arestov for `p < 1`),
`0 < p < ∞`, with the sharp constant: `‖q'‖_p ≤ n ‖q‖_p` for the polynomials `q` of degree at most
`n`. Both sides are written with their `p`-th powers; the inequality does not depend on the
normalization of the measure. -/
theorem circleAverage_norm_eval_derivative_rpow_le {p : ℝ} (hp : 0 < p) {n : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ n) :
    Real.circleAverage (fun z ↦ ‖q.derivative.eval z‖ ^ p) 0 1 ≤
      (n : ℝ) ^ p * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ p) 0 1 := by
  rw [circleAverage_zero_one_eq_integral_circleExp, circleAverage_zero_one_eq_integral_circleExp,
    smul_eq_mul, smul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
    simp [Real.zero_rpow hp.ne']
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integral_rpow_le_of_posLog hp Real.two_pi_pos.le
    (A := fun θ ↦ ‖q.derivative.eval (Circle.exp θ : ℂ)‖ / n)
    (B := fun θ ↦ ‖q.eval (Circle.exp θ : ℂ)‖)
    ((continuous_eval_circleExp _).norm.div_const _) (continuous_eval_circleExp _).norm
    (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _) fun a ha ↦ by
      simpa only [div_div] using integral_posLog_derivative_le hn hq ha
  simp only [Real.div_rpow (norm_nonneg _) hn0.le] at h
  rwa [intervalIntegral.integral_div, div_le_iff₀' (Real.rpow_pos_of_pos hn0 _)] at h

/-- **Bernstein's inequality in the sup norm**: if a polynomial of degree at most `n` is bounded by
`M` on the unit circle, then its derivative is bounded there by `n M`. -/
theorem norm_eval_derivative_le_of_forall_circle {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {M : ℝ}
    (hM : ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ M) (z : Circle) :
    ‖q.derivative.eval (z : ℂ)‖ ≤ n * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hexp : Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (0 : ℝ) (2 * π), Circle.exp θ = z := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg z), ?_, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z)
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    · rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  have key : ∀ a, 0 < a → M ≤ a →
      ‖q.derivative.eval (Circle.exp θ : ℂ)‖ ≤ n * a := by
    intro a ha hMa
    have hna : 0 < n * a := mul_pos hn0 ha
    have hzero : ∫ t in (0 : ℝ)..2 * π, Real.posLog (‖q.eval (Circle.exp t : ℂ)‖ / a) = 0 := by
      have (t : ℝ) : Real.posLog (‖q.eval (Circle.exp t : ℂ)‖ / a) = 0 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity), div_le_one ha]
        exact (hM _).trans hMa
      simp only [this, intervalIntegral.integral_zero]
    have hle := (integral_posLog_derivative_le hn hq ha).trans_eq hzero
    by_contra hlt
    rw [not_le] at hlt
    refine hle.not_gt (intervalIntegral.integral_pos Real.two_pi_pos
      (continuous_posLog_norm_div (q.derivative.continuous.comp hexp) _).continuousOn
      (fun _ _ ↦ Real.posLog_nonneg) ⟨θ, hθ, ?_⟩)
    have h1 : 1 < ‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a) := (one_lt_div hna).2 hlt
    rw [Real.posLog_eq_log (by rw [abs_of_pos (one_pos.trans h1)]; exact h1.le)]
    exact Real.log_pos h1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (M + ε / n) (by positivity) (le_add_of_nonneg_right (by positivity))
  rwa [mul_add, mul_div_cancel₀ _ hn0.ne'] at h

end AnalysisToolkit
