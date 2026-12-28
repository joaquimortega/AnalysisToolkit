/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.ExpType
import AnalysisToolkit.PaleyWiener.Theorem

/-!
# Boas's interpolation series in `PW_π²`

For `f ∈ PW_π²` and `0 < θ < π`,

`f' x sin θ - π f x cos θ = ∑_{n ∈ ℤ} (-(-1)^n π sin² θ / (θ - π n)²) f (x + n - θ / π)`,

and the absolute values of the weights add up to `π`. The formula follows from the Fourier series
of `s ↦ (i s sin θ - π cos θ) e^{isθ/π}` on `[-π, π]` and the Paley–Wiener theorem. For
functions bounded on `ℝ`, with any type, `AnalysisToolkit.PaleyWiener.RieszInterpolation` has the
case `θ = π/2` of the series and, for every `θ`, the inequality that follows from it.

**Provenance.** `PointEvaluation/Variation/Bernstein.lean` of MR4802989 (same author, Apache-2.0);
the two results that the next file needs are public here.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace AnalysisToolkit

/-! ### The Fourier series behind the inequalities of Bernstein, Riesz and Duffin–Schaeffer -/

/-- The Fourier coefficients of `λ ↦ (iλ sin θ - π cos θ) e^{iλθ/π}` on `[-π, π]`. -/
private noncomputable def rieszCoeff (θ : ℝ) (n : ℤ) : ℝ :=
  -(-1) ^ n * Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2

/-- The function `λ ↦ (iλ sin θ - π cos θ) e^{iλθ/π}`, whose Fourier coefficients are
`rieszCoeff`. -/
private noncomputable def rieszFun (θ lam : ℝ) : ℂ :=
  (Complex.I * lam * Real.sin θ - Real.pi * Real.cos θ) *
    Complex.exp (Complex.I * lam * θ / Real.pi)

/-- No multiple of `π` is equal to `θ ∈ (0, π)`. -/
private lemma theta_sub_ne_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (n : ℤ) :
    θ - Real.pi * n ≠ 0 := by
  intro h
  have := Real.pi_pos
  have : θ = Real.pi * n := by linarith
  have h3 : (0 : ℝ) < n := by
    rcases lt_or_ge (0 : ℝ) n with h | h
    · exact h
    · nlinarith
  have h4 : (n : ℝ) < 1 := by
    by_contra h
    nlinarith
  have h5 : 0 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

/-- The integral of `(α x + β) e^{iax}` over `[-π, π]`. -/
private lemma integral_linear_mul_cexp (α β : ℂ) {a : ℝ} (ha : a ≠ 0) :
    ∫ x in (-Real.pi)..Real.pi, (α * x + β) * Complex.exp (Complex.I * a * x) =
      (α / (Complex.I * a) * Real.pi + (β / (Complex.I * a) + α / a ^ 2)) *
          Complex.exp (Complex.I * a * Real.pi) -
        (α / (Complex.I * a) * (-Real.pi) + (β / (Complex.I * a) + α / a ^ 2)) *
          Complex.exp (Complex.I * a * (-Real.pi)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hI := Complex.I_ne_zero
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦
      (α / (Complex.I * a) * x + (β / (Complex.I * a) + α / a ^ 2)) *
        Complex.exp (Complex.I * a * x))
      ((α * x + β) * Complex.exp (Complex.I * a * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 := ((h1.const_mul (α / (Complex.I * a))).add_const
      (β / (Complex.I * a) + α / a ^ 2)).mul (h1.const_mul (Complex.I * a)).cexp
    refine h2.congr_deriv ?_
    field_simp
    linear_combination α * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  push_cast
  ring


/-- The period `2π` is positive. -/
private instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The values of `e^{iax}` at `x = ±π` when `a π = θ - nπ`. -/
private lemma cexp_I_mul_pi_of_eq_sub {a θ : ℝ} {n : ℤ} (haπ : a * Real.pi = θ - n * Real.pi) :
    Complex.exp (Complex.I * a * Real.pi) =
        (-1) ^ n * (Real.cos θ + Real.sin θ * Complex.I) ∧
      Complex.exp (Complex.I * a * (-Real.pi)) =
        (-1) ^ n * (Real.cos θ - Real.sin θ * Complex.I) := by
  have hcos : Real.cos (a * Real.pi) = (-1) ^ n * Real.cos θ := by
    rw [haπ, Real.cos_sub_int_mul_pi]
  have hsin : Real.sin (a * Real.pi) = (-1) ^ n * Real.sin θ := by
    rw [haπ, Real.sin_sub_int_mul_pi]
  constructor
  · rw [show Complex.I * a * Real.pi = ((a * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast
    ring
  · rw [show Complex.I * a * (-Real.pi) = ((-(a * Real.pi) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, hcos, hsin]
    push_cast
    ring

/-- The Fourier coefficients of `rieszFun θ` are `rieszCoeff θ`. -/
private lemma fourierCoeff_rieszFun {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIco (2 * Real.pi) (-Real.pi) (rieszFun θ)) n =
      (rieszCoeff θ n : ℂ) := by
  have hpi := Real.pi_pos
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hne := theta_sub_ne_zero h0 h1 n
  set a : ℝ := (θ - Real.pi * n) / Real.pi with ha
  have ha0 : a ≠ 0 := div_ne_zero hne hpi.ne'
  have hint : ∀ x : ℝ, @AddCircle.fourier (2 * Real.pi) (-n) x • rieszFun θ x =
      ((Complex.I * Real.sin θ) * x + (-(Real.pi * Real.cos θ))) *
        Complex.exp (Complex.I * a * x) := by
    intro x
    have he : Complex.exp (Complex.I * a * x) =
        @AddCircle.fourier (2 * Real.pi) (-n) x * Complex.exp (Complex.I * x * θ / Real.pi) := by
      rw [AddCircle.fourier_coe_apply, ← Complex.exp_add, ha]
      congr 1
      push_cast
      field_simp
      ring
    rw [he, rieszFun, smul_eq_mul]
    ring
  rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
  have hab : -Real.pi + 2 * Real.pi - -Real.pi = 2 * Real.pi := by ring
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hab, hb]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦
      ((Complex.I * Real.sin θ) * x + (-(Real.pi * Real.cos θ))) *
        Complex.exp (Complex.I * a * x)) (fun x _ ↦ hint x),
    integral_linear_mul_cexp _ _ ha0]
  have haπ : a * Real.pi = θ - n * Real.pi := by rw [ha]; field_simp
  obtain ⟨e1, e2⟩ := cexp_I_mul_pi_of_eq_sub haπ
  have hq : (θ : ℂ) - Real.pi * n = a * Real.pi := by
    rw [ha]; push_cast; field_simp
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  rw [e1, e2, rieszCoeff, Complex.real_smul]
  push_cast
  rw [hq]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_pow_three]
  ring

/-- The value of `rieszFun θ` at `π` is `-π`. -/
private lemma rieszFun_pi (θ : ℝ) : rieszFun θ Real.pi = -Real.pi := by
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h : Complex.I * Real.pi * θ / Real.pi = (θ : ℂ) * Complex.I := by field_simp
  rw [rieszFun, h, Complex.exp_mul_I]
  have h2 := Complex.sin_sq_add_cos_sq (θ : ℂ)
  push_cast
  linear_combination (-(Real.pi : ℂ)) * h2 +
    (Real.pi : ℂ) * Complex.sin θ ^ 2 * Complex.I_sq

/-- The value of `rieszFun θ` at `-π` is `-π`, so it is continuous on the circle. -/
private lemma rieszFun_neg_pi (θ : ℝ) : rieszFun θ (-Real.pi) = -Real.pi := by
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h : Complex.I * ((-Real.pi : ℝ) : ℂ) * θ / Real.pi = (-θ : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [rieszFun, h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have h2 := Complex.sin_sq_add_cos_sq (θ : ℂ)
  push_cast
  linear_combination (-(Real.pi : ℂ)) * h2 +
    (Real.pi : ℂ) * Complex.sin θ ^ 2 * Complex.I_sq

/-- The absolute value of the Fourier coefficients. -/
private lemma norm_rieszCoeff (θ : ℝ) (n : ℤ) :
    ‖(rieszCoeff θ n : ℂ)‖ = Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2 := by
  rw [Complex.norm_real, rieszCoeff, norm_div, norm_mul, norm_mul, norm_neg, norm_zpow,
    norm_neg, norm_one, one_zpow, one_mul, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]

/-- The Fourier coefficients are summable. -/
private lemma summable_rieszCoeff (θ : ℝ) : Summable fun n : ℤ ↦ (rieszCoeff θ n : ℂ) := by
  have := Real.pi_pos
  refine Summable.of_norm ?_
  have h := (Real.summable_one_div_int_add_rpow (-(θ / Real.pi)) 2).mpr one_lt_two
  refine (h.mul_left (Real.sin θ ^ 2 / Real.pi)).congr fun n ↦ ?_
  rw [norm_rieszCoeff, Real.rpow_two, sq_abs,
    show θ - Real.pi * n = -(Real.pi * ((n : ℝ) + -(θ / Real.pi))) by field_simp; ring]
  rw [neg_sq, mul_pow]
  field_simp

/-- The Fourier series of `rieszFun θ` converges to it on `[-π, π]`. -/
private lemma hasSum_rieszFun {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) {lam : ℝ}
    (hlam : lam ∈ Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℤ ↦ (rieszCoeff θ n : ℂ) * Complex.exp (Complex.I * n * lam))
      (rieszFun θ lam) := by
  have := Real.pi_pos
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hper : rieszFun θ (-Real.pi) = rieszFun θ (-Real.pi + 2 * Real.pi) := by
    rw [hb, rieszFun_pi, rieszFun_neg_pi]
  have hc : Continuous (rieszFun θ) := by unfold rieszFun; fun_prop
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) (rieszFun θ),
      AddCircle.liftIco_continuous hper hc.continuousOn⟩
  have hF : ∀ n, AddCircle.fourierCoeff F n = (rieszCoeff θ n : ℂ) := fourierCoeff_rieszFun h0 h1
  have hsum : Summable (AddCircle.fourierCoeff F) :=
    (summable_rieszCoeff θ).congr fun n ↦ (hF n).symm
  have hval : F (lam : AddCircle (2 * Real.pi)) = rieszFun θ lam := by
    change AddCircle.liftIco (2 * Real.pi) (-Real.pi) (rieszFun θ) lam = _
    rcases hlam.2.lt_or_eq with h | h
    · exact AddCircle.liftIco_coe_apply ⟨hlam.1, by rw [hb]; exact h⟩
    · have : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = ((-Real.pi : ℝ) : AddCircle _) := by
        exact (congrArg (fun y : ℝ ↦ (y : AddCircle (2 * Real.pi))) hb.symm).trans
          (AddCircle.coe_add_period _ _)
      rw [h, this, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, rieszFun_pi,
        rieszFun_neg_pi]
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hsum (lam : AddCircle (2 * Real.pi))
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [hF, smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  field_simp

/-- The absolute values of the Fourier coefficients add up to `π`: the series at `λ = π`. -/
private lemma hasSum_norm_rieszCoeff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasSum (fun n : ℤ ↦ ‖(rieszCoeff θ n : ℂ)‖) Real.pi := by
  have := Real.pi_pos
  have h := (hasSum_rieszFun h0 h1 (lam := Real.pi) ⟨by linarith, le_rfl⟩).neg
  rw [rieszFun_pi, neg_neg] at h
  have h' : HasSum (fun n : ℤ ↦ ((‖(rieszCoeff θ n : ℂ)‖ : ℝ) : ℂ)) (Real.pi : ℂ) := by
    refine h.congr_fun fun n ↦ ?_
    have he : Complex.exp (Complex.I * n * Real.pi) = (-1) ^ n := by
      rw [show Complex.I * n * Real.pi = n * (Real.pi * Complex.I) by ring,
        Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_zpow]; simp
    rw [he, norm_rieszCoeff, rieszCoeff]
    push_cast
    linear_combination (-(Real.pi : ℂ) * Complex.sin θ ^ 2 / (θ - Real.pi * n) ^ 2) * hsq
  exact_mod_cast h'

/-- The integrand of the derivative of the Paley–Wiener transform is integrable. -/
private lemma intervalIntegrable_mul_I_mul_cexp {a b : ℝ} {ψ : ℝ → ℂ}
    (hψ : IntervalIntegrable ψ volume a b) (x : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x))
      volume a b := by
  have := hψ.mul_continuousOn (g := fun s : ℝ ↦ Complex.I * s * Complex.exp (Complex.I * s * x))
    (by apply Continuous.continuousOn; fun_prop)
  simpa only [mul_assoc] using this

/-- Differentiation under the integral sign in the Paley–Wiener transform, at a real point. -/
private lemma hasDerivAt_paleyWienerFunction {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℂ}
    (hψ : IntervalIntegrable ψ volume (-a) a) (x : ℝ) :
    HasDerivAt (TauCeti.paleyWienerFunction a ψ)
      (∫ s in (-a)..a, ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x)) x := by
  have hle : -a ≤ a := by linarith
  have hexp : ∀ z : ℂ, Continuous fun s : ℝ ↦ Complex.exp (Complex.I * s * z) := by
    intro z; fun_prop
  have hint : ∀ z : ℂ, IntervalIntegrable (fun s : ℝ ↦ ψ s * Complex.exp (Complex.I * s * z))
      volume (-a) a := fun z ↦ hψ.mul_continuousOn (hexp z).continuousOn
  have hi1 := intervalIntegrable_mul_I_mul_cexp hψ x
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -a) (b := a) (x₀ := (x : ℂ)) (s := Metric.ball (x : ℂ) 1)
    (F := fun z s ↦ ψ s * Complex.exp (Complex.I * s * z))
    (F' := fun z s ↦ ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * z))
    (bound := fun s ↦ ‖ψ s‖ * (a * Real.exp a))
    (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun z ↦ (hint z).def'.aestronglyMeasurable)
    (hint _)
    hi1.def'.aestronglyMeasurable
    (.of_forall fun s hs z hz ↦ by
      have hs' : |s| ≤ a := by
        rw [uIoc_of_le hle] at hs
        exact abs_le.mpr ⟨hs.1.le, hs.2⟩
      have him : |z.im| ≤ 1 := by
        have h2 := Complex.abs_im_le_norm (z - x)
        rw [Metric.mem_ball, dist_eq_norm] at hz
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
        linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_exp, Real.norm_eq_abs, mul_assoc]
      gcongr
      have hre : (Complex.I * s * z).re = -(s * z.im) := by simp
      rw [hre]
      calc -(s * z.im) ≤ |s * z.im| := neg_le_abs _
        _ = |s| * |z.im| := abs_mul _ _
        _ ≤ a * 1 := by gcongr
        _ = a := mul_one _)
    (hψ.norm.mul_const _)
    (.of_forall fun s _ z _ ↦ by
      have h2 := (((hasDerivAt_id z).const_mul (Complex.I * s)).cexp).const_mul (ψ s)
      refine h2.congr_deriv ?_
      simp only [id_eq]
      ring)
  have hpw : TauCeti.paleyWienerFunction a ψ =
      fun z ↦ ∫ s in (-a)..a, ψ s * Complex.exp (Complex.I * s * z) :=
    funext fun z ↦ TauCeti.paleyWienerFunction_def _ _ _
  rw [hpw]
  exact key.2

/-- The series of `rieszFun θ` under the integral sign: a shift of the variable of the
exponential by `x - θ / π`. -/
private lemma hasSum_rieszCoeff_mul_cexp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (c : ℂ)
    (x : ℝ) {s : ℝ} (hs : s ∈ Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℤ ↦ (rieszCoeff θ n : ℂ) *
        (c * Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ))))
      (c * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
        Real.pi * (c * Complex.exp (Complex.I * s * x)) * Real.cos θ) := by
  have h := (hasSum_rieszFun h0 h1 (lam := s) hs).mul_left
    (c * Complex.exp (Complex.I * s * x) * Complex.exp (-(Complex.I * s * θ / Real.pi)))
  have hE : Complex.exp (-(Complex.I * s * θ / Real.pi)) *
      Complex.exp (Complex.I * s * θ / Real.pi) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hval : c * Complex.exp (Complex.I * s * x) *
        Complex.exp (-(Complex.I * s * θ / Real.pi)) * rieszFun θ s =
      c * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
        Real.pi * (c * Complex.exp (Complex.I * s * x)) * Real.cos θ := by
    unfold rieszFun
    linear_combination (c * Complex.exp (Complex.I * s * x) *
      (Complex.I * s * Real.sin θ - Real.pi * Real.cos θ)) * hE
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  have hsplit : Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * s * x) *
        Complex.exp (-(Complex.I * s * θ / Real.pi)) * Complex.exp (Complex.I * n * s) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  ring

/-- The Fourier series identity for `f ∈ PW^2`. -/
private lemma hasSum_rieszCoeff_of_memLp {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : IsExpTypeLE Real.pi f) (hL : MemLp (fun x : ℝ ↦ f x) 2)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (x : ℝ) :
    HasSum (fun n : ℤ ↦ (rieszCoeff θ n : ℂ) * f ((x + n - θ / Real.pi : ℝ) : ℂ))
      (deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ) := by
  have hpi := Real.pi_pos
  obtain ⟨ψ, hψ, rfl⟩ := ht.exists_paleyWienerFunction hf hpi.le hL
  have hle : -Real.pi ≤ Real.pi := by linarith
  have hψi : IntervalIntegrable ψ volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hψ.integrable one_le_two
  have hexp : ∀ z : ℂ, Continuous fun s : ℝ ↦ Complex.exp (Complex.I * s * z) := by
    intro z; fun_prop
  have hint : ∀ z : ℂ, IntervalIntegrable (fun s : ℝ ↦ ψ s * Complex.exp (Complex.I * s * z))
      volume (-Real.pi) Real.pi := fun z ↦ hψi.mul_continuousOn (hexp z).continuousOn
  have hi1 := intervalIntegrable_mul_I_mul_cexp hψi x
  have hder := hasDerivAt_paleyWienerFunction hpi.le hψi x
  have hsumn := hasSum_norm_rieszCoeff h0 h1
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun (n : ℤ) (s : ℝ) ↦ (rieszCoeff θ n : ℂ) *
      (ψ s * Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ))))
    (f := fun s ↦ ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
      Real.pi * (ψ s * Complex.exp (Complex.I * s * x)) * Real.cos θ)
    (fun n s ↦ ‖(rieszCoeff θ n : ℂ)‖ * ‖ψ s‖)
    (fun n ↦ ((hint _).const_mul _).def'.aestronglyMeasurable)
    (fun n ↦ Filter.Eventually.of_forall fun s _ ↦ by
      rw [norm_mul, norm_mul,
        show Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ) =
          ((s * (x + n - θ / Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    (Filter.Eventually.of_forall fun s _ ↦ hsumn.summable.mul_right _)
    (by
      simp_rw [tsum_mul_right]
      exact hψi.norm.const_mul _)
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hle] at hs
      exact hasSum_rieszCoeff_mul_cexp h0 h1 (ψ s) x ⟨hs.1.le, hs.2⟩)
  have hsum_eq : ∀ n : ℤ, (rieszCoeff θ n : ℂ) *
        TauCeti.paleyWienerFunction Real.pi ψ ((x + n - θ / Real.pi : ℝ) : ℂ) =
      ∫ s in (-Real.pi)..Real.pi, (rieszCoeff θ n : ℂ) *
        (ψ s * Complex.exp (Complex.I * s * ((x + n - θ / Real.pi : ℝ) : ℂ))) := by
    intro n
    rw [intervalIntegral.integral_const_mul, TauCeti.paleyWienerFunction_def]
  have hval : deriv (TauCeti.paleyWienerFunction Real.pi ψ) x * Real.sin θ -
        Real.pi * TauCeti.paleyWienerFunction Real.pi ψ x * Real.cos θ =
      ∫ s in (-Real.pi)..Real.pi,
        (ψ s * (Complex.I * s) * Complex.exp (Complex.I * s * x) * Real.sin θ -
          Real.pi * (ψ s * Complex.exp (Complex.I * s * x)) * Real.cos θ) := by
    rw [intervalIntegral.integral_sub (hi1.mul_const _) (((hint x).const_mul _).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, hder.deriv, TauCeti.paleyWienerFunction_def]
  rw [hval]
  exact hswap.congr_fun hsum_eq

/-! ### The two public statements -/

/-- The absolute values of the weights of Boas's series add up to `π`. -/
theorem hasSum_boas_weight {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasSum (fun n : ℤ ↦ Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2) Real.pi :=
  (hasSum_norm_rieszCoeff h0 h1).congr_fun fun n ↦ (norm_rieszCoeff θ n).symm

/-- **Boas's interpolation series** for `f` of exponential type at most `π` with restriction to `ℝ`
in `L²`. -/
theorem IsExpTypeLE.hasSum_boas_of_memLp_two {f : ℂ → ℂ} (ht : IsExpTypeLE Real.pi f)
    (hf : Differentiable ℂ f) (hL : MemLp (fun x : ℝ ↦ f x) 2)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (x : ℝ) :
    HasSum (fun n : ℤ ↦ ((-(-1) ^ n * Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2 : ℝ) : ℂ) *
        f ((x + n - θ / Real.pi : ℝ) : ℂ))
      (_root_.deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ) :=
  hasSum_rieszCoeff_of_memLp hf ht hL h0 h1 x

end AnalysisToolkit
