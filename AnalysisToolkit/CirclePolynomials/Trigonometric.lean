/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.CirclePolynomials.Bernstein

/-!
# Bernstein's inequality for trigonometric polynomials, with the sharp constant

`IsTrigPolyLE n f` says that `f : ℝ → ℂ` is a trigonometric polynomial of degree at most `n`. Then
`‖f' t‖ ≤ n max ‖f‖`.

## Main results

* `norm_eval_derivative_add_norm_le`: **Malik's inequality** `‖q' z‖ + ‖N q z - z q' z‖ ≤ N M` on
  the unit circle, for a polynomial `q` of degree at most `N` bounded by `M` there.
* `IsTrigPolyLE.norm_deriv_le`: Bernstein's inequality.
* `isTrigPolyLE_iff`: the usual form `∑_{|k| ≤ n} c_k e^{ikt}`.
* `IsTrigPolyLE.add`, `neg`, `sub`, `const_mul`, `mul`, `pow`, `sum`, `prod`, `deriv`.

**Provenance.** `EquivalentNorms/TrigPoly.lean` of MR2418285 (same author, Apache-2.0), which had
the constant `9 n`. The sharp constant is obtained here from the sup norm Bernstein inequality of
`AnalysisToolkit.CirclePolynomials.Bernstein` through Malik's inequality.
-/

public section

open Metric Set Polynomial Complex
open scoped ComplexConjugate

namespace AnalysisToolkit

/-- The maximum principle for a polynomial on the closed unit disc. -/
private theorem norm_eval_le_of_norm_le_one {q : ℂ[X]} {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball q.differentiable.diffContOnCl (fun w hw ↦ hM w ?_) ?_
  · rw [frontier_ball _ one_ne_zero] at hw
    simpa using hw
  · rw [closure_ball _ one_ne_zero]
    simpa using hz

/-- If `‖a‖ ≥ 1` and `‖z‖ = 1`, then `Re (z / (z - a)) ≤ 1 / 2`. -/
private theorem re_div_sub_le_half {z a : ℂ} (hz : ‖z‖ = 1) (ha : 1 ≤ ‖a‖) :
    (z / (z - a)).re ≤ 1 / 2 := by
  rcases eq_or_ne (z - a) 0 with h | h
  · simp [h]
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have ha' : 1 ≤ a.re * a.re + a.im * a.im := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    exact one_le_pow₀ ha
  rw [div_re, ← add_div, div_le_iff₀ (normSq_pos.2 h), normSq_apply]
  simp only [sub_re, sub_im]
  nlinarith

/-- **Laguerre's step**: if all the zeros of `p`, of degree at most `N`, are outside the open unit
disc, then `‖p' z‖ ≤ ‖N p z - z p' z‖` on the unit circle. -/
private theorem norm_eval_derivative_le_of_roots {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N)
    (hr : ∀ a ∈ p.roots, 1 ≤ ‖a‖) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    ‖p.derivative.eval z‖ ≤ ‖N * p.eval z - z * p.derivative.eval z‖ := by
  set w := z * (p.derivative.eval z / p.eval z) with hw
  have hre : w.re ≤ N / 2 := by
    have h1 : w = (p.roots.map fun a ↦ z / (z - a)).sum := by
      rw [hw, (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz,
        ← Multiset.sum_map_mul_left]
      simp only [mul_one_div]
    have h2 : w.re = (p.roots.map fun a ↦ (z / (z - a)).re).sum := by
      rw [h1, ← coe_reAddGroupHom, map_multiset_sum, Multiset.map_map]
      rfl
    have h3 := Multiset.sum_le_card_nsmul (p.roots.map fun a ↦ (z / (z - a)).re) (1 / 2)
      fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact re_div_sub_le_half hz (hr a ha)
    rw [Multiset.card_map, nsmul_eq_mul] at h3
    have h4 : (p.roots.card : ℝ) ≤ N := by exact_mod_cast (card_roots' p).trans hp
    rw [h2]
    linarith
  have h5 : ‖w‖ ≤ ‖(N : ℂ) - w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, natCast_re, natCast_im]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h6 : (N : ℂ) * p.eval z - z * p.derivative.eval z = ((N : ℂ) - w) * p.eval z := by
    rw [hw]
    field_simp
  have h7 : ‖w‖ * ‖p.eval z‖ = ‖p.derivative.eval z‖ := by
    rw [← norm_mul, hw, mul_assoc, div_mul_cancel₀ _ hpz, norm_mul, hz, one_mul]
  rw [h6, norm_mul, ← h7]
  gcongr

/-- The reversed polynomial `q.reflect N` is `x ^ N q(x⁻¹)`. -/
private theorem eval_reflect_eq_eval_inv_mul_pow {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N)
    {x : ℂ} (hx : x ≠ 0) : (q.reflect N).eval x = q.eval x⁻¹ * x ^ N := by
  have hrdeg : (q.reflect N).natDegree ≤ N := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
    rw [coeff_reflect, revAt_eq_self_of_lt hk]
    exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk)
  have : Invertible x := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (RingHom.id ℂ) x N (q.reflect N) (by simpa using hrdeg)
  simp only [reflect_reflect, invOf_eq_inv, eval₂_id] at this
  exact this.symm

/-- The derivative of the reversed polynomial at `z⁻¹`. -/
private theorem eval_derivative_reflect_inv {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {z : ℂ}
    (hz0 : z ≠ 0) :
    (q.reflect N).derivative.eval z⁻¹ =
      z * z⁻¹ ^ N * (N * q.eval z - z * q.derivative.eval z) := by
  set r := q.reflect N with hr
  have heval (x : ℂ) (hx : x ≠ 0) : r.eval x = q.eval x⁻¹ * x ^ N :=
    eval_reflect_eq_eval_inv_mul_pow hq hx
  have h1 : HasDerivAt (fun x : ℂ ↦ r.eval x)
      (-(q.derivative.eval z) * z ^ 2 * z⁻¹ ^ N + q.eval z * (N * z⁻¹ ^ (N - 1))) z⁻¹ := by
    have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have h2 : HasDerivAt (fun x : ℂ ↦ q.eval x⁻¹ * x ^ N)
        (q.derivative.eval z * -(z⁻¹ ^ 2)⁻¹ * z⁻¹ ^ N +
          q.eval z * (N * z⁻¹ ^ (N - 1))) z⁻¹ := by
      have h3 : HasDerivAt (fun x : ℂ ↦ q.eval x⁻¹)
          (q.derivative.eval z * -(z⁻¹ ^ 2)⁻¹) z⁻¹ := by
        have h4 := q.hasDerivAt (z⁻¹)⁻¹
        have h5 := h4.comp z⁻¹ (hasDerivAt_inv hz')
        rwa [inv_inv] at h5
      have h6 := h3.mul (hasDerivAt_pow N z⁻¹)
      rwa [inv_inv] at h6
    have e : -(z⁻¹ ^ 2)⁻¹ = -z ^ 2 := by rw [inv_pow, inv_inv]
    rw [e] at h2
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [isOpen_ne.mem_nhds hz'] with x hx using heval x hx
  rw [(r.hasDerivAt z⁻¹).unique h1]
  rcases N with - | n
  · rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
    simp
  · have e : z * z⁻¹ ^ (n + 1) = z⁻¹ ^ n := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    rw [Nat.add_sub_cancel, e]
    linear_combination (-(q.derivative.eval z) * z) * e

/-- The bound `‖N q z - z q' z‖ ≤ N M`: it is the derivative of the reversed polynomial. -/
private theorem norm_natCast_mul_eval_sub_le {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖N * q.eval z - z * q.derivative.eval z‖ ≤ N * M := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  set r := q.reflect N with hr
  have hrdeg : r.natDegree ≤ N := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
    rw [hr, coeff_reflect, revAt_eq_self_of_lt hk]
    exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk)
  have hrM : ∀ x : Circle, ‖r.eval (x : ℂ)‖ ≤ M := by
    intro x
    have hx : (x : ℂ) ≠ 0 := x.coe_ne_zero
    rw [hr, eval_reflect_eq_eval_inv_mul_pow hq hx, norm_mul, norm_pow, Circle.norm_coe, one_pow,
      mul_one]
    exact hM _ (by rw [norm_inv, Circle.norm_coe, inv_one])
  have hder := norm_eval_derivative_le_of_forall_circle hrdeg hrM
    ⟨z⁻¹, by simp [Submonoid.unitSphere, hz]⟩
  -- the point of the circle is `z⁻¹`, as a complex number
  change ‖r.derivative.eval z⁻¹‖ ≤ N * M at hder
  rwa [hr, eval_derivative_reflect_inv hq hz0, norm_mul, norm_mul, norm_pow, norm_inv, hz, inv_one,
    one_pow, one_mul, one_mul] at hder

/-- **Malik's inequality**: if `q` has degree at most `N` and `‖q‖ ≤ M` on the unit circle, then
`‖q' z‖ + ‖N q z - z q' z‖ ≤ N M` there. -/
theorem norm_eval_derivative_add_norm_le {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖q.derivative.eval z‖ + ‖N * q.eval z - z * q.derivative.eval z‖ ≤ N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 norm_one)
  set g := N * q.eval z - z * q.derivative.eval z with hg
  have hgM : ‖g‖ ≤ N * M := norm_natCast_mul_eval_sub_le hq hM hz
  have key : ∀ t : ℝ, M < t → ‖q.derivative.eval z‖ + ‖g‖ ≤ N * t := by
    intro t ht
    have ht0 : 0 < t := hM0.trans_lt ht
    obtain ⟨u, hu, hug⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ g = ‖g‖ * u := by
      refine ⟨Complex.exp (g.arg * I), norm_exp_ofReal_mul_I _, ?_⟩
      exact (norm_mul_exp_arg_mul_I g).symm
    set c : ℂ := t * u with hc
    have hcn : ‖c‖ = t := by
      rw [hc, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg ht0.le]
    set p := q - C c with hp
    have hpd : p.natDegree ≤ N := (natDegree_sub_C (p := q) (a := c)).trans_le hq
    have hne : ∀ x : ℂ, ‖x‖ ≤ 1 → p.eval x ≠ 0 := by
      intro x hx h0
      rw [hp, eval_sub, eval_C, sub_eq_zero] at h0
      have := norm_eval_le_of_norm_le_one hM hx
      rw [h0, hcn] at this
      linarith
    have hroots : ∀ a ∈ p.roots, 1 ≤ ‖a‖ := by
      intro a ha
      by_contra h
      exact hne a (not_le.1 h).le (isRoot_of_mem_roots ha)
    have h := norm_eval_derivative_le_of_roots hpd hroots hz (hne z hz.le)
    have hd : p.derivative = q.derivative := by rw [hp, derivative_sub, derivative_C, sub_zero]
    have he : (N : ℂ) * p.eval z - z * q.derivative.eval z = ((‖g‖ - N * t : ℝ) : ℂ) * u := by
      rw [hp, eval_sub, eval_C, hc]
      push_cast
      linear_combination hug - hg
    have hNt : ‖g‖ ≤ N * t := hgM.trans (by gcongr)
    rw [hd, he, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)] at h
    linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using key (M + 1) (by linarith)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : (‖q.derivative.eval z‖ + ‖g‖) / N ≤ M :=
    le_of_forall_gt_imp_ge_of_dense fun t ht ↦ (div_le_iff₀' hN').2 (key t ht)
  exact (div_le_iff₀' hN').1 this

/-- `f` is a trigonometric polynomial of degree at most `n`: `f t = e^{-int} q (e^{it})` for a
polynomial `q` of degree at most `2 n`. -/
@[expose] def IsTrigPolyLE (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ 2 * n ∧
    ∀ t : ℝ, f t = Complex.exp (-(n * t * Complex.I)) * q.eval (Complex.exp (t * Complex.I))

namespace IsTrigPolyLE

variable {n m : ℕ} {f g : ℝ → ℂ}

/-- A constant is a trigonometric polynomial of every degree. -/
theorem const (n : ℕ) (c : ℂ) : IsTrigPolyLE n fun _ ↦ c := by
  refine ⟨.C c * .X ^ n, (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun t ↦ ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
  rw [show -(n * t * Complex.I) + n * (t * Complex.I) = 0 by ring, Complex.exp_zero, mul_one]

/-- A trigonometric polynomial of degree at most `n` has degree at most `m` if `n ≤ m`. -/
theorem mono (hf : IsTrigPolyLE n f) (h : n ≤ m) : IsTrigPolyLE m f := by
  obtain ⟨q, hq, hf⟩ := hf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨q * .X ^ k, ?_, fun t ↦ ?_⟩
  · exact Polynomial.natDegree_mul_le.trans
      (by have := Polynomial.natDegree_X_pow_le (R := ℂ) k; omega)
  · rw [hf t, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.exp_natCast_mul, mul_left_comm (Complex.exp _),
      ← Complex.exp_add, mul_comm (q.eval _)]
    congr 2
    push_cast
    ring

/-- The sum of two trigonometric polynomials of degree at most `n` has degree at most `n`. -/
theorem add (hf : IsTrigPolyLE n f) (hg : IsTrigPolyLE n g) : IsTrigPolyLE n (f + g) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨p + q, Polynomial.natDegree_add_le_of_degree_le hp hq, fun t ↦ ?_⟩
  rw [Pi.add_apply, hf t, hg t, Polynomial.eval_add, mul_add]

/-- The product of trigonometric polynomials of degrees at most `n` and `m` has degree at most
`n + m`. -/
theorem mul (hf : IsTrigPolyLE n f) (hg : IsTrigPolyLE m g) : IsTrigPolyLE (n + m) (f * g) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨p * q, Polynomial.natDegree_mul_le.trans (by omega), fun t ↦ ?_⟩
  rw [Pi.mul_apply, hf t, hg t, Polynomial.eval_mul, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A finite sum of trigonometric polynomials of degree at most `n` has degree at most `n`. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, IsTrigPolyLE n (F i)) :
    IsTrigPolyLE n fun t ↦ ∑ i ∈ s, F i t := by
  induction s using Finset.cons_induction with
  | empty => simpa using const n 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- The negative of a trigonometric polynomial of degree at most `n` has degree at most `n`. -/
theorem neg (hf : IsTrigPolyLE n f) : IsTrigPolyLE n (-f) := by
  obtain ⟨q, hq, hf⟩ := hf
  refine ⟨-q, (Polynomial.natDegree_neg q).trans_le hq, fun t ↦ ?_⟩
  rw [Pi.neg_apply, hf t, Polynomial.eval_neg, mul_neg]

/-- The difference of two trigonometric polynomials of degree at most `n` has degree at most `n`. -/
theorem sub (hf : IsTrigPolyLE n f) (hg : IsTrigPolyLE n g) : IsTrigPolyLE n (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- A constant multiple of a trigonometric polynomial of degree at most `n` has degree at most
`n`. -/
theorem const_mul (hf : IsTrigPolyLE n f) (c : ℂ) : IsTrigPolyLE n fun t ↦ c * f t := by
  have h := (const 0 c).mul hf
  rwa [zero_add] at h

/-- The `k`-th power of a trigonometric polynomial of degree at most `n` has degree at most
`k * n`. -/
theorem pow (hf : IsTrigPolyLE n f) (k : ℕ) : IsTrigPolyLE (k * n) (f ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact const 0 1
  | succ k ih =>
    rw [add_one_mul, pow_succ]
    exact ih.mul hf

/-- The product of trigonometric polynomials of degrees at most `n i` has degree at most
`∑ i, n i`. -/
theorem prod {ι : Type*} (s : Finset ι) {n : ι → ℕ} {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IsTrigPolyLE (n i) (F i)) : IsTrigPolyLE (∑ i ∈ s, n i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact const 0 1
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- The cosine is a trigonometric polynomial of degree at most `1`. -/
theorem cos : IsTrigPolyLE 1 fun t ↦ (Real.cos t : ℂ) := by
  refine ⟨.C (1 / 2) * (.X ^ 2 + 1), ?_, fun t ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le 2) (by simp)
  · have h1 : Complex.exp (-(t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [Nat.cast_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    linear_combination (-(Complex.exp (t * Complex.I)) / 2) * h1

/-- The sine is a trigonometric polynomial of degree at most `1`. -/
theorem sin : IsTrigPolyLE 1 fun t ↦ (Real.sin t : ℂ) := by
  refine ⟨.C (-Complex.I / 2) * (.X ^ 2 - 1), ?_, fun t ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · have h1 : Complex.exp (-(t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [Nat.cast_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    linear_combination (Complex.I * Complex.exp (t * Complex.I) / 2) * h1

/-- The derivative of `t ↦ e^{-int} q(e^{it})`. -/
private theorem hasDerivAt_exp_mul_eval (n : ℕ) (q : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(n * s * Complex.I)) *
        q.eval (Complex.exp (s * Complex.I)))
      (-(n * Complex.I) * (Complex.exp (-(n * t * Complex.I)) *
          q.eval (Complex.exp (t * Complex.I))) +
        Complex.exp (-(n * t * Complex.I)) *
          (q.derivative.eval (Complex.exp (t * Complex.I)) *
            (Complex.exp (t * Complex.I) * Complex.I))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(n * z * Complex.I)))
      (Complex.exp (-(n * t * Complex.I)) * -(n * Complex.I)) t := by
    have := (((hasDerivAt_id (t : ℂ)).const_mul (n : ℂ)).mul_const Complex.I).neg.cexp
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have := ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp
    simpa using this
  have h3 := (q.hasDerivAt (Complex.exp (t * Complex.I))).comp (t : ℂ) h2
  exact ((h1.mul h3).congr_deriv (by simp only [Function.comp_apply]; ring)).comp_ofReal

/-- A trigonometric polynomial is differentiable. -/
theorem differentiable (hf : IsTrigPolyLE n f) : Differentiable ℝ f := by
  obtain ⟨q, -, hf⟩ := hf
  rw [funext hf]
  exact fun t ↦ (hasDerivAt_exp_mul_eval n q t).differentiableAt

/-- **Bernstein's inequality** for trigonometric polynomials, with the sharp constant: a
trigonometric polynomial of degree at most `n` bounded by `M` has derivative bounded by `n M`. -/
theorem norm_deriv_le (hf : IsTrigPolyLE n f) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖deriv f t‖ ≤ n * M := by
  obtain ⟨q, hq, hf⟩ := hf
  have hexp : ∀ s : ℝ, ‖Complex.exp (-(n * s * Complex.I))‖ = 1 := by
    intro s
    rw [show -(n * s * Complex.I) = ((-(n * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M := by
    intro z hz
    have h := hM z.arg
    have hz' : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    rwa [hf, norm_mul, hexp, one_mul, hz'] at h
  set z := Complex.exp (t * Complex.I) with hz
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h := norm_eval_derivative_add_norm_le hq hcirc hz1
  have h2 : ‖2 * (z * q.derivative.eval z - n * q.eval z)‖ ≤ 2 * (n * M) := by
    have e : 2 * (z * q.derivative.eval z - n * q.eval z) =
        z * q.derivative.eval z - ((2 * n : ℕ) * q.eval z - z * q.derivative.eval z) := by
      push_cast
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul z, hz1, one_mul]
    refine h.trans_eq ?_
    push_cast
    ring
  rw [norm_mul, Complex.norm_ofNat] at h2
  have hd : deriv f t = Complex.exp (-(n * t * Complex.I)) *
      (Complex.I * (z * q.derivative.eval z - n * q.eval z)) := by
    rw [funext hf, (hasDerivAt_exp_mul_eval n q t).deriv, ← hz]
    ring
  rw [hd, norm_mul, norm_mul, hexp, Complex.norm_I, one_mul, one_mul]
  linarith

end IsTrigPolyLE

/-- Multiplying a polynomial of degree at most `2 n` in `e^{it}` by `e^{-int}` gives the sum over
the frequencies `-n, …, n`. -/
private lemma exp_mul_sum_range_eq (n : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    Complex.exp (-(n * t * Complex.I)) *
        ∑ j ∈ Finset.range (2 * n + 1), a j * Complex.exp (t * Complex.I) ^ j =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a (k + n).toNat * Complex.exp (k * t * Complex.I) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - n) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ hij
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨(k + n).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro j _
    rw [show ((j : ℤ) - n + n).toNat = j by omega, ← Complex.exp_natCast_mul, mul_left_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **The usual form** of a trigonometric polynomial: `f` has degree at most `n` if and only if
`f t = ∑_{|k| ≤ n} c_k e^{ikt}` for some coefficients `c`. -/
theorem isTrigPolyLE_iff {n : ℕ} {f : ℝ → ℂ} : IsTrigPolyLE n f ↔ ∃ c : ℤ → ℂ, ∀ t : ℝ,
    f t = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (k * t * Complex.I) := by
  constructor
  · rintro ⟨q, hq, hf⟩
    refine ⟨fun k ↦ q.coeff (k + n).toNat, fun t ↦ ?_⟩
    rw [hf, ← exp_mul_sum_range_eq n (fun j ↦ q.coeff j),
      Polynomial.eval_eq_sum_range' (n := 2 * n + 1) (by omega)]
  · rintro ⟨c, hf⟩
    refine ⟨∑ j ∈ Finset.range (2 * n + 1), .C (c (j - n)) * .X ^ j, ?_, fun t ↦ ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      simp only [Finset.mem_range] at hj
      omega
    · rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [exp_mul_sum_range_eq n (fun j ↦ c (j - n)), hf]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      rw [show (((k + n).toNat : ℕ) : ℤ) - n = k by omega]

/-- The derivative of a trigonometric polynomial of degree at most `n` has degree at most `n`. -/
theorem IsTrigPolyLE.deriv {n : ℕ} {f : ℝ → ℂ} (hf : IsTrigPolyLE n f) :
    IsTrigPolyLE n (_root_.deriv f) := by
  obtain ⟨c, hc⟩ := isTrigPolyLE_iff.1 hf
  refine isTrigPolyLE_iff.2 ⟨fun k ↦ c k * (k * Complex.I), fun t ↦ ?_⟩
  have h : ∀ k : ℤ, HasDerivAt (fun s : ℝ ↦ c k * Complex.exp (k * s * Complex.I))
      (c k * (k * Complex.I) * Complex.exp (k * t * Complex.I)) t := by
    intro k
    have h1 : HasDerivAt (fun z : ℂ ↦ (k : ℂ) * z * Complex.I) (k * Complex.I) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (k : ℂ)).mul_const Complex.I
    exact ((h1.cexp.const_mul (c k)).congr_deriv (by ring)).comp_ofReal
  rw [funext hc]
  exact (HasDerivAt.fun_sum fun k _ ↦ h k).deriv

end AnalysisToolkit
