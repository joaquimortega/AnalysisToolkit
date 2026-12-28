/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Jacobi polynomials: values at `± 1` and maximum on `[-1, 1]`

`P_n^{(α,β)}` is Tau Ceti's `Polynomial.jacobi α β n`, in the normalization of Szegő,
`P_n^{(α,β)}(1) = (α + 1)_n / n!`.

## Main results

* `tendsto_eval_one_jacobi_div_rpow`: `P_n(1) / n ^ α → 1 / Γ(α + 1)`.
* `exists_eval_one_jacobi_bounds`, `exists_abs_eval_neg_one_jacobi_bounds`: `P_n(1)` is comparable
  to `n^α` for `α > -1`, and `|P_n(-1)|` to `n^β` for `β > -1`.
* `sonin_jacobi_le_eval_one`, `sonin_jacobi_le_eval_neg_one_of_mul_le`: bounds of Sonin's function
  `n (n + α + β + 1) P_n(x)² + (1 - x²) P_n'(x)²`.
* `abs_eval_jacobi_le_eval_one`: `|P_n(x)| ≤ P_n(1)` on `[-1, 1]` if `-1 < β ≤ α` and `-1/2 ≤ α`.
* `abs_eval_jacobi_le_abs_eval_neg_one`: `|P_n(x)| ≤ |P_n(-1)|` on `[-1, 1]` if `-1 < α ≤ β` and
  `-1/2 ≤ β`.
* `abs_eval_jacobi_le_eval_one_of_le_mul`, `abs_eval_jacobi_le_abs_eval_neg_one_of_mul_le`: the
  same on the part of `[-1, 1]` on one side of `(β - α) / (α + β + 1)`, without comparing `α` and
  `β`.

The maximum theorems follow from the monotonicity of Sonin's function, whose derivative is
`2 ((α + β + 1) x + α - β) P_n'(x)²` (G. Szegő, *Orthogonal polynomials*, §7.32). The values at
`± 1` are compared with powers of `n` through Euler's limit formula for `1 / Γ`.

**Provenance.** `FeketeSphere/Sphere/Jacobi/Basic.lean` of MR2726443 (same author, Apache-2.0), for
`(α, β) = (d/2, d/2 - 1)`; here for general parameters.
-/

public section

noncomputable section

open Set Filter Topology Polynomial

namespace AnalysisToolkit

/-! ### The values at `± 1` -/

/-- `(a + 1)_n / n!`, the value at `1` of `P_n^{(a, b)}`. -/
private def pochRatio (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (a + 1) / n.factorial

private lemma pochRatio_pos {a : ℝ} (ha : -1 < a) (n : ℕ) : 0 < pochRatio a n :=
  div_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)

private lemma pochRatio_succ (a : ℝ) (n : ℕ) :
    pochRatio a (n + 1) = pochRatio a n * ((a + 1 + n) / (n + 1)) := by
  rw [pochRatio, pochRatio, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

private lemma pochRatio_mono {a b : ℝ} (hb : -1 < b) (hab : b ≤ a) (n : ℕ) :
    pochRatio b n ≤ pochRatio a n := by
  induction n with
  | zero => simp [pochRatio]
  | succ n ih =>
    rw [pochRatio_succ, pochRatio_succ]
    refine mul_le_mul ih ?_ (div_nonneg (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity))
      (pochRatio_pos (by linarith) n).le
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Euler's limit formula for `1 / Γ`, in real form. -/
private lemma tendsto_pochRatio_div_rpow (a : ℝ) :
    Tendsto (fun n : ℕ ↦ pochRatio a n / (n : ℝ) ^ a) atTop (𝓝 (Real.Gamma (a + 1))⁻¹) := by
  rw [← Filter.tendsto_ofReal_iff]
  have h := Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial ((a + 1 : ℝ) : ℂ)
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv] at h
  refine h.congr fun n ↦ ?_
  have hp : (ascPochhammer ℂ n).eval ((a + 1 : ℝ) : ℂ) =
      (((ascPochhammer ℝ n).eval (a + 1) : ℝ) : ℂ) := by
    rw [← ascPochhammer_map Complex.ofRealHom]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) _
  rw [hp, pochRatio, Complex.ofReal_add a 1, Complex.ofReal_one, add_sub_cancel_right,
    ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow n.cast_nonneg,
    div_div, mul_comm (n.factorial : ℝ)]
  push_cast
  rfl

private lemma exists_pochRatio_bounds {a : ℝ} (ha : -1 < a) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ a ≤ pochRatio a n ∧ pochRatio a n ≤ C * (n : ℝ) ^ a := by
  have hG : (Real.Gamma (a + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := tendsto_pochRatio_div_rpow a
  obtain ⟨C, hC⟩ := h.bddAbove_range
  obtain ⟨B, hB⟩ := (h.inv₀ hG).bddAbove_range
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < pochRatio a n / (n : ℝ) ^ a := fun n hn ↦
    div_pos (pochRatio_pos ha n) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hB0 : 0 < B := (inv_pos.2 (hpos 1 le_rfl)).trans_le (hB ⟨1, rfl⟩)
  refine ⟨B⁻¹, C, inv_pos.2 hB0, fun n hn ↦ ?_⟩
  have hna : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  refine ⟨(le_div_iff₀ hna).1 ?_, (div_le_iff₀ hna).1 (hC ⟨n, rfl⟩)⟩
  exact inv_le_of_inv_le₀ (hpos n hn) (hB ⟨n, rfl⟩)

private lemma eval_one_jacobi_eq_pochRatio (α β : ℝ) (n : ℕ) :
    (jacobi α β n).eval 1 = pochRatio α n := by
  rw [eval_one_jacobi, ← eval_eq_smeval, pochRatio, Rat.smul_def]
  push_cast
  ring

private lemma abs_eval_neg_one_jacobi_eq_pochRatio (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    |(jacobi α β n).eval (-1)| = pochRatio β n := by
  have h : (jacobi α β n).eval (-1) = (-1) ^ n * pochRatio β n := by
    rw [eval_neg_one_jacobi, ← eval_eq_smeval, pochRatio, Rat.smul_def]
    push_cast
    ring
  rw [h, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (pochRatio_pos hβ n)]

/-- `P_n^{(α,β)}(1) = (α + 1)_n / n!`, with real numbers. -/
theorem eval_one_jacobi_eq_ascPochhammer_div (α β : ℝ) (n : ℕ) :
    (jacobi α β n).eval 1 = (ascPochhammer ℝ n).eval (α + 1) / n.factorial :=
  eval_one_jacobi_eq_pochRatio α β n

/-- `P_n^{(α,β)}(1) / n ^ α → 1 / Γ(α + 1)`, for all real `α`, `β`. -/
theorem tendsto_eval_one_jacobi_div_rpow (α β : ℝ) :
    Tendsto (fun n : ℕ ↦ (jacobi α β n).eval 1 / (n : ℝ) ^ α) atTop
      (𝓝 (Real.Gamma (α + 1))⁻¹) := by
  simpa only [eval_one_jacobi_eq_pochRatio] using tendsto_pochRatio_div_rpow α

/-- `P_n^{(α,β)}(1) > 0` for `α > -1`. -/
theorem eval_one_jacobi_pos {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    0 < (jacobi α β n).eval 1 := by
  rw [eval_one_jacobi_eq_pochRatio]
  exact pochRatio_pos hα n

/-- `P_n^{(d/2,d/2-1)}(1) > 0`, the case of the sphere `𝕊^d`. -/
theorem eval_one_jacobi_half_pos (d n : ℕ) :
    0 < (jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) n).eval 1 :=
  eval_one_jacobi_pos (neg_one_lt_zero.trans_le (by positivity)) _ n

/-- **Size at `1`**: `P_n^{(α,β)}(1)` is comparable to `n^α`, for `α > -1`. -/
theorem exists_eval_one_jacobi_bounds {α : ℝ} (hα : -1 < α) (β : ℝ) : ∃ c C : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ α ≤ (jacobi α β n).eval 1 ∧
      (jacobi α β n).eval 1 ≤ C * (n : ℝ) ^ α := by
  simpa only [eval_one_jacobi_eq_pochRatio] using exists_pochRatio_bounds hα

/-- **Size at `-1`**: `|P_n^{(α,β)}(-1)|` is comparable to `n^β`, for `β > -1`. -/
theorem exists_abs_eval_neg_one_jacobi_bounds (α : ℝ) {β : ℝ} (hβ : -1 < β) : ∃ c C : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ β ≤ |(jacobi α β n).eval (-1)| ∧
      |(jacobi α β n).eval (-1)| ≤ C * (n : ℝ) ^ β := by
  simpa only [abs_eval_neg_one_jacobi_eq_pochRatio α hβ] using exists_pochRatio_bounds hβ

/-- `|P_n^{(α,β)}(-1)| ≤ P_n^{(α,β)}(1)` for `-1 < β ≤ α`. -/
theorem abs_eval_neg_one_jacobi_le_eval_one {α β : ℝ} (hβ : -1 < β) (hαβ : β ≤ α) (n : ℕ) :
    |(jacobi α β n).eval (-1)| ≤ (jacobi α β n).eval 1 := by
  rw [abs_eval_neg_one_jacobi_eq_pochRatio α hβ, eval_one_jacobi_eq_pochRatio]
  exact pochRatio_mono hβ hαβ n

/-! ### Sonin's function -/

/-- The derivative of Sonin's function, from the differential equation. -/
private lemma hasDerivAt_sonin (α β : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ n * (n + α + β + 1) * (jacobi α β n).eval t ^ 2 +
        (1 - t ^ 2) * (jacobi α β n).derivative.eval t ^ 2)
      (2 * ((α + β + 1) * x + α - β) * (jacobi α β n).derivative.eval x ^ 2) x := by
  have ode := congrArg (Polynomial.eval x)
    (one_sub_X_sq_mul_derivative_derivative_jacobi α β n)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero] at ode
  have h0 := (jacobi α β n).hasDerivAt x
  have h1 := (jacobi α β n).derivative.hasDerivAt x
  have h := ((h0.pow 2).const_mul ((n : ℝ) * (n + α + β + 1))).add
    ((((hasDerivAt_id x).pow 2).const_sub 1).mul (h1.pow 2))
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.pow_apply]
  linear_combination (2 * (jacobi α β n).derivative.eval x) * ode

/-- Sonin's function at `x` is at most its value at `y` if `(α + β + 1) t + α - β` has the sign of
`x - y` between `x` and `y`. -/
private lemma sonin_le_of_sign (α β : ℝ) (n : ℕ) {x y : ℝ}
    (h : ∀ t ∈ uIcc x y, 0 ≤ (y - x) * ((α + β + 1) * t + α - β)) :
    n * (n + α + β + 1) * (jacobi α β n).eval x ^ 2 +
        (1 - x ^ 2) * (jacobi α β n).derivative.eval x ^ 2 ≤
      n * (n + α + β + 1) * (jacobi α β n).eval y ^ 2 +
        (1 - y ^ 2) * (jacobi α β n).derivative.eval y ^ 2 := by
  have hd := hasDerivAt_sonin α β n
  have hc : ∀ s : Set ℝ, ContinuousOn (fun t ↦ n * (n + α + β + 1) * (jacobi α β n).eval t ^ 2 +
      (1 - t ^ 2) * (jacobi α β n).derivative.eval t ^ 2) s := fun s t _ ↦
    (hd t).continuousAt.continuousWithinAt
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) (hc _)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        have h' := h t (Icc_subset_uIcc (interior_subset ht))
        have := nonneg_of_mul_nonneg_right h' (sub_pos.2 hxy)
        exact mul_nonneg (by linarith) (sq_nonneg _)
    exact hm (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy.le
  · rfl
  · have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y x) (hc _)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        have h' := h t (Icc_subset_uIcc' (interior_subset ht))
        have : (α + β + 1) * t + α - β ≤ 0 :=
          nonpos_of_mul_nonneg_right h' (sub_neg.2 hxy)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact hm (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy.le

/-- **Sonin's bound towards `-1`**: for `-1/2 ≤ β` and `x ∈ [-1, 1]` with
`(α + β + 1) x ≤ β - α`, `n (n + α + β + 1) P_n(x)² + (1 - x²) P_n'(x)²` is at most its value at
`-1`, which is `n (n + α + β + 1) P_n(-1)²`. In particular it bounds the derivative:
`(1 - x²) P_n'(x)² ≤ n (n + α + β + 1) P_n(-1)²`. -/
theorem sonin_jacobi_le_eval_neg_one_of_mul_le {α β : ℝ} (hβ : -1 / 2 ≤ β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (h : (α + β + 1) * x ≤ β - α) :
    n * (n + α + β + 1) * (jacobi α β n).eval x ^ 2 +
        (1 - x ^ 2) * (jacobi α β n).derivative.eval x ^ 2 ≤
      n * (n + α + β + 1) * (jacobi α β n).eval (-1) ^ 2 := by
  refine (sonin_le_of_sign α β n (y := -1) fun t ht ↦ ?_).trans_eq (by ring)
  rw [uIcc_of_ge hx.1] at ht
  have hg : (α + β + 1) * t + α - β ≤ 0 := by
    rcases le_total 0 (α + β + 1) with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_left ht.2 hs]
    · nlinarith [mul_le_mul_of_nonpos_left ht.1 hs]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.1]) hg

/-- **Sonin's bound on `[-1, 1]`**: for `-1 < β ≤ α` and `-1/2 ≤ α`,
`n (n + α + β + 1) P_n(x)² + (1 - x²) P_n'(x)²` is at most its value at `1`. In particular it
bounds the derivative: `(1 - x²) P_n'(x)² ≤ n (n + α + β + 1) P_n(1)²`. -/
theorem sonin_jacobi_le_eval_one {α β : ℝ} (hβ : -1 < β) (hαβ : β ≤ α) (hα : -1 / 2 ≤ α)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    n * (n + α + β + 1) * (jacobi α β n).eval x ^ 2 +
        (1 - x ^ 2) * (jacobi α β n).derivative.eval x ^ 2 ≤
      n * (n + α + β + 1) * (jacobi α β n).eval 1 ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jacobi_zero]
  have hK : (0 : ℝ) ≤ n * (n + α + β + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (by positivity) (by linarith)
  rcases le_or_gt 0 ((α + β + 1) * x + α - β) with hg | hg
  · refine (sonin_le_of_sign α β n (y := 1) fun t ht ↦ ?_).trans_eq (by ring)
    rw [uIcc_of_le hx.2] at ht
    refine mul_nonneg (by linarith [hx.2]) ?_
    rcases le_total 0 (α + β + 1) with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_left ht.1 hs]
    · nlinarith [mul_le_mul_of_nonpos_left ht.2 hs]
  · have hβ' : -1 / 2 ≤ β := by
      by_contra hc
      rcases le_total 0 (α + β + 1) with hs | hs
      · nlinarith [mul_le_mul_of_nonneg_left hx.1 hs]
      · nlinarith [mul_le_mul_of_nonpos_left hx.2 hs]
    refine (sonin_jacobi_le_eval_neg_one_of_mul_le hβ' n hx (by linarith)).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) hK)
    exact (abs_eval_neg_one_jacobi_le_eval_one hβ hαβ n).trans (le_abs_self _)

/-! ### The maximum theorems -/

/-- A bound of `|P_n(x)|` from a bound of Sonin's function. -/
private lemma abs_eval_le_of_sonin {α β : ℝ} {n : ℕ} (hK : (0 : ℝ) < n * (n + α + β + 1))
    {x M : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (h : n * (n + α + β + 1) * (jacobi α β n).eval x ^ 2 +
      (1 - x ^ 2) * (jacobi α β n).derivative.eval x ^ 2 ≤ n * (n + α + β + 1) * M ^ 2) :
    |(jacobi α β n).eval x| ≤ |M| := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 := mul_nonneg h1 (sq_nonneg ((jacobi α β n).derivative.eval x))
  exact sq_le_sq.1 (le_of_mul_le_mul_left (by linarith) hK)

private lemma eval_neg_jacobi (α β : ℝ) (n : ℕ) (x : ℝ) :
    (jacobi α β n).eval (-x) = (-1) ^ n * (jacobi β α n).eval x := by
  simpa [eval_comp, eval_smul] using congrArg (eval x) (jacobi_comp_neg_X α β n)

private lemma abs_eval_neg_jacobi (α β : ℝ) (n : ℕ) (x : ℝ) :
    |(jacobi α β n).eval (-x)| = |(jacobi β α n).eval x| := by
  rw [eval_neg_jacobi, abs_mul, abs_neg_one_pow, one_mul]

/-- **The maximum at `1`**: `|P_n^{(α,β)}(x)| ≤ P_n^{(α,β)}(1)` on `[-1, 1]`, for
`-1 < β ≤ α` and `-1/2 ≤ α`. The hypothesis `-1/2 ≤ α` cannot be weakened: for every
`-1 < α < -1/2` one has `P_2^{(α,α)}(1) < |P_2^{(α,α)}(0)|`. -/
theorem abs_eval_jacobi_le_eval_one {α β : ℝ} (hβ : -1 < β) (hαβ : β ≤ α) (hα : -1 / 2 ≤ α)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobi α β n).eval x| ≤ (jacobi α β n).eval 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jacobi_zero]
  have hK : (0 : ℝ) < n * (n + α + β + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by positivity) (by linarith)
  exact (abs_eval_le_of_sonin hK hx (sonin_jacobi_le_eval_one hβ hαβ hα n hx)).trans_eq
    (abs_of_pos (eval_one_jacobi_pos (by linarith) β n))

/-- **The maximum at `-1`** on a part of the interval: `|P_n^{(α,β)}(x)| ≤ |P_n^{(α,β)}(-1)|`
for `x ∈ [-1, 1]` with `(α + β + 1) x ≤ β - α`, if `-1 < α` and `-1/2 ≤ β`. -/
theorem abs_eval_jacobi_le_abs_eval_neg_one_of_mul_le {α β : ℝ} (hα : -1 < α) (hβ : -1 / 2 ≤ β)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h : (α + β + 1) * x ≤ β - α) :
    |(jacobi α β n).eval x| ≤ |(jacobi α β n).eval (-1)| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jacobi_zero]
  have hK : (0 : ℝ) < n * (n + α + β + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by positivity) (by linarith)
  exact abs_eval_le_of_sonin hK hx (sonin_jacobi_le_eval_neg_one_of_mul_le hβ n hx h)

/-- **The maximum at `-1`**: `|P_n^{(α,β)}(x)| ≤ |P_n^{(α,β)}(-1)|` on `[-1, 1]`, for
`-1 < α ≤ β` and `-1/2 ≤ β`. -/
theorem abs_eval_jacobi_le_abs_eval_neg_one {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β)
    (hβ : -1 / 2 ≤ β) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobi α β n).eval x| ≤ |(jacobi α β n).eval (-1)| := by
  have h := abs_eval_jacobi_le_eval_one hα hαβ hβ n (x := -x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [abs_eval_neg_jacobi] at h
  rw [abs_eval_neg_jacobi]
  exact h.trans (le_abs_self _)

/-- **The maximum at `1`** on a part of the interval: `|P_n^{(α,β)}(x)| ≤ P_n^{(α,β)}(1)` for
`x ∈ [-1, 1]` with `β - α ≤ (α + β + 1) x`, if `-1 < β` and `-1/2 ≤ α`. -/
theorem abs_eval_jacobi_le_eval_one_of_le_mul {α β : ℝ} (hβ : -1 < β) (hα : -1 / 2 ≤ α) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h : β - α ≤ (α + β + 1) * x) :
    |(jacobi α β n).eval x| ≤ (jacobi α β n).eval 1 := by
  have h := abs_eval_jacobi_le_abs_eval_neg_one_of_mul_le hβ hα n (x := -x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  rw [abs_eval_neg_jacobi, abs_eval_neg_jacobi] at h
  exact h.trans_eq (abs_of_pos (eval_one_jacobi_pos (by linarith) _ _))

/-- `cos (π - t) ≤ -1/d` for `0 ≤ t ≤ π/3` and `d ≥ 2`. -/
private theorem cos_pi_sub_le_neg_one_div_natCast {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 3) :
    Real.cos (Real.pi - t) ≤ -1 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht
  rw [Real.cos_pi_div_three] at h1
  have h2 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hd'
  rw [Real.cos_pi_sub, neg_div]
  linarith

end AnalysisToolkit
