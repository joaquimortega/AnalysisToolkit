/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import AnalysisToolkit.Sphere.Jacobi.Maximum

/-!
# The energy method for `P_n^{(d/2, d/2-1)}(cos θ)`

With `g² = sin (θ/2) ^ (d+1) cos (θ/2) ^ (d-1)` the function `u(θ) = g(θ) P_n(cos θ)` satisfies
`u'' + φ u = 0`. For `d = 1` the potential is constant, so that `u` is a sine. For `d ≥ 2` the
energy `u² + u'² / φ` is at most its value at one of the ends of an interval away from `0` and `π`,
which bounds `u` there by its size at the ends (Sonin's method). This is the step of Szegő's proof
of his estimate of the Jacobi polynomials (*Orthogonal polynomials*, Theorem 7.32.2).

## Main results

* `two_mul_add_one_mul_sin_half_mul_eval_cos_jacobi`: `P_n^{(1/2,-1/2)}(cos θ)` is a multiple of
  the Dirichlet kernel, and `abs_eval_jacobi_cos_mul_sin_half_le`.
* `sin_pow_mul_cos_pow_mul_sq_eval_cos_jacobi_le_max`: the two-end bound for `d ≥ 2`.

## Implementation notes

`g` itself does not appear: the energy is written as `g² (v² + z²/φ)` with `v = P_n(cos θ)` and
`z = v' + (g'/g) v`, so that only natural powers are differentiated. Instead of the point `θ₀`
where `φ'` changes sign, one uses that `φ' ≥ 0` at `θ` implies `φ' ≥ 0` before `θ`.

**Provenance.** `FeketeSphere/Sphere/Jacobi/Sonin.lean` of MR2726443 and the case `d = 1` of
`HarmonicEnsemble/Sphere/Jacobi.lean` of MR3550366 (same author, Apache-2.0).
-/

public section

noncomputable section

open Set Polynomial

namespace AnalysisToolkit

/-- `P_n^{(d/2, d/2-1)}`. -/
local notation "𝔓[" d ", " n "]" =>
  Polynomial.jacobi (((d : ℕ) : ℝ) / 2) (((d : ℕ) : ℝ) / 2 - 1) n

/-- The derivative of `sin (t/2)` is `cos (t/2) / 2`. -/
private lemma hasDerivAt_sin_half (θ : ℝ) :
    HasDerivAt (fun t => Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ :=
  ((hasDerivAt_id θ).div_const 2).sin.congr_deriv (by simp only [id_eq]; ring)

/-- The derivative of `cos (t/2)` is `-sin (t/2) / 2`. -/
private lemma hasDerivAt_cos_half (θ : ℝ) :
    HasDerivAt (fun t => Real.cos (t / 2)) (-(Real.sin (θ / 2) / 2)) θ :=
  ((hasDerivAt_id θ).div_const 2).cos.congr_deriv (by simp only [id_eq]; ring)

/-- The derivative of `p (cos t)` is `-sin t * p' (cos t)`. -/
private lemma hasDerivAt_eval_cos (p : ℝ[X]) (θ : ℝ) :
    HasDerivAt (fun t => p.eval (Real.cos t))
      (-Real.sin θ * p.derivative.eval (Real.cos θ)) θ :=
  ((p.hasDerivAt _).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

/-- `sin θ` and `cos θ` in terms of `sin (θ/2)` and `cos (θ/2)`, and
`sin² (θ/2) + cos² (θ/2) = 1`. -/
private lemma sin_cos_eq_half_angle (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ∧
      Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 ∧
      Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := by
  have h : θ = 2 * (θ / 2) := by ring
  refine ⟨?_, ?_, Real.sin_sq_add_cos_sq _⟩
  · conv_lhs => rw [h, Real.sin_two_mul]
  · conv_lhs => rw [h, Real.cos_two_mul']

/-- The differential equation of `P_n^{(d/2, d/2-1)}`, evaluated at a point. -/
private lemma jacobi_ode_half (d n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (𝔓[d, n]).derivative.derivative.eval x -
      (1 + (d + 1) * x) * (𝔓[d, n]).derivative.eval x +
      n * (n + d) * (𝔓[d, n]).eval x = 0 := by
  have h := congrArg (Polynomial.eval x) (one_sub_X_sq_mul_derivative_derivative_jacobi
    ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) n)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero] at h
  linear_combination h

/-- The energy `G (v² + z²/φ)` of the system `v' = z - w v`, `z' = -w z - φ v`, `G' = 2 w G`. -/
private lemma hasDerivAt_energy {G v z φ : ℝ → ℝ} {w p θ : ℝ}
    (hG : HasDerivAt G (2 * w * G θ) θ) (hv : HasDerivAt v (z θ - w * v θ) θ)
    (hz : HasDerivAt z (-w * z θ - φ θ * v θ) θ) (hφ : HasDerivAt φ p θ) (h0 : φ θ ≠ 0) :
    HasDerivAt (fun t => G t * (v t ^ 2 + z t ^ 2 / φ t))
      (-(G θ * p * (z θ / φ θ) ^ 2)) θ := by
  refine (hG.mul ((hv.pow 2).add ((hz.pow 2).div hφ h0))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  ring

/-- `φ = K - w' - w²` in closed form. -/
private lemma potential_identity (n d A B s k : ℝ) (hs : s ≠ 0) (hk : k ≠ 0)
    (h1 : s ^ 2 + k ^ 2 = 1) (hA : A = (d + 1) / 2) (hB : B = (d - 1) / 2) :
    n * (n + d) - (-(1 / 4) * (A / s ^ 2 + B / k ^ 2)) - ((A * k / s - B * s / k) / 2) ^ 2 =
      (n + d / 2) ^ 2 - (A ^ 2 - A) / 4 / s ^ 2 - (B ^ 2 - B) / 4 / k ^ 2 := by
  have h2 : (A * k / s - B * s / k) ^ 2 = A ^ 2 / s ^ 2 + B ^ 2 / k ^ 2 - (A + B) ^ 2 := by
    field_simp
    linear_combination (A ^ 2 * k ^ 2 + B ^ 2 * s ^ 2) * h1
  rw [div_pow, h2, hA, hB]
  ring

/-- The derivative of a potential of the form `N - a / (4 sin² (t/2)) - b / (4 cos² (t/2))`. -/
private lemma hasDerivAt_potential (N a b : ℝ) {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0)
    (hk : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (fun t => N - a / 4 / Real.sin (t / 2) ^ 2 - b / 4 / Real.cos (t / 2) ^ 2)
      ((a * Real.cos (θ / 2) ^ 4 - b * Real.sin (θ / 2) ^ 4) /
        (4 * Real.sin (θ / 2) ^ 3 * Real.cos (θ / 2) ^ 3)) θ := by
  refine ((((hasDerivAt_const θ (a / 4)).div ((hasDerivAt_sin_half θ).pow 2)
    (pow_ne_zero _ hs)).const_sub N).sub ((hasDerivAt_const θ (b / 4)).div
    ((hasDerivAt_cos_half θ).pow 2) (pow_ne_zero _ hk))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- The numerator of `φ'` changes sign at most once, from positive to negative. -/
private lemma potential_numerator_antitone {a b s s' k k' : ℝ} (ha : 0 ≤ a) (hs' : 0 ≤ s')
    (hs : s' ≤ s) (hk : 0 ≤ k) (hk' : k ≤ k') (h : 0 ≤ a * k ^ 4 - b * s ^ 4) :
    0 ≤ a * k' ^ 4 - b * s' ^ 4 := by
  have h1 : a * k ^ 4 ≤ a * k' ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hk' 4) ha
  rcases le_total b 0 with hb | hb
  · have h2 := mul_nonpos_of_nonpos_of_nonneg hb (pow_nonneg hs' 4)
    have h3 := mul_nonneg ha (pow_nonneg (hk.trans hk') 4)
    linarith
  · have h2 : b * s' ^ 4 ≤ b * s ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs' hs 4) hb
    linarith

/-- `g² = sin (t/2) ^ (d+1) cos (t/2) ^ (d-1)` with `d = m + 2`, where `u = g v`. -/
private def weight (m : ℕ) (t : ℝ) : ℝ := Real.sin (t / 2) ^ (m + 3) * Real.cos (t / 2) ^ (m + 1)

/-- The logarithmic derivative `g' / g`. -/
private def weightLogDeriv (m : ℕ) (t : ℝ) : ℝ :=
  ((m + 3) / 2 * Real.cos (t / 2) / Real.sin (t / 2) -
    (m + 1) / 2 * Real.sin (t / 2) / Real.cos (t / 2)) / 2

/-- `α² - 1/4`. -/
private def coeffSin (m : ℕ) : ℝ := ((m + 3) / 2) ^ 2 - (m + 3) / 2

/-- `β² - 1/4`. -/
private def coeffCos (m : ℕ) : ℝ := ((m + 1) / 2) ^ 2 - (m + 1) / 2

/-- The potential `φ` of the equation `u'' + φ u = 0`. -/
private def potential (m n : ℕ) (t : ℝ) : ℝ :=
  (n + (m + 2) / 2) ^ 2 - coeffSin m / 4 / Real.sin (t / 2) ^ 2 -
    coeffCos m / 4 / Real.cos (t / 2) ^ 2

/-- `u' / g`. -/
private def slope (m n : ℕ) (t : ℝ) : ℝ :=
  -Real.sin t * (𝔓[m + 2, n]).derivative.eval (Real.cos t) +
    weightLogDeriv m t * (𝔓[m + 2, n]).eval (Real.cos t)

/-- The energy `u² + u'² / φ`. -/
private def energy (m n : ℕ) (t : ℝ) : ℝ :=
  weight m t * ((𝔓[m + 2, n]).eval (Real.cos t) ^ 2 + slope m n t ^ 2 / potential m n t)

/-- `n² / 2 ≤ φ` away from the ends. -/
private lemma le_potential {m n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hs : ((m : ℝ) + 3) / n ≤ Real.sin (t / 2)) (hk : ((m : ℝ) + 3) / n ≤ Real.cos (t / 2)) :
    (n : ℝ) ^ 2 / 2 ≤ potential m n t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  have key : ∀ c x : ℝ, c ≤ (m + 2) ^ 2 / 4 → ((m : ℝ) + 3) / n ≤ x →
      c / 4 / x ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by
    intro c x hc hx
    have h0 : (0 : ℝ) < (m + 3) / n := by positivity
    have hx0 : 0 < x := h0.trans_le hx
    have h1 : (m : ℝ) + 3 ≤ x * n := (div_le_iff₀ hn').1 hx
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := key (coeffSin m) _ (by rw [coeffSin]; nlinarith) hs
  have h2 := key (coeffCos m) _ (by rw [coeffCos]; nlinarith) hk
  have h3 : (n : ℝ) ^ 2 ≤ (n + (m + 2) / 2) ^ 2 := pow_le_pow_left₀ hn'.le (by linarith) 2
  rw [potential]
  linarith [sq_nonneg (n : ℝ)]

/-- `(g²)' = 2 (g'/g) g²`. -/
private lemma hasDerivAt_weight {m : ℕ} {t : ℝ} (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (weight m) (2 * weightLogDeriv m t * weight m t) t := by
  refine (((hasDerivAt_sin_half t).pow (m + 3)).mul
    ((hasDerivAt_cos_half t).pow (m + 1))).congr_deriv ?_
  simp only [weightLogDeriv, weight, Pi.pow_apply, Nat.add_sub_cancel,
    show m + 3 - 1 = m + 2 from rfl, pow_succ]
  push_cast
  field_simp
  ring

/-- The derivative of `g'/g`. -/
private lemma hasDerivAt_weightLogDeriv {m : ℕ} {t : ℝ} (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (weightLogDeriv m) (-(1 / 4) * ((m + 3) / 2 / Real.sin (t / 2) ^ 2 +
      (m + 1) / 2 / Real.cos (t / 2) ^ 2)) t := by
  refine (((((hasDerivAt_cos_half t).const_mul (((m : ℝ) + 3) / 2)).div
    (hasDerivAt_sin_half t) hs).sub (((hasDerivAt_sin_half t).const_mul
    (((m : ℝ) + 1) / 2)).div (hasDerivAt_cos_half t) hk)).div_const 2).congr_deriv ?_
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  field_simp
  linear_combination (-(4 * ((m : ℝ) + 3) * Real.cos (t / 2) ^ 2) -
    4 * ((m : ℝ) + 1) * Real.sin (t / 2) ^ 2) * h1

/-- The equation `u'' + φ u = 0`, written for `u' / g`. -/
private lemma hasDerivAt_slope {m n : ℕ} {t : ℝ} (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (slope m n) (-weightLogDeriv m t * slope m n t -
      potential m n t * (𝔓[m + 2, n]).eval (Real.cos t)) t := by
  set p := 𝔓[m + 2, n] with hp
  have hz : slope m n = fun t => -Real.sin t * p.derivative.eval (Real.cos t) +
      weightLogDeriv m t * p.eval (Real.cos t) := rfl
  rw [hz]
  refine (((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_eval_cos p.derivative t)).add
    ((hasDerivAt_weightLogDeriv hs hk).mul (hasDerivAt_eval_cos p t))).congr_deriv ?_
  obtain ⟨hsin, hcos, h1⟩ := sin_cos_eq_half_angle t
  have hS : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have hwS : 2 * weightLogDeriv m t * Real.sin t = 1 + (m + 2) * Real.cos t := by
    have h2 : 2 * weightLogDeriv m t * (2 * Real.sin (t / 2) * Real.cos (t / 2)) =
        (m + 3) * Real.cos (t / 2) ^ 2 - (m + 1) * Real.sin (t / 2) ^ 2 := by
      rw [weightLogDeriv]
      field_simp
    rw [hsin, h2, hcos]
    linear_combination h1
  have ode := jacobi_ode_half (m + 2) n (Real.cos t)
  rw [← hp] at ode
  push_cast at ode
  have hpot : potential m n t = n * (n + (m + 2)) -
      (-(1 / 4) * ((m + 3) / 2 / Real.sin (t / 2) ^ 2 +
        (m + 1) / 2 / Real.cos (t / 2) ^ 2)) - weightLogDeriv m t ^ 2 :=
    (potential_identity n (m + 2) _ _ _ _ hs hk h1 (by ring) (by ring)).symm
  rw [hpot]
  simp only [Pi.neg_apply]
  linear_combination ode + p.derivative.derivative.eval (Real.cos t) * hS -
    p.derivative.eval (Real.cos t) * hwS

/-- `E' = -g² φ' (u'/(g φ))²`. -/
private lemma hasDerivAt_energy_jacobiPoly {m n : ℕ} {t : ℝ} (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) (h0 : potential m n t ≠ 0) :
    HasDerivAt (energy m n) (-(weight m t *
      ((coeffSin m * Real.cos (t / 2) ^ 4 - coeffCos m * Real.sin (t / 2) ^ 4) /
        (4 * Real.sin (t / 2) ^ 3 * Real.cos (t / 2) ^ 3)) *
      (slope m n t / potential m n t) ^ 2)) t := by
  have hv : HasDerivAt (fun t => (𝔓[m + 2, n]).eval (Real.cos t))
      (slope m n t - weightLogDeriv m t * (𝔓[m + 2, n]).eval (Real.cos t)) t :=
    (hasDerivAt_eval_cos _ t).congr_deriv (by rw [slope]; ring)
  exact hasDerivAt_energy (hasDerivAt_weight hs hk) hv (hasDerivAt_slope hs hk)
    (hasDerivAt_potential _ (coeffSin m) (coeffCos m) hs hk) h0

/-- The energy is comparable with the bound of Sonin's function on `[-1, 1]`. -/
private lemma energy_le {m n : ℕ} (hn : 1 ≤ n) (hmn : (m : ℝ) + 3 ≤ n) {t M : ℝ}
    (hs : ((m : ℝ) + 3) / n ≤ Real.sin (t / 2)) (hk : ((m : ℝ) + 3) / n ≤ Real.cos (t / 2))
    (hS : (1 - Real.cos t ^ 2) * (𝔓[m + 2, n]).derivative.eval (Real.cos t) ^ 2 ≤
      n * (n + (m + 2 : ℕ)) * M ^ 2)
    (hv : |(𝔓[m + 2, n]).eval (Real.cos t)| ≤ |M|) :
    energy m n t ≤ 11 * (weight m t * M ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < (m + 3) / n := by positivity
  have hs0 : 0 < Real.sin (t / 2) := h0.trans_le hs
  have hk0 : 0 < Real.cos (t / 2) := h0.trans_le hk
  have hφ := le_potential hn hs hk
  have hφ0 : 0 < potential m n t :=
    (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 2).trans_le hφ
  have hv2 : (𝔓[m + 2, n]).eval (Real.cos t) ^ 2 ≤ M ^ 2 := sq_le_sq.2 hv
  have hw : weightLogDeriv m t ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
    have key : ∀ c x y : ℝ, 0 ≤ c → c ≤ (m + 3) / 2 → ((m : ℝ) + 3) / n ≤ x → 0 ≤ y →
        y ≤ 1 → 0 ≤ c * y / x ∧ c * y / x ≤ n / 2 := by
      intro c x y hc0 hc hx hy0 hy1
      have hx0 : 0 < x := h0.trans_le hx
      have h1 : (m : ℝ) + 3 ≤ x * n := (div_le_iff₀ hn').1 hx
      refine ⟨div_nonneg (mul_nonneg hc0 hy0) hx0.le, ?_⟩
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_of_le_one_right hc0 hy1]
    have h1 := key ((m + 3) / 2) _ _ (by positivity) le_rfl hs hk0.le (Real.cos_le_one _)
    have h2 := key ((m + 1) / 2) _ _ (by positivity) (by linarith) hk hs0.le (Real.sin_le_one _)
    have h3 : |weightLogDeriv m t| ≤ n / 2 := by
      rw [abs_le, weightLogDeriv]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    linarith
  have hd : (Real.sin t * (𝔓[m + 2, n]).derivative.eval (Real.cos t)) ^ 2 ≤
      2 * n ^ 2 * M ^ 2 := by
    have h1 := hS
    rw [← Real.sin_sq, ← mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg M))
    push_cast
    linarith [mul_le_mul_of_nonneg_left (show (m : ℝ) + 2 ≤ n by linarith) hn'.le]
  have hz : slope m n t ^ 2 ≤ 5 * n ^ 2 * M ^ 2 := by
    have h1 : (weightLogDeriv m t * (𝔓[m + 2, n]).eval (Real.cos t)) ^ 2 ≤
        n ^ 2 / 4 * M ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hw hv2 (sq_nonneg _) (by positivity)
    have h2 := add_sq_le
      (a := Real.sin t * (𝔓[m + 2, n]).derivative.eval (Real.cos t) * -1)
      (b := weightLogDeriv m t * (𝔓[m + 2, n]).eval (Real.cos t))
    rw [mul_neg_one, neg_sq, ← neg_mul] at h2
    have h3 := mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg M)
    rw [slope]
    linarith
  have hzφ : slope m n t ^ 2 / potential m n t ≤ 10 * M ^ 2 := by
    rw [div_le_iff₀ hφ0]
    have h1 := mul_le_mul_of_nonneg_left hφ (by positivity : (0 : ℝ) ≤ 10 * M ^ 2)
    linarith
  have hG : 0 ≤ weight m t := mul_nonneg (pow_nonneg hs0.le _) (pow_nonneg hk0.le _)
  rw [energy]
  exact (mul_le_mul_of_nonneg_left (add_le_add hv2 hzφ) hG).trans_eq (by ring)

/-- Where `φ' ≥ 0` the energy decreases and where `φ' ≤ 0` it increases, hence on `[θ₁, θ₂]` it
is at most its value at one of the ends. -/
private lemma energy_le_max_endpoints {m n : ℕ} {θ₁ θ₂ θ : ℝ} (hθ : θ ∈ Icc θ₁ θ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi) (hφ0 : ∀ t ∈ Icc θ₁ θ₂, 0 < potential m n t) :
    energy m n θ ≤ max (energy m n θ₁) (energy m n θ₂) := by
  have := Real.pi_pos
  have hpos : ∀ t ∈ Icc θ₁ θ₂, 0 < Real.sin (t / 2) ∧ 0 < Real.cos (t / 2) := fun t ht =>
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hE : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt (energy m n) (-(weight m t *
      ((coeffSin m * Real.cos (t / 2) ^ 4 - coeffCos m * Real.sin (t / 2) ^ 4) /
        (4 * Real.sin (t / 2) ^ 3 * Real.cos (t / 2) ^ 3)) *
      (slope m n t / potential m n t) ^ 2)) t := fun t ht =>
    hasDerivAt_energy_jacobiPoly (hpos t ht).1.ne' (hpos t ht).2.ne' (hφ0 t ht).ne'
  have hG0 : ∀ t ∈ Icc θ₁ θ₂, 0 ≤ weight m t := fun t ht =>
    mul_nonneg (pow_nonneg (hpos t ht).1.le _) (pow_nonneg (hpos t ht).2.le _)
  have ha0 : 0 ≤ coeffSin m := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [coeffSin]
    nlinarith
  have hsign : ∀ t ∈ Icc θ₁ θ₂, ∀ t' ∈ Icc θ₁ θ₂, t' ≤ t →
      0 ≤ coeffSin m * Real.cos (t / 2) ^ 4 - coeffCos m * Real.sin (t / 2) ^ 4 →
      0 ≤ coeffSin m * Real.cos (t' / 2) ^ 4 - coeffCos m * Real.sin (t' / 2) ^ 4 := by
    intro t ht t' ht' hle h
    refine potential_numerator_antitone ha0 (hpos t' ht').1.le ?_ (hpos t ht).2.le ?_ h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht'.1]) (by linarith [ht.2])
        (by linarith)
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht'.1]) (by linarith [ht.2])
        (by linarith)
  have hden : ∀ t ∈ Icc θ₁ θ₂, 0 < 4 * Real.sin (t / 2) ^ 3 * Real.cos (t / 2) ^ 3 :=
    fun t ht => by
      obtain ⟨hs0, hk0⟩ := hpos t ht
      positivity
  have hcont : ContinuousOn (energy m n) (Icc θ₁ θ₂) := fun t ht =>
    (hE t ht).continuousAt.continuousWithinAt
  have hleft : 0 ≤ coeffSin m * Real.cos (θ / 2) ^ 4 - coeffCos m * Real.sin (θ / 2) ^ 4 →
      energy m n θ ≤ energy m n θ₁ := by
    intro h
    have hsub : Icc θ₁ θ ⊆ Icc θ₁ θ₂ := Icc_subset_Icc_right hθ.2
    have hanti : AntitoneOn (energy m n) (Icc θ₁ θ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont.mono hsub)
        (fun t ht => (hE t (hsub (interior_subset ht))).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      refine neg_nonpos.2 (mul_nonneg (mul_nonneg (hG0 t (hsub ht')) (div_nonneg ?_
        (hden t (hsub ht')).le)) (sq_nonneg _))
      exact hsign θ hθ t (hsub ht') ht'.2 h
    exact hanti (left_mem_Icc.2 hθ.1) (right_mem_Icc.2 hθ.1) hθ.1
  have hright : coeffSin m * Real.cos (θ / 2) ^ 4 - coeffCos m * Real.sin (θ / 2) ^ 4 < 0 →
      energy m n θ ≤ energy m n θ₂ := by
    intro h
    have hsub : Icc θ θ₂ ⊆ Icc θ₁ θ₂ := Icc_subset_Icc_left hθ.1
    have hmono : MonotoneOn (energy m n) (Icc θ θ₂) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont.mono hsub)
        (fun t ht => (hE t (hsub (interior_subset ht))).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      refine neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (hG0 t (hsub ht')) (div_nonpos_of_nonpos_of_nonneg ?_ (hden t (hsub ht')).le))
        (sq_nonneg _))
      by_contra hc
      exact h.not_ge (hsign t (hsub ht') θ hθ ht'.1 (le_of_not_ge hc))
    exact hmono (left_mem_Icc.2 hθ.2) (right_mem_Icc.2 hθ.2) hθ.2
  rcases lt_or_ge (coeffSin m * Real.cos (θ / 2) ^ 4 - coeffCos m * Real.sin (θ / 2) ^ 4) 0
    with h | h
  · exact (hright h).trans (le_max_right _ _)
  · exact (hleft h).trans (le_max_left _ _)

/-- Sonin's method for `d = m + 2`: on `[θ₁, θ₂]` the energy is at most the larger of its values at
the ends, and at `θᵢ` it is at most `11 sin (θᵢ/2) ^ (m+3) cos (θᵢ/2) ^ (m+1) Mᵢ²`, if `Mᵢ` bounds
`P_n` and, in the sense of `h₁`, `h₂`, its derivative at `cos θᵢ`. -/
private lemma sq_eval_jacobi_cos_le_max_endpoints (m n : ℕ) {θ₁ θ₂ θ M₁ M₂ : ℝ} (hθ : θ ∈ Icc θ₁ θ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi)
    (hsn : ((m : ℝ) + 3) / n ≤ Real.sin (θ₁ / 2)) (hkn : ((m : ℝ) + 3) / n ≤ Real.cos (θ₂ / 2))
    (hn : 1 ≤ n)
    (h₁ : (1 - Real.cos θ₁ ^ 2) * (𝔓[m + 2, n]).derivative.eval (Real.cos θ₁) ^ 2 ≤
      n * (n + (m + 2 : ℕ)) * M₁ ^ 2)
    (h₁' : |(𝔓[m + 2, n]).eval (Real.cos θ₁)| ≤ |M₁|)
    (h₂ : (1 - Real.cos θ₂ ^ 2) * (𝔓[m + 2, n]).derivative.eval (Real.cos θ₂) ^ 2 ≤
      n * (n + (m + 2 : ℕ)) * M₂ ^ 2)
    (h₂' : |(𝔓[m + 2, n]).eval (Real.cos θ₂)| ≤ |M₂|) :
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
        (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤
      11 * max (Real.sin (θ₁ / 2) ^ (m + 3) * Real.cos (θ₁ / 2) ^ (m + 1) * M₁ ^ 2)
        (Real.sin (θ₂ / 2) ^ (m + 3) * Real.cos (θ₂ / 2) ^ (m + 1) * M₂ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h12 : θ₁ ≤ θ₂ := hθ.1.trans hθ.2
  have hbounds : ∀ t ∈ Icc θ₁ θ₂, ((m : ℝ) + 3) / n ≤ Real.sin (t / 2) ∧
      ((m : ℝ) + 3) / n ≤ Real.cos (t / 2) := by
    intro t ht
    refine ⟨hsn.trans ?_, hkn.trans ?_⟩
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
        (by linarith [ht.1])
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
        (by linarith [ht.2])
  have hmn : (m : ℝ) + 3 ≤ n := by
    have h := (hbounds θ hθ).1.trans (Real.sin_le_one _)
    rwa [div_le_one hn'] at h
  have h0 : (0 : ℝ) < (m + 3) / n := by positivity
  have hφ0 : ∀ t ∈ Icc θ₁ θ₂, 0 < potential m n t := fun t ht =>
    (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 2).trans_le
      (le_potential hn (hbounds t ht).1 (hbounds t ht).2)
  have hG0 : 0 ≤ weight m θ :=
    mul_nonneg (pow_nonneg ((h0.trans_le (hbounds θ hθ).1).le) _)
      (pow_nonneg ((h0.trans_le (hbounds θ hθ).2).le) _)
  have hlow : weight m θ * (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤ energy m n θ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) (hφ0 θ hθ).le)) hG0
  have hend : ∀ t ∈ Icc θ₁ θ₂, ∀ M : ℝ,
      (1 - Real.cos t ^ 2) * (𝔓[m + 2, n]).derivative.eval (Real.cos t) ^ 2 ≤
        n * (n + (m + 2 : ℕ)) * M ^ 2 →
      |(𝔓[m + 2, n]).eval (Real.cos t)| ≤ |M| →
      energy m n t ≤ 11 * (weight m t * M ^ 2) := fun t ht M hS hv =>
    energy_le hn hmn (hbounds t ht).1 (hbounds t ht).2 hS hv
  change weight m θ * _ ≤ 11 * max (weight m θ₁ * M₁ ^ 2) (weight m θ₂ * M₂ ^ 2)
  refine hlow.trans ((energy_le_max_endpoints hθ hθ₁ hθ₂ hφ0).trans ?_)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 11)]
  exact max_le_max (hend θ₁ (left_mem_Icc.2 h12) M₁ h₁ h₁')
    (hend θ₂ (right_mem_Icc.2 h12) M₂ h₂ h₂')

/-! ### The two-end bound for `d = m + 2` -/

/-- `cos (π - t) ≤ -1/d` for `0 ≤ t ≤ π/3` and `d ≥ 2`. -/
private lemma cos_pi_sub_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 3) :
    Real.cos (Real.pi - t) ≤ -1 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht
  rw [Real.cos_pi_div_three] at h1
  have h2 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hd'
  rw [Real.cos_pi_sub, neg_div]
  linarith

/-- The derivative of `P_n^{(d/2, d/2-1)}` is controlled by `P_n(1)`. -/
private lemma deriv_half_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) * (𝔓[d, n]).derivative.eval x ^ 2 ≤ n * (n + d) * (𝔓[d, n]).eval 1 ^ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := sonin_jacobi_le_eval_one (α := (d : ℝ) / 2) (β := (d : ℝ) / 2 - 1)
    (by linarith) (by linarith) (by linarith) n hx
  rw [show (n : ℝ) + (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) + 1 = n + d by ring] at h
  have h0 : 0 ≤ (n : ℝ) * (n + d) * (𝔓[d, n]).eval x ^ 2 := by positivity
  linarith

/-- For `x ≤ -1/d`, `P_n^{(d/2, d/2-1)}` and its derivative are controlled by `P_n(-1)`. -/
private lemma abs_eval_and_deriv_half_le_neg_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ}
    (hx : -1 ≤ x) (hx' : x ≤ -1 / d) :
    |(𝔓[d, n]).eval x| ≤ |(𝔓[d, n]).eval (-1)| ∧
      (1 - x ^ 2) * (𝔓[d, n]).derivative.eval x ^ 2 ≤ n * (n + d) * (𝔓[d, n]).eval (-1) ^ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < d)).1 hx'
  have hmem : x ∈ Icc (-1 : ℝ) 1 := ⟨hx, by nlinarith⟩
  have hc : ((d : ℝ) / 2 + ((d : ℝ) / 2 - 1) + 1) * x ≤ (d : ℝ) / 2 - 1 - (d : ℝ) / 2 := by
    linarith
  refine ⟨abs_eval_jacobi_le_abs_eval_neg_one_of_mul_le (by linarith) (by linarith) n hmem hc, ?_⟩
  have h := sonin_jacobi_le_eval_neg_one_of_mul_le (α := (d : ℝ) / 2) (β := (d : ℝ) / 2 - 1)
    (by linarith) n hmem hc
  rw [show (n : ℝ) + (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) + 1 = n + d by ring] at h
  have h0 : 0 ≤ (n : ℝ) * (n + d) * (𝔓[d, n]).eval x ^ 2 := by positivity
  linarith

/-- **Sonin's method for `P_n^{(d/2, d/2-1)}`**, `d = m + 2`: for `n ≥ 3 (m + 3)`, `c = π (m + 3)`
and `c/n ≤ θ ≤ π - c/n`, the weighted square
`sin (θ/2) ^ (d+1) cos (θ/2) ^ (d-1) P_n(cos θ)²` is at most `11` times the larger of its values at
`c/n` and `π - c/n`, with `P_n(1)²` and `P_n(-1)²` in place of the value of `P_n²`. -/
theorem sin_pow_mul_cos_pow_mul_sq_eval_cos_jacobi_le_max {m n : ℕ} {θ : ℝ}
    (hn : 3 * (m + 3) ≤ n) (h1 : Real.pi * (m + 3) / n ≤ θ)
    (h2 : θ ≤ Real.pi - Real.pi * (m + 3) / n) :
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
        (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤
      11 * max
        (Real.sin (Real.pi * (m + 3) / n / 2) ^ (m + 3) *
          Real.cos (Real.pi * (m + 3) / n / 2) ^ (m + 1) * (𝔓[m + 2, n]).eval 1 ^ 2)
        (Real.sin ((Real.pi - Real.pi * (m + 3) / n) / 2) ^ (m + 3) *
          Real.cos ((Real.pi - Real.pi * (m + 3) / n) / 2) ^ (m + 1) *
          (𝔓[m + 2, n]).eval (-1) ^ 2) := by
  set c : ℝ := Real.pi * (m + 3) with hc
  have hpi := Real.pi_pos
  have hn1 : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcn : 0 < c / n := div_pos (by positivity) hn'
  have hcn3 : c / n ≤ Real.pi / 3 := by
    have h3 : (3 : ℝ) * (m + 3) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', hc]
    have := mul_le_mul_of_nonneg_left h3 hpi.le
    linarith
  have hx₂ := cos_pi_sub_le (d := m + 2) (by omega) hcn.le hcn3
  have hend₁ : Real.cos (c / n) ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have h3 : ((m : ℝ) + 3) / n = 2 / Real.pi * (c / n / 2) := by
    rw [hc]
    field_simp
  have hsn : ((m : ℝ) + 3) / n ≤ Real.sin (c / n / 2) := by
    rw [h3]
    exact Real.mul_le_sin (by linarith) (by linarith)
  have hkn : ((m : ℝ) + 3) / n ≤ Real.cos ((Real.pi - c / n) / 2) := by
    rw [h3, show (Real.pi - c / n) / 2 = Real.pi / 2 - c / n / 2 by ring, Real.cos_pi_div_two_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)
  have hneg := abs_eval_and_deriv_half_le_neg_one (d := m + 2) (by omega) n
    (Real.neg_one_le_cos _) hx₂
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  have hpos : |(𝔓[m + 2, n]).eval (Real.cos (c / n))| ≤ (𝔓[m + 2, n]).eval 1 := by
    push_cast
    exact abs_eval_jacobi_le_eval_one (by linarith) (by linarith) (by linarith) n hend₁
  exact sq_eval_jacobi_cos_le_max_endpoints m n (θ := θ) (θ₁ := c / n) (θ₂ := Real.pi - c / n)
    (M₁ := (𝔓[m + 2, n]).eval 1) (M₂ := (𝔓[m + 2, n]).eval (-1))
    ⟨h1, h2⟩ hcn (by linarith) hsn hkn hn1 (deriv_half_le_one (by omega) n hend₁)
    (hpos.trans (le_abs_self _)) hneg.2 hneg.1

/-! ### The case `d = 1`: the Dirichlet kernel -/

/-- For `u = sin (t/2) P_n^{(1/2,-1/2)}(cos t)`, `u'' = -(n + 1/2)² u`. -/
private lemma hasDerivAt_deriv_sin_half_mul_eval (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (t / 2) / 2 * (𝔓[1, n]).eval (Real.cos t) +
        Real.sin (t / 2) * (-Real.sin t * (𝔓[1, n]).derivative.eval (Real.cos t)))
      (-((n + 1 / 2) ^ 2) * (Real.sin (t / 2) * (𝔓[1, n]).eval (Real.cos t))) t := by
  set p := 𝔓[1, n] with hp
  have h := (((hasDerivAt_cos_half t).div_const 2).mul (hasDerivAt_eval_cos p t)).add
    ((hasDerivAt_sin_half t).mul
      ((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_eval_cos p.derivative t)))
  refine h.congr_deriv ?_
  have ode := jacobi_ode_half 1 n (Real.cos t)
  rw [← hp] at ode
  push_cast at ode
  obtain ⟨hs, hc, h1⟩ := sin_cos_eq_half_angle t
  have hS : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have hk : Real.cos (t / 2) * Real.sin t = Real.sin (t / 2) * (1 + Real.cos t) := by
    rw [hs, hc]
    linear_combination (Real.sin (t / 2)) * h1
  simp only [Pi.neg_apply, Pi.mul_apply]
  linear_combination Real.sin (t / 2) * ode - p.derivative.eval (Real.cos t) * hk +
    Real.sin (t / 2) * p.derivative.derivative.eval (Real.cos t) * hS

/-- `P_n^{(1/2,-1/2)}(cos θ)` is a multiple of the Dirichlet kernel:
`(2n+1) sin (θ/2) P_n(cos θ) = P_n(1) sin ((2n+1) θ / 2)`. -/
theorem two_mul_add_one_mul_sin_half_mul_eval_cos_jacobi (n : ℕ) (θ : ℝ) :
    (2 * n + 1) * (Real.sin (θ / 2) *
        (Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n).eval (Real.cos θ)) =
      (Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n).eval 1 * Real.sin ((2 * n + 1) * θ / 2) := by
  have e : Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n = 𝔓[1, n] := by norm_num
  rw [e]
  set p := 𝔓[1, n] with hp
  set N : ℝ := n + 1 / 2 with hN
  let u : ℝ → ℝ := fun t ↦ Real.sin (t / 2) * p.eval (Real.cos t)
  let u' : ℝ → ℝ := fun t ↦ Real.cos (t / 2) / 2 * p.eval (Real.cos t) +
    Real.sin (t / 2) * (-Real.sin t * p.derivative.eval (Real.cos t))
  let w : ℝ → ℝ := fun t ↦ 2 * N * u t - p.eval 1 * Real.sin (N * t)
  let w' : ℝ → ℝ := fun t ↦ 2 * N * u' t - p.eval 1 * (N * Real.cos (N * t))
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t ↦ by
    have hS : HasDerivAt (fun t ↦ Real.sin (N * t)) (N * Real.cos (N * t)) t :=
      (((hasDerivAt_id t).const_mul N).sin).congr_deriv (by simp only [id_eq]; ring)
    exact (((hasDerivAt_sin_half t).mul (hasDerivAt_eval_cos p t)).const_mul (2 * N)).sub
      (hS.const_mul _)
  have hw' : ∀ t, HasDerivAt w' (-(N ^ 2) * w t) t := fun t ↦ by
    have hC : HasDerivAt (fun t ↦ Real.cos (N * t)) (-(N * Real.sin (N * t))) t :=
      (((hasDerivAt_id t).const_mul N).cos).congr_deriv (by simp only [id_eq]; ring)
    refine (((hasDerivAt_deriv_sin_half_mul_eval n t).const_mul (2 * N)).sub
      ((hC.const_mul N).const_mul (p.eval 1))).congr_deriv ?_
    rw [← hp, ← hN]
    simp only [w, u]
    ring
  have hE : ∀ t, HasDerivAt (fun t ↦ N ^ 2 * w t ^ 2 + w' t ^ 2) 0 t := fun t ↦ by
    refine ((((hw t).pow 2).const_mul (N ^ 2)).add ((hw' t).pow 2)).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hE t).differentiableAt)
    (fun t ↦ (hE t).deriv) θ 0
  have h0 : N ^ 2 * w 0 ^ 2 + w' 0 ^ 2 = 0 := by
    simp only [w, w', u, u', zero_div, Real.sin_zero, Real.cos_zero, zero_mul, mul_zero, add_zero]
    ring
  simp only [h0] at hconst
  have hN0 : 0 < N := by positivity
  have h2 : w θ = 0 := by
    have : N ^ 2 * w θ ^ 2 = 0 := by nlinarith [sq_nonneg (w' θ), sq_nonneg (N * w θ)]
    simpa [hN0.ne'] using this
  simp only [w, u] at h2
  rw [show (2 * (n : ℝ) + 1) * θ / 2 = N * θ by rw [hN]; ring]
  rw [show (2 * (n : ℝ) + 1) = 2 * N by rw [hN]; ring]
  linear_combination h2

/-- `|P_n^{(1/2,-1/2)}(cos θ) sin (θ/2)| ≤ P_n(1) / (2n+1)`. -/
theorem abs_eval_jacobi_cos_mul_sin_half_le (n : ℕ) (θ : ℝ) :
    |(Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n).eval (Real.cos θ)| * |Real.sin (θ / 2)| ≤
      (Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n).eval 1 / (2 * n + 1) := by
  have h := congrArg abs (two_mul_add_one_mul_sin_half_mul_eval_cos_jacobi n θ)
  have hP : 0 < (Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n).eval 1 :=
    eval_one_jacobi_pos (by norm_num) _ n
  have h0 : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos hP] at h
  rw [le_div_iff₀ h0, mul_comm, mul_comm |_|]
  exact h.trans_le (mul_le_of_le_one_right hP.le (Real.abs_sin_le_one _))

end AnalysisToolkit
