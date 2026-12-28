/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import AnalysisToolkit.Sphere.Jacobi.Maximum
import AnalysisToolkit.Sphere.Jacobi.Energy

/-!
# Decay of the Jacobi polynomials `P_n^{(d/2, d/2-1)}`

Up to a factor that depends on `n` and `d`, `P_n^{(d/2, d/2-1)}(⟨u, v⟩)` is the reproducing kernel
of the polynomials of degree at most `n` on the sphere `𝕊^d`
(`isReproducingKernel_spherePolys`, in `AnalysisToolkit.Sphere.Euclidean.ReproducingKernel`).

## Main results

For `d ≥ 1` (`d` a natural number):

* `exists_abs_eval_cos_jacobi_half_mul_le`: Szegő's estimate
  `|P_n(cos θ)| sin (θ/2) ^ ((d+1)/2) cos (θ/2) ^ ((d-1)/2) ≤ C n^{-1/2}` on `[0, π]`, and
  `exists_abs_eval_cos_jacobi_half_le`, the same with negative powers on `(0, π)`.
* `exists_abs_eval_cos_jacobi_half_mul_one_add_le`: `|P_n(cos θ)| (1 + n θ) ≤ C P_n(1)` on
  `[0, π]`.

The first follows from the energy method (`AnalysisToolkit.Sphere.Jacobi.Energy`) away from the
ends and from the maximum theorems (`AnalysisToolkit.Sphere.Jacobi.Maximum`) near them; the second
from the first and the maximum theorems.

**Provenance.** `HarmonicEnsemble/Sphere/Jacobi.lean` of MR3550366 (same author, Apache-2.0).
-/

public section

noncomputable section

open Set Polynomial

namespace AnalysisToolkit

variable {d : ℕ}

/-- `P_n^{(d/2, d/2-1)}`. -/
local notation "𝔓[" d ", " n "]" =>
  Polynomial.jacobi (((d : ℕ) : ℝ) / 2) (((d : ℕ) : ℝ) / 2 - 1) n

/-! ### The general facts for `(α, β) = (d/2, d/2 - 1)` -/

private lemma jacobi_one_half (n : ℕ) :
    𝔓[1, n] = Polynomial.jacobi (1 / 2 : ℝ) (-(1 / 2)) n := by norm_num

private lemma eval_one_half_pos (d n : ℕ) : 0 < (𝔓[d, n]).eval 1 :=
  eval_one_jacobi_pos (by linarith [d.cast_nonneg (α := ℝ)]) _ n

private lemma exists_eval_one_half_bounds (d : ℕ) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((d : ℝ) / 2) ≤ (𝔓[d, n]).eval 1 ∧
      (𝔓[d, n]).eval 1 ≤ C * (n : ℝ) ^ ((d : ℝ) / 2) :=
  exists_eval_one_jacobi_bounds (by linarith [d.cast_nonneg (α := ℝ)]) _

private lemma exists_abs_eval_neg_one_half_le {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(𝔓[d, n]).eval (-1)| ≤ C * (n : ℝ) ^ ((d : ℝ) / 2 - 1) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨_, C, _, hC⟩ := exists_abs_eval_neg_one_jacobi_bounds ((d : ℝ) / 2)
    (β := (d : ℝ) / 2 - 1) (by linarith)
  exact ⟨C, fun n hn ↦ (hC n hn).2⟩

private lemma abs_eval_half_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : |(𝔓[d, n]).eval x| ≤ (𝔓[d, n]).eval 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact abs_eval_jacobi_le_eval_one (by linarith) (by linarith) (by linarith) n hx

private lemma abs_eval_half_le_neg_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : -1 ≤ x)
    (hx' : x ≤ -1 / d) : |(𝔓[d, n]).eval x| ≤ |(𝔓[d, n]).eval (-1)| := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := (le_div_iff₀ (by linarith : (0 : ℝ) < d)).1 hx'
  exact abs_eval_jacobi_le_abs_eval_neg_one_of_mul_le (by linarith) (by linarith) n
    ⟨hx, by nlinarith⟩ (by linarith)

/-- Jordan's inequality on `[0, π]`: `θ / π ≤ sin (θ/2)` and `(π - θ) / π ≤ cos (θ/2)`. -/
private lemma div_pi_le_sin_half_and_cos_half {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) ∧ (Real.pi - θ) / Real.pi ≤ Real.cos (θ / 2) := by
  constructor
  · have h := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    exact le_of_eq_of_le (by ring) h
  · have h := Real.mul_le_sin (x := (Real.pi - θ) / 2) (by linarith) (by linarith)
    rw [sub_div Real.pi θ 2, Real.sin_pi_div_two_sub] at h
    exact le_of_eq_of_le (by ring) h

/-! ### The region away from the ends -/

/-- For `d = 1`, `|P_n(cos θ)| sin (θ/2) ≤ C n^{-1/2}` on the whole of `[0, π]`. -/
private theorem exists_abs_eval_cos_jacobi_one_mul_sin_le : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ θ ∈ Icc 0 Real.pi, |(𝔓[1, n]).eval (Real.cos θ)| * Real.sin (θ / 2) ≤
      C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨_, C, _, hC⟩ := exists_eval_one_half_bounds 1
  refine ⟨C / 2, fun n hn θ hθ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have h := abs_eval_jacobi_cos_mul_sin_half_le n θ
  rw [abs_of_nonneg hs, ← jacobi_one_half n] at h
  refine h.trans ?_
  have h2 := (hC n hn).2
  have h0 := (eval_one_half_pos 1 n).le.trans h2
  rw [Nat.cast_one] at h2 h0
  have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) = n ^ (-(1 / 2) : ℝ) * n := by
    rw [← Real.rpow_add_one hn'.ne']
    norm_num
  rw [h3] at h2 h0
  rw [← mul_assoc] at h0
  have h4 := nonneg_of_mul_nonneg_left h0 hn'
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `cos (π - t) ≤ -1/d` for `0 ≤ t ≤ π/3` and `d ≥ 2`. -/
private lemma cos_pi_sub_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 3) :
    Real.cos (Real.pi - t) ≤ -1 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht
  rw [Real.cos_pi_div_three] at h1
  have h2 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hd'
  rw [Real.cos_pi_sub, neg_div]
  linarith

/-- `(x ^ (j/2))² = x ^ j`. -/
private lemma sq_rpow_natCast_div_two {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (x ^ ((j : ℝ) / 2)) ^ 2 = x ^ j := by
  rw [← Real.rpow_mul_natCast hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]

/-- `(m + 2) / 2 - 1 = m / 2`, the exponent of the size of `P_n(-1)` for `d = m + 2`. -/
private lemma natCast_add_two_div_two_sub_one (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) / 2 - 1 = (m : ℝ) / 2 := by
  push_cast
  ring

/-- The weighted square near the left end, `θ ≤ c/n`, from the size of `P_n(1)`. -/
private lemma weighted_sq_le_left_end {m n : ℕ} {c C P θ : ℝ} (hn : (0 : ℝ) < n) (h0 : 0 ≤ θ)
    (hθ : θ ≤ c / n) (hπ : c / n ≤ Real.pi) (hP : P ^ 2 ≤ C ^ 2 * n ^ (m + 2)) :
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * P ^ 2 ≤
      c ^ (m + 3) * C ^ 2 / n := by
  have hs : Real.sin (θ / 2) ≤ c / n := (Real.sin_le (by linarith)).trans (by linarith)
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hk : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hG : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) ≤ (c / n) ^ (m + 3) :=
    (mul_le_of_le_one_right (pow_nonneg hs0 _)
      (pow_le_one₀ hk (Real.cos_le_one _))).trans (pow_le_pow_left₀ hs0 hs _)
  refine (mul_le_mul hG hP (sq_nonneg _) (pow_nonneg (h0.trans hθ) _)).trans_eq ?_
  rw [div_pow, pow_succ (n : ℝ) (m + 2)]
  field_simp

/-- The weighted square near the right end, `θ ≥ π - c/n`, from the size of `P_n(-1)`. -/
private lemma weighted_sq_le_right_end {m n : ℕ} {c C P θ : ℝ} (hn : (0 : ℝ) < n)
    (hθ0 : Real.pi - c / n ≤ θ) (hθ : θ ≤ Real.pi) (hπ : c / n ≤ Real.pi)
    (hP : P ^ 2 ≤ C ^ 2 * n ^ m) :
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * P ^ 2 ≤
      c ^ (m + 1) * C ^ 2 / n := by
  have hk : Real.cos (θ / 2) ≤ c / n := by
    rw [show θ / 2 = Real.pi / 2 - (Real.pi - θ) / 2 by ring, Real.cos_pi_div_two_sub]
    exact (Real.sin_le (by linarith)).trans (by linarith)
  have hk0 : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hG : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) ≤ (c / n) ^ (m + 1) :=
    (mul_le_of_le_one_left (pow_nonneg hk0 _)
      (pow_le_one₀ hs (Real.sin_le_one _))).trans (pow_le_pow_left₀ hk0 hk _)
  refine (mul_le_mul hG hP (sq_nonneg _)
    (pow_nonneg (by linarith : (0 : ℝ) ≤ c / n) _)).trans_eq ?_
  rw [div_pow, pow_succ (n : ℝ) m]
  field_simp

/-- For `d = m + 2` and `n ≥ 3 (m + 3)` the weighted square is `O(1/n)` on `[0, π]`: near the ends
by the maximum theorems, and in between by Sonin's method, with `c = π (m + 3)`. -/
private lemma weighted_sq_le_of_three_mul_le {m n : ℕ} {C₁ C₂ θ : ℝ} (hlarge : 3 * (m + 3) ≤ n)
    (h0 : 0 ≤ θ) (hθ : θ ≤ Real.pi)
    (hP₁ : (𝔓[m + 2, n]).eval 1 ^ 2 ≤ C₁ ^ 2 * n ^ (m + 2))
    (hP₂ : (𝔓[m + 2, n]).eval (-1) ^ 2 ≤ C₂ ^ 2 * n ^ m) :
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
        (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤
      11 * ((Real.pi * (m + 3)) ^ (m + 3) * C₁ ^ 2 +
        (Real.pi * (m + 3)) ^ (m + 1) * C₂ ^ 2) / n := by
  set c : ℝ := Real.pi * (m + 3) with hc
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcn : 0 < c / n := div_pos (by positivity) hn'
  have hcn3 : c / n ≤ Real.pi / 3 := by
    have h3 : (3 : ℝ) * (m + 3) ≤ n := by exact_mod_cast hlarge
    rw [div_le_iff₀ hn', hc]
    have := mul_le_mul_of_nonneg_left h3 hpi.le
    linarith
  have hA : 0 ≤ c ^ (m + 3) * C₁ ^ 2 / n := by positivity
  have hB : 0 ≤ c ^ (m + 1) * C₂ ^ 2 / n := by positivity
  have hfin : c ^ (m + 3) * C₁ ^ 2 / n + c ^ (m + 1) * C₂ ^ 2 / n ≤
      11 * (c ^ (m + 3) * C₁ ^ 2 + c ^ (m + 1) * C₂ ^ 2) / n := by
    rw [mul_div_assoc (11 : ℝ), add_div (c ^ (m + 3) * C₁ ^ 2)]
    linarith
  have hx : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  rcases le_total θ (c / n) with h1 | h1
  · have hv : (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤ C₁ ^ 2 * n ^ (m + 2) :=
      (sq_le_sq.2 ((abs_eval_half_le_one (by omega) n hx).trans (le_abs_self _))).trans hP₁
    exact (weighted_sq_le_left_end hn' h0 h1 (by linarith) hv).trans
      ((le_add_of_nonneg_right hB).trans hfin)
  rcases le_total (Real.pi - c / n) θ with h2 | h2
  · have hcos : Real.cos θ ≤ -1 / (m + 2 : ℕ) := by
      have h := cos_pi_sub_le (d := m + 2) (by omega) (t := Real.pi - θ) (by linarith)
        (by linarith)
      rwa [sub_sub_cancel] at h
    have hv : (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤ C₂ ^ 2 * n ^ m :=
      (sq_le_sq.2 (abs_eval_half_le_neg_one (by omega) n hx.1 hcos)).trans hP₂
    exact (weighted_sq_le_right_end hn' h2 hθ (by linarith) hv).trans
      ((le_add_of_nonneg_left hA).trans hfin)
  have hmain := sin_pow_mul_cos_pow_mul_sq_eval_cos_jacobi_le_max hlarge h1 h2
  rw [← hc] at hmain
  have hL := weighted_sq_le_left_end hn' hcn.le le_rfl (by linarith : c / n ≤ Real.pi) hP₁
  have hR := weighted_sq_le_right_end hn' (le_refl (Real.pi - c / n)) (by linarith)
    (by linarith) hP₂
  refine hmain.trans ?_
  rw [mul_div_assoc (11 : ℝ), add_div (c ^ (m + 3) * C₁ ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (max_le (hL.trans (le_add_of_nonneg_right hB)) (hR.trans (le_add_of_nonneg_left hA)))
    (by norm_num : (0 : ℝ) ≤ 11)

/-- The weighted square is `O(1/n)` on `[0, π]`, for `d = m + 2`. -/
private lemma exists_weighted_sq_le_of_two_le (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    0 ≤ θ → θ ≤ Real.pi →
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
      (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤ C / n := by
  obtain ⟨_, C₁, _, hC₁⟩ := exists_eval_one_half_bounds (m + 2)
  obtain ⟨C₂, hC₂⟩ := exists_abs_eval_neg_one_half_le (d := m + 2) (by omega)
  set K₁ : ℝ := 11 * ((Real.pi * (m + 3)) ^ (m + 3) * C₁ ^ 2 +
    (Real.pi * (m + 3)) ^ (m + 1) * C₂ ^ 2)
  set K₂ : ℝ := C₁ ^ 2 * (3 * (m + 3)) ^ (m + 3)
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, fun n hn θ h1 h2 => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP1 : (𝔓[m + 2, n]).eval 1 ^ 2 ≤ C₁ ^ 2 * n ^ (m + 2) := by
    have h := pow_le_pow_left₀ (eval_one_half_pos (m + 2) n).le (hC₁ n hn).2 2
    rwa [mul_pow, sq_rpow_natCast_div_two hn'.le] at h
  have hM : (𝔓[m + 2, n]).eval (-1) ^ 2 ≤ C₂ ^ 2 * n ^ m := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hC₂ n hn) 2
    have e : ((n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2 - 1)) ^ 2 = (n : ℝ) ^ m := by
      rw [natCast_add_two_div_two_sub_one, sq_rpow_natCast_div_two hn'.le]
    rwa [sq_abs, mul_pow, e] at h
  rcases lt_or_ge n (3 * (m + 3)) with hsmall | hlarge
  · have hs0 : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hk0 : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hx : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hv : (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤
        (𝔓[m + 2, n]).eval 1 ^ 2 :=
      sq_le_sq.2 ((abs_eval_half_le_one (by omega) n hx).trans (le_abs_self _))
    have hG : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg hs0 _)
        (pow_le_one₀ hk0 (Real.cos_le_one _))).trans (pow_le_one₀ hs0 (Real.sin_le_one _))
    have h3 := (mul_le_of_le_one_left (sq_nonneg _) hG).trans (hv.trans hP1)
    refine h3.trans ((le_div_iff₀ hn').2 ?_)
    have h4 : (n : ℝ) ≤ 3 * (m + 3) := by exact_mod_cast hsmall.le
    calc C₁ ^ 2 * (n : ℝ) ^ (m + 2) * n = C₁ ^ 2 * n ^ (m + 3) := by ring
      _ ≤ K₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le h4 _) (sq_nonneg _)
      _ ≤ K₁ + K₂ := le_add_of_nonneg_left hK₁0
  · exact (weighted_sq_le_of_three_mul_le hlarge h1 h2 hP1 hM).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hK₂0) hn'.le)

/-- The weighted square is `O(1/n)` on `[0, π]`, for all `d ≥ 1`. -/
private lemma exists_weighted_sq_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    0 ≤ θ → θ ≤ Real.pi →
    Real.sin (θ / 2) ^ (d + 1) * Real.cos (θ / 2) ^ (d - 1) *
      (𝔓[d, n]).eval (Real.cos θ) ^ 2 ≤ C / n := by
  obtain rfl | ⟨m, rfl⟩ : d = 1 ∨ ∃ m, d = m + 2 := by
    rcases d with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · obtain ⟨C, hC⟩ := exists_abs_eval_cos_jacobi_one_mul_sin_le
    refine ⟨C ^ 2, fun n hn θ h1 h2 => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs) (hC n hn θ ⟨h1, h2⟩) 2
    have e : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_neg_one]
      norm_num
    rw [mul_pow, mul_pow, sq_abs, e, ← div_eq_mul_inv] at h
    refine le_of_eq_of_le ?_ h
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
    ring
  · exact exists_weighted_sq_le_of_two_le m

/-! ### Szegő's estimate and the bound on `[0, π]` -/

/-- **Szegő's estimate** for `P_n^{(d/2, d/2-1)}`, `d ≥ 1`, on `[0, π]`:
`|P_n(cos θ)| sin (θ/2) ^ ((d+1)/2) cos (θ/2) ^ ((d-1)/2) ≤ C n^{-1/2}`. -/
theorem exists_abs_eval_cos_jacobi_half_mul_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ θ ∈ Icc 0 Real.pi, |(𝔓[d, n]).eval (Real.cos θ)| *
      Real.sin (θ / 2) ^ (((d : ℝ) + 1) / 2) * Real.cos (θ / 2) ^ (((d : ℝ) - 1) / 2) ≤
        C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := exists_weighted_sq_le hd
  refine ⟨√C, fun n hn θ hθ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hk : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h := Real.abs_le_sqrt (show (Real.sin (θ / 2) ^ (((d : ℝ) + 1) / 2) *
      Real.cos (θ / 2) ^ (((d : ℝ) - 1) / 2) * (𝔓[d, n]).eval (Real.cos θ)) ^ 2 ≤
      C / n by
    have e1 : ((d : ℝ) + 1) / 2 = ((d + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    have e2 : ((d : ℝ) - 1) / 2 = ((d - 1 : ℕ) : ℝ) / 2 := by rw [Nat.cast_sub hd, Nat.cast_one]
    rw [mul_pow, mul_pow, e1, e2, sq_rpow_natCast_div_two hs,
      sq_rpow_natCast_div_two hk]
    exact hC n hn θ hθ.1 hθ.2)
  have hrhs : √(C / n) = √C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_div' _ hn'.le, Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hrhs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg hk _)),
    mul_comm] at h
  rwa [mul_assoc]

/-- **Szegő's estimate** for `P_n^{(d/2, d/2-1)}`, `d ≥ 1`: for `0 < θ < π`,
`|P_n(cos θ)| ≤ C n^{-1/2} sin (θ/2) ^ (-(d+1)/2) cos (θ/2) ^ (-(d-1)/2)`. -/
theorem exists_abs_eval_cos_jacobi_half_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ θ ∈ Ioo 0 Real.pi, |(𝔓[d, n]).eval (Real.cos θ)| ≤
      C * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.sin (θ / 2) ^ (-(((d : ℝ) + 1) / 2)) *
        Real.cos (θ / 2) ^ (-(((d : ℝ) - 1) / 2)) := by
  obtain ⟨C, hC⟩ := exists_abs_eval_cos_jacobi_half_mul_le hd
  refine ⟨C, fun n hn θ hθ => ?_⟩
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hk : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  rw [Real.rpow_neg hs.le, Real.rpow_neg hk.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hk _), le_div_iff₀ (Real.rpow_pos_of_pos hs _)]
  have h := hC n hn θ (Ioo_subset_Icc_self hθ)
  linarith

/-- The middle region, left half: `θ ≤ π / 2`. -/
private lemma sq_mul_le_of_le_pi_div_two {m n : ℕ} {θ C v : ℝ} (hn : 1 ≤ n) (ht : 1 ≤ n * θ)
    (hsJ : θ / Real.pi ≤ Real.sin (θ / 2)) (hk : 1 / 2 ≤ Real.cos (θ / 2))
    (hmain : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * v ^ 2 ≤ C / n) :
    (|v| * (1 + n * θ)) ^ 2 ≤ 4 * (C * Real.pi ^ (m + 3) * 2 ^ (m + 1)) * n ^ (m + 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < θ := pos_of_mul_pos_right (one_pos.trans_le ht) hn'.le
  have hs0 : 0 ≤ Real.sin (θ / 2) := le_trans (by positivity) hsJ
  have h3 : (θ / Real.pi) ^ (m + 3) * (1 / 2) ^ (m + 1) * v ^ 2 ≤ C / n := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀
      (by positivity) hsJ _) (pow_le_pow_left₀ (by norm_num) hk _) (by positivity)
      (pow_nonneg hs0 _)) (sq_nonneg _)) hmain
  have h4 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ Real.pi ^ (m + 3) * 2 ^ (m + 1) * n ^ (m + 3))
  have e1 : Real.pi ^ (m + 3) * 2 ^ (m + 1) * (n : ℝ) ^ (m + 3) *
      ((θ / Real.pi) ^ (m + 3) * (1 / 2) ^ (m + 1) * v ^ 2) =
      (n * θ) ^ (m + 3) * v ^ 2 := by
    rw [div_pow, div_pow, one_pow, mul_pow]
    field_simp
  have e2 : Real.pi ^ (m + 3) * 2 ^ (m + 1) * (n : ℝ) ^ (m + 3) * (C / n) =
      C * Real.pi ^ (m + 3) * 2 ^ (m + 1) * n ^ (m + 2) := by
    rw [pow_succ (n : ℝ) (m + 2)]
    field_simp
  rw [e1, e2] at h4
  have h5 : (n * θ) ^ 2 ≤ (n * θ) ^ (m + 3) := pow_le_pow_right₀ ht (by omega)
  have h6 : (1 + n * θ) ^ 2 ≤ 4 * (n * θ) ^ (m + 3) := by
    have := pow_le_pow_left₀ (by positivity) (show 1 + n * θ ≤ 2 * (n * θ) by linarith) 2
    linarith
  rw [mul_pow, sq_abs]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg v)
  linarith

/-- The middle region, right half: `π / 2 ≤ θ`. -/
private lemma sq_mul_le_of_pi_div_two_le {m n : ℕ} {θ C v : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ θ)
    (hθ : θ ≤ Real.pi) (hs : 1 / 2 ≤ Real.sin (θ / 2)) (hk : 1 / (n : ℝ) ≤ Real.cos (θ / 2))
    (hC : 0 ≤ C)
    (hmain : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * v ^ 2 ≤ C / n) :
    (|v| * (1 + n * θ)) ^ 2 ≤ 25 * (C * 2 ^ (m + 3)) * n ^ (m + 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 ≤ Real.sin (θ / 2) := le_trans (by norm_num) hs
  have h3 : (1 / 2) ^ (m + 3) * (1 / (n : ℝ)) ^ (m + 1) * v ^ 2 ≤ C / n := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀
      (by norm_num) hs _) (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
      (pow_nonneg hs0 _)) (sq_nonneg _)) hmain
  have h4 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ 2 ^ (m + 3) * n ^ (m + 1))
  have e1 : 2 ^ (m + 3) * (n : ℝ) ^ (m + 1) *
      ((1 / 2) ^ (m + 3) * (1 / (n : ℝ)) ^ (m + 1) * v ^ 2) = v ^ 2 := by
    rw [div_pow, div_pow, one_pow, one_pow]
    field_simp
  have e2 : 2 ^ (m + 3) * (n : ℝ) ^ (m + 1) * (C / n) =
      C * 2 ^ (m + 3) * n ^ m := by
    rw [pow_succ (n : ℝ) m]
    field_simp
  rw [e1, e2] at h4
  have h5 : 1 + n * θ ≤ 5 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left (hθ.trans Real.pi_le_four) hn'.le
    linarith
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, sq_abs]
  refine (mul_le_mul h4 h6 (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The bound `|P_n(cos θ)| (1 + n θ) ≤ M P_n(1)` where `1 + n θ ≤ M`: maximum at `1`. -/
private lemma abs_eval_cos_mul_le_of_le (hd : 1 ≤ d) (n : ℕ) {θ M : ℝ} (h0 : 0 ≤ θ)
    (hM : 1 + n * θ ≤ M) :
    |(𝔓[d, n]).eval (Real.cos θ)| * (1 + n * θ) ≤ M * (𝔓[d, n]).eval 1 := by
  rw [mul_comm M]
  exact mul_le_mul (abs_eval_half_le_one hd n
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) hM (by positivity) (eval_one_half_pos d n).le

/-- The case `d = 1` of the bound on `[0, π]`. -/
private lemma abs_eval_cos_jacobi_one_mul_le (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ)
    (hθ : θ ≤ Real.pi) : |(𝔓[1, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
      (1 + Real.pi / 2) * (𝔓[1, n]).eval 1 := by
  have hpi := Real.pi_pos
  have hP := eval_one_half_pos 1 n
  have hs : θ / Real.pi ≤ |Real.sin (θ / 2)| :=
    (div_pi_le_sin_half_and_cos_half h0 hθ).1.trans (le_abs_self _)
  have h := abs_eval_jacobi_cos_mul_sin_half_le n θ
  rw [← jacobi_one_half n] at h
  have h3 := (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans h
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi * n)
  have e1 : Real.pi * n * (|(𝔓[1, n]).eval (Real.cos θ)| * (θ / Real.pi)) =
      |(𝔓[1, n]).eval (Real.cos θ)| * (n * θ) := by field_simp
  have e2 : Real.pi * n * ((𝔓[1, n]).eval 1 / (2 * n + 1)) ≤
      Real.pi / 2 * (𝔓[1, n]).eval 1 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_nonneg hpi.le hP.le
    linarith
  rw [e1] at h4
  have h5 := abs_eval_half_le_one le_rfl n
    (x := Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  linarith

/-- `a² ≤ M n^{m+2}` implies `a ≤ √M n^{(m+2)/2}`. -/
private lemma le_sqrt_mul_rpow {m n : ℕ} {a M : ℝ} (h : a ^ 2 ≤ M * (n : ℝ) ^ (m + 2)) :
    a ≤ √M * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := by
  have h3 := Real.le_sqrt_of_sq_le h
  rwa [← sq_rpow_natCast_div_two n.cast_nonneg,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg n.cast_nonneg _)] at h3

/-- The middle region `c/n ≤ θ ≤ π - c/n`, `c = π (m + 3)`, for `d = m + 2`: Szegő's estimate
gives `|P_n(cos θ)| (1 + n θ) ≤ K n^{d/2}`. -/
private lemma exists_abs_eval_cos_mul_le_middle (m : ℕ) : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    Real.pi * (m + 3) / n ≤ θ → θ ≤ Real.pi - Real.pi * (m + 3) / n →
    |(𝔓[m + 2, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
      K * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC⟩ := exists_weighted_sq_le_of_two_le m
  have hpi := Real.pi_pos
  set K₁ : ℝ := √(4 * (max C 0 * Real.pi ^ (m + 3) * 2 ^ (m + 1)))
  set K₂ : ℝ := √(25 * (max C 0 * 2 ^ (m + 3)))
  refine ⟨max K₁ K₂, fun n hn θ h1 h2 => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 0 ≤ (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hn'.le _
  set c : ℝ := Real.pi * (m + 3) with hc
  have hc1 : 1 ≤ c := by
    rw [hc]
    nlinarith [Real.two_le_pi]
  have hcn : 0 < c / n := div_pos (by positivity) hn'
  have h0 : 0 ≤ θ := hcn.le.trans h1
  have hθ : θ ≤ Real.pi := by linarith
  have hcθ : c ≤ n * θ := by
    have h3 := (div_le_iff₀ hn').1 h1
    linarith
  obtain ⟨hsJ, hkJ⟩ := div_pi_le_sin_half_and_cos_half h0 hθ
  have hmain : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
      (𝔓[m + 2, n]).eval (Real.cos θ) ^ 2 ≤ max C 0 / n :=
    (hC n hn θ h0 hθ).trans (div_le_div_of_nonneg_right (le_max_left _ _) hn'.le)
  rcases le_total θ (Real.pi / 2) with hθ3 | hθ3
  · have hk : (1 : ℝ) / 2 ≤ Real.cos (θ / 2) := by
      refine le_trans ?_ hkJ
      rw [le_div_iff₀ hpi]
      linarith
    exact (le_sqrt_mul_rpow (sq_mul_le_of_le_pi_div_two hn (hc1.trans hcθ) hsJ hk hmain)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
  · have hs : (1 : ℝ) / 2 ≤ Real.sin (θ / 2) := by
      refine le_trans ?_ hsJ
      rw [le_div_iff₀ hpi]
      linarith
    have hk : 1 / (n : ℝ) ≤ Real.cos (θ / 2) := by
      refine le_trans ?_ hkJ
      rw [div_le_div_iff₀ hn' hpi, one_mul]
      have h3 : c / n ≤ Real.pi - θ := by linarith
      have h4 := (div_le_iff₀ hn').1 h3
      refine le_trans ?_ h4
      rw [hc]
      exact le_mul_of_one_le_right hpi.le (by linarith)
    exact (le_sqrt_mul_rpow (sq_mul_le_of_pi_div_two_le hn h0 hθ hs hk (le_max_right _ _)
      hmain)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)

/-- Near `π`, where `cos θ ≤ -1/d`: `|P_n(cos θ)| ≤ |P_n(-1)| ≲ n^{d/2-1}`. -/
private lemma exists_abs_eval_cos_mul_le_of_cos_le (m : ℕ) : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    0 ≤ θ → θ ≤ Real.pi → Real.cos θ ≤ -1 / (m + 2 : ℕ) →
    |(𝔓[m + 2, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
      K * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC⟩ := exists_abs_eval_neg_one_half_le (d := m + 2) (by omega)
  refine ⟨5 * |C|, fun n hn θ h0 hθ hcos => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : |(𝔓[m + 2, n]).eval (Real.cos θ)| ≤ |C| * (n : ℝ) ^ ((m : ℝ) / 2) := by
    refine (abs_eval_half_le_neg_one (by omega) n (Real.neg_one_le_cos θ)
      hcos).trans ((hC n hn).trans ?_)
    rw [natCast_add_two_div_two_sub_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hn'.le _)
  have h5 : 1 + n * θ ≤ 5 * n := by
    have := mul_le_mul_of_nonneg_left (hθ.trans Real.pi_le_four) hn'.le
    linarith
  have e : (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) = (n : ℝ) ^ ((m : ℝ) / 2) * n := by
    rw [← Real.rpow_add_one hn'.ne']
    congr 1
    push_cast
    ring
  refine (mul_le_mul h3 h5 (by positivity) (by positivity)).trans_eq ?_
  rw [e]
  ring

/-- Near `π`, the condition `cos θ > -1/d` can only hold for `n ≤ 3 (m + 3)`. -/
private lemma natCast_le_of_neg_inv_lt_cos {m n : ℕ} {θ : ℝ} (hn : 1 ≤ n)
    (hθ : θ ≤ Real.pi) (h1 : Real.pi - Real.pi * (m + 3) / n < θ)
    (hcos : -1 / (m + 2 : ℕ) < Real.cos θ) : (n : ℝ) ≤ 3 * (m + 3) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : θ < 2 * Real.pi / 3 := by
    by_contra h
    have h4 := cos_pi_sub_le (d := m + 2) (by omega) (t := Real.pi - θ) (by linarith)
      (by linarith)
    rw [sub_sub_cancel] at h4
    exact hcos.not_ge h4
  have h4 : Real.pi / 3 < Real.pi * (m + 3) / n := by linarith
  rw [lt_div_iff₀ hn'] at h4
  refine le_of_lt (lt_of_mul_lt_mul_left (a := Real.pi / 3) ?_ (by positivity))
  linarith

/-- The case `d = m + 2` of the bound on `[0, π]`. -/
private lemma exists_abs_eval_cos_mul_le_of_two_le (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ →
    θ ≤ Real.pi → |(𝔓[m + 2, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
      C * (𝔓[m + 2, n]).eval 1 := by
  have hd : 1 ≤ m + 2 := by omega
  obtain ⟨c₀, _, hc₀, hC₀⟩ := exists_eval_one_half_bounds (m + 2)
  obtain ⟨K₁, hK₁⟩ := exists_abs_eval_cos_mul_le_middle m
  obtain ⟨K₂, hK₂⟩ := exists_abs_eval_cos_mul_le_of_cos_le m
  set K : ℝ := max (max K₁ K₂) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  set c : ℝ := Real.pi * (m + 3)
  have hc0 : 0 ≤ c := by positivity
  set L : ℝ := 1 + c + 15 * (m + 3) with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    linarith
  refine ⟨K / c₀ + L, fun n θ h0 hθ => ?_⟩
  have hP := eval_one_half_pos (m + 2) n
  have hsmall : 1 + n * θ ≤ L → |(𝔓[m + 2, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
      (K / c₀ + L) * (𝔓[m + 2, n]).eval 1 :=
    fun h => (abs_eval_cos_mul_le_of_le hd n h0 h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg hK0 hc₀.le)) hP.le)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hsmall (by simpa using hL1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbig : ∀ M : ℝ, M ≤ K → |(𝔓[m + 2, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
      M * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) →
      |(𝔓[m + 2, n]).eval (Real.cos θ)| * (1 + n * θ) ≤
        (K / c₀ + L) * (𝔓[m + 2, n]).eval 1 := by
    intro M hM h
    refine h.trans ((mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hn'.le _)).trans ?_)
    have h3 := mul_le_mul_of_nonneg_left (hC₀ n hn).1 (div_nonneg hK0 hc₀.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hc₀.ne'] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith)) hP.le)
  rcases le_or_gt θ (c / n) with hθ1 | hθ1
  · refine hsmall ?_
    have h3 := (le_div_iff₀ hn').1 hθ1
    rw [hL]
    linarith
  rcases le_or_gt θ (Real.pi - c / n) with hθ2 | hθ2
  · exact hbig K₁ ((le_max_left _ _).trans (le_max_left _ _)) (hK₁ n hn θ hθ1.le hθ2)
  rcases le_or_gt (Real.cos θ) (-1 / (m + 2 : ℕ)) with hcos | hcos
  · exact hbig K₂ ((le_max_right _ _).trans (le_max_left _ _)) (hK₂ n hn θ h0 hθ hcos)
  refine hsmall ?_
  have h5 := natCast_le_of_neg_inv_lt_cos hn hθ hθ2 hcos
  have h6 := mul_le_mul_of_nonneg_left (hθ.trans Real.pi_le_four) hn'.le
  rw [hL]
  linarith

/-- **Decay on `[0, π]`** of `P_n^{(d/2, d/2-1)}`, `d ≥ 1`: `|P_n(cos θ)| (1 + n θ) ≤ C P_n(1)`. -/
theorem exists_abs_eval_cos_jacobi_half_mul_one_add_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ,
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      |(𝔓[d, n]).eval (Real.cos θ)| * (1 + n * θ) ≤ C * (𝔓[d, n]).eval 1 := by
  obtain rfl | ⟨m, rfl⟩ : d = 1 ∨ ∃ m, d = m + 2 := by
    rcases d with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · exact ⟨1 + Real.pi / 2, fun n _ h0 hθ => abs_eval_cos_jacobi_one_mul_le n h0 hθ⟩
  · exact exists_abs_eval_cos_mul_le_of_two_le m

end AnalysisToolkit
