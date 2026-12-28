/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Sums with decaying weights

If the sums of `a i ≥ 0` over `x i ≤ Λ` are at most `B Λ^p` for `1 ≤ Λ`, then the sums with a weight
`W (x i / L)` that decays like `(1 + t)^{-(p+2)}` are at most a constant times `B L^p`.

## Main results

* `exists_sum_weight_le`: the bound, also for the tail `R L ≤ x i`, with a factor `(1 + R)⁻¹`.

## Implementation notes

The blocks are `k ≤ x i / L < k + 1`; the sum over `k ≥ ⌊R⌋` of `(k + 1)⁻²` is bounded with
Mathlib's `sum_Ioo_inv_sq_le`.

**Provenance.** MR2956935, `BeurlingLandau/Summation.lean` (same author, Apache-2.0). Changes: names
of the library, the bound of the tail of `∑ 1 / (n + 1)²` is private.
-/

@[expose] public section

namespace AnalysisToolkit.Spectral

/-- A bound for the tail of `∑ 1 / (n + 1)²`, from `sum_Ioo_inv_sq_le`. -/
private theorem sum_Ico_one_div_succ_sq_le (n₀ N : ℕ) :
    ∑ n ∈ Finset.Ico n₀ N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n₀ : ℝ) + 1) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) n₀ (N + 1)
  rw [← Finset.Ico_add_one_left_eq_Ioo, ← Finset.sum_Ico_add'] at h
  simpa only [one_div, Nat.cast_add, Nat.cast_one] using h

/-- The part of the weighted sum of `exists_sum_weight_le` over `⌊x i / L⌋ = n`. -/
private theorem sum_fiber_weight_le (p : ℕ) {ι : Type*} {x a : ι → ℝ} {A B : ℝ} {W : ℝ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, 0 ≤ a i) (hA : 0 ≤ A)
    (hsum : ∀ Λ : ℝ, 1 ≤ Λ → ∀ F : Finset ι, (∀ i ∈ F, x i ≤ Λ) → ∑ i ∈ F, a i ≤ B * Λ ^ p)
    (hW : ∀ t : ℝ, 0 ≤ t → W t ≤ A / (1 + t) ^ (p + 2)) {L : ℝ} (hL : 1 ≤ L) (F : Finset ι)
    (n : ℕ) :
    ∑ i ∈ F with ⌊x i / L⌋₊ = n, W (x i / L) * a i
      ≤ A * B * L ^ p * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hL0 : 0 < L := by linarith
  set k : ι → ℕ := fun i ↦ ⌊x i / L⌋₊
  change ∑ i ∈ F with k i = n, W (x i / L) * a i ≤ _ -- unfold `k`
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : ∑ i ∈ F with k i = n, W (x i / L) * a i
      ≤ ∑ i ∈ F with k i = n, A / ((n : ℝ) + 1) ^ (p + 2) * a i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have h0 : 0 ≤ x i / L := div_nonneg (hx i) hL0.le
    have hle : (n : ℝ) ≤ x i / L := by
      rw [← hi.2]
      exact Nat.floor_le h0
    refine mul_le_mul_of_nonneg_right ((hW _ h0).trans ?_) (ha i)
    apply div_le_div_of_nonneg_left hA (pow_pos hn0 _)
    exact pow_le_pow_left₀ hn0.le (by linarith) _
  have h2 : ∑ i ∈ F with k i = n, a i ≤ B * (((n : ℝ) + 1) * L) ^ p := by
    refine hsum _ (one_le_mul_of_one_le_of_one_le hn1 hL) _ fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have : x i / L < (n : ℝ) + 1 := by
      rw [← hi.2]
      exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hL0] at this
    exact this.le
  rw [← Finset.mul_sum] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h2
    (div_nonneg hA (pow_nonneg hn0.le _))).trans_eq ?_)
  have h3 : ((n : ℝ) + 1) ≠ 0 := hn0.ne'
  rw [mul_pow, pow_add]
  field_simp

/-- If the partial sums of `a i ≥ 0` over `x i ≤ Λ` are at most `B Λ^p`, the tail sum with the
weight `W (x i / L)`, `W t ≤ A (1 + t)^{-(p+2)}`, over `x i ≥ R L` is at most `C A B L^p / (1 + R)`,
with `C` depending only on `p`. -/
theorem exists_sum_weight_le (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (x a : ι → ℝ) (A B : ℝ) (W : ℝ → ℝ), (∀ i, 0 ≤ x i) →
      (∀ i, 0 ≤ a i) → 0 ≤ A →
      (∀ Λ : ℝ, 1 ≤ Λ → ∀ F : Finset ι, (∀ i ∈ F, x i ≤ Λ) → ∑ i ∈ F, a i ≤ B * Λ ^ p) →
      (∀ t : ℝ, 0 ≤ t → W t ≤ A / (1 + t) ^ (p + 2)) →
      ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 ≤ R → ∀ F : Finset ι, (∀ i ∈ F, R * L ≤ x i) →
        ∑ i ∈ F, W (x i / L) * a i ≤ C * A * B * L ^ p / (1 + R) := by
  refine ⟨4, by norm_num, ?_⟩
  intro ι x a A B W hx ha hA hsum hW L hL R hR F hF
  have hB : 0 ≤ B := by simpa using hsum 1 le_rfl ∅
  have hL0 : 0 < L := by linarith
  set k : ι → ℕ := fun i ↦ ⌊x i / L⌋₊
  have hfib : ∀ n : ℕ, ∑ i ∈ F with k i = n, W (x i / L) * a i
      ≤ A * B * L ^ p * (1 / ((n : ℝ) + 1) ^ 2) :=
    sum_fiber_weight_le p hx ha hA hsum hW hL F
  set n₀ : ℕ := ⌊R⌋₊
  have hmaps : ∀ i ∈ F, k i ∈ Finset.Ico n₀ (F.sup k + 1) := by
    intro i hi
    rw [Finset.mem_Ico]
    refine ⟨Nat.floor_le_floor ?_, Nat.lt_succ_of_le (Finset.le_sup hi)⟩
    rw [le_div_iff₀ hL0]
    exact hF i hi
  have hsum2 : ∑ n ∈ Finset.Ico n₀ (F.sup k + 1), 1 / ((n : ℝ) + 1) ^ 2 ≤ 4 / (1 + R) := by
    have h4 : 2 / ((n₀ : ℝ) + 1) ≤ 4 / (1 + R) := by
      have h5 : R < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one R
      have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact (sum_Ico_one_div_succ_sq_le _ _).trans h4
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun n _ ↦ hfib n).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq ?_
  ring

end AnalysisToolkit.Spectral
