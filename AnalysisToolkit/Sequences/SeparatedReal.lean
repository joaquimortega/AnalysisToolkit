/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Tails of `∑ θ⁻²` over separated real numbers

For real numbers `θ j` that are `δ`-separated and satisfy `|θ j| ≥ ρ > 0`,
`∑_j θ_j⁻² ≤ 2 (ρ⁻² + (ρδ)⁻¹)`: `sum_inv_sq_le_of_separated` for finite families,
`summable_inv_sq_of_separated` and `tsum_inv_sq_le_of_separated` for arbitrary ones. To apply it to
a set `Λ` with `IsSeparatedFor dist Λ`, take `θ : Λ → ℝ` the inclusion, or `fun a ↦ a - x`, and
`Real.dist_eq`.

**Provenance.** `MarcinkiewiczZygmund/Density.lean` of MR2312468 (same author, Apache-2.0); the
statements for infinite families are new.
-/

public section

namespace AnalysisToolkit

/-- The sum of `(ρ + i δ)⁻²` over `i < N`, uniformly in `N`. -/
private theorem sum_range_inv_sq_le {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((ρ + i * δ) ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ + (ρ * δ)⁻¹ := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), ((ρ + i * δ) ^ 2)⁻¹ ≤
      (ρ ^ 2)⁻¹ + δ⁻¹ * (ρ⁻¹ - (ρ + N * δ)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have ha : 0 < ρ + N * δ := by positivity
      have hb : 0 < ρ + (N + 1 : ℕ) * δ := by positivity
      have hstep : ((ρ + (N + 1 : ℕ) * δ) ^ 2)⁻¹ ≤
          δ⁻¹ * ((ρ + N * δ)⁻¹ - (ρ + (N + 1 : ℕ) * δ)⁻¹) := by
        have h1 : δ⁻¹ * ((ρ + N * δ)⁻¹ - (ρ + (N + 1 : ℕ) * δ)⁻¹) =
            ((ρ + N * δ) * (ρ + (N + 1 : ℕ) * δ))⁻¹ := by
          rw [inv_sub_inv ha.ne' hb.ne']
          have : ρ + (N + 1 : ℕ) * δ - (ρ + N * δ) = δ := by push_cast; ring
          rw [this]
          field_simp
        rw [h1, sq]
        gcongr
        exact Nat.le_succ N
      rw [mul_sub] at ih hstep ⊢
      linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    refine (key N).trans ?_
    have : 0 ≤ δ⁻¹ * (ρ + N * δ)⁻¹ := by positivity
    rw [mul_sub, mul_inv, mul_comm ρ⁻¹]
    linarith

/-- The sum of `θ⁻²` over `δ`-separated numbers `θ ≥ ρ`. -/
private theorem sum_inv_sq_le_of_nonneg {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (h1 : ∀ j ∈ s, ρ ≤ θ j)
    (h2 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |θ j - θ k|) :
    ∑ j ∈ s, (θ j ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ + (ρ * δ)⁻¹ := by
  set f : ι → ℕ := fun j ↦ ⌊(θ j - ρ) / δ⌋₊ with hf
  have hlow : ∀ j ∈ s, ρ + f j * δ ≤ θ j := by
    intro j hj
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 (h1 j hj)) hδ.le)
    rw [le_div_iff₀ hδ] at this
    simp only [hf]
    linarith
  have hhigh : ∀ j, θ j < ρ + (f j + 1) * δ := by
    intro j
    have := Nat.lt_floor_add_one ((θ j - ρ) / δ)
    rw [div_lt_iff₀ hδ] at this
    simp only [hf]
    linarith
  have hinj : Set.InjOn f s := by
    intro j hj k hk hjk
    by_contra hne
    have := h2 j hj k hk hne
    have a := hlow j hj
    have b := hlow k hk
    have c := hhigh j
    have d := hhigh k
    rw [hjk] at a c
    have : |θ j - θ k| < δ := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith
  calc ∑ j ∈ s, (θ j ^ 2)⁻¹ ≤ ∑ j ∈ s, ((ρ + f j * δ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        gcongr
        exact hlow j hj
    _ = ∑ i ∈ s.image f, ((ρ + i * δ) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun i : ℕ ↦ ((ρ + i * δ) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ i ∈ Finset.range ((s.image f).sup id + 1), ((ρ + i * δ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ by positivity
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    _ ≤ _ := sum_range_inv_sq_le hρ hδ _

/-- The sum of `θ⁻²` over a finite family of `δ`-separated real numbers with `|θ| ≥ ρ` is at most
`2 (ρ⁻² + (ρδ)⁻¹)`. -/
theorem sum_inv_sq_le_of_separated {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (h1 : ∀ j ∈ s, ρ ≤ |θ j|)
    (h2 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |θ j - θ k|) :
    ∑ j ∈ s, (θ j ^ 2)⁻¹ ≤ 2 * ((ρ ^ 2)⁻¹ + (ρ * δ)⁻¹) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ 0 ≤ θ j), two_mul]
  refine add_le_add (sum_inv_sq_le_of_nonneg hρ hδ (fun j hj ↦ ?_) fun j hj k hk ↦ ?_) ?_
  · rw [Finset.mem_filter] at hj
    simpa [abs_of_nonneg hj.2] using h1 j hj.1
  · exact h2 j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1
  · have := sum_inv_sq_le_of_nonneg (s := s.filter fun j ↦ ¬0 ≤ θ j) (θ := fun j ↦ -θ j) hρ hδ
      (fun j hj ↦ by
        rw [Finset.mem_filter, not_le] at hj
        simpa [abs_of_neg hj.2] using h1 j hj.1)
      (fun j hj k hk hne ↦ by
        rw [neg_sub_neg, abs_sub_comm]
        exact h2 j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1 hne)
    simpa only [neg_sq] using this

/-- The family `θ⁻²` is summable if the `θ j` are `δ`-separated and `|θ j| ≥ ρ > 0`. -/
theorem summable_inv_sq_of_separated {ι : Type*} {θ : ι → ℝ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h1 : ∀ j, ρ ≤ |θ j|) (h2 : Pairwise fun j k ↦ δ ≤ |θ j - θ k|) :
    Summable fun j ↦ (θ j ^ 2)⁻¹ :=
  summable_of_sum_le (fun _ ↦ by positivity) fun _ ↦
    sum_inv_sq_le_of_separated hρ hδ (fun j _ ↦ h1 j) fun _ _ _ _ hne ↦ h2 hne

/-- The sum of `θ⁻²` over a family of `δ`-separated real numbers with `|θ| ≥ ρ` is at most
`2 (ρ⁻² + (ρδ)⁻¹)`. -/
theorem tsum_inv_sq_le_of_separated {ι : Type*} {θ : ι → ℝ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h1 : ∀ j, ρ ≤ |θ j|) (h2 : Pairwise fun j k ↦ δ ≤ |θ j - θ k|) :
    ∑' j, (θ j ^ 2)⁻¹ ≤ 2 * ((ρ ^ 2)⁻¹ + (ρ * δ)⁻¹) :=
  (summable_inv_sq_of_separated hρ hδ h1 h2).tsum_le_of_sum_le fun _ ↦
    sum_inv_sq_le_of_separated hρ hδ (fun j _ ↦ h1 j) fun _ _ _ _ hne ↦ h2 hne

end AnalysisToolkit
