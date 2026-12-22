/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Arcs, chords and the number of points of a family in an arc

For a family `z : ι → Circle` the number of its points in the open arc `(x, x + L)` is
`{j | z j ∈ Circle.exp '' Ioo x (x + L)}.ncard`, counted with repetitions.

## Main results

* `norm_circleExp_sub_circleExp_le`: a chord is at most as long as the arc.
* `two_div_pi_mul_abs_le_norm_circleExp_sub_one`: Jordan's inequality for chords.
* `exists_eq_mul_circleExp_of_norm_le`: two close points differ by a small rotation.
* `ncard_arc_le_mul`: if the arcs of length `L'` contain at most `A` points, an arc of length
  `L < N L'` contains at most `N A`.
* `ncard_arc_le_of_separated`: an arc of length `L` contains at most `L / δ + 1` points of a
  `δ`-separated family.

**Provenance.** `MarcinkiewiczZygmund/Basic.lean` of MR2312468 (same author, Apache-2.0); the
number of points is now written with `Set.ncard`.
-/

public section

open Metric Set
open scoped Real

namespace AnalysisToolkit

/-! ## Arcs and chords -/

/-- A chord of the circle is at most as long as the arc. -/
theorem norm_circleExp_sub_circleExp_le (s t : ℝ) :
    ‖(Circle.exp s : ℂ) - Circle.exp t‖ ≤ |s - t| := by
  have h : (Circle.exp s : ℂ) - Circle.exp t =
      Circle.exp t * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
    rw [mul_sub, mul_one, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Circle.norm_coe, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Jordan's inequality** for chords: a chord is at least `2 / π` times the shorter arc. -/
theorem two_div_pi_mul_abs_le_norm_circleExp_sub_one {t : ℝ} (ht : |t| ≤ π) :
    2 / π * |t| ≤ ‖(Circle.exp t : ℂ) - 1‖ := by
  rw [Circle.coe_exp, mul_comm (t : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_two, Real.norm_eq_abs]
  have h2 : |t / 2| = |t| / 2 := by rw [abs_div, abs_two]
  have h := Real.mul_le_sin (abs_nonneg (t / 2)) (by linarith)
  have h' : abs (Real.sin (abs (t / 2))) ≤ abs (Real.sin (t / 2)) := by
    rcases abs_choice (t / 2) with e | e <;> simp only [e, Real.sin_neg, abs_neg, le_refl]
  have := (h.trans (le_abs_self _)).trans h'
  rw [h2] at this
  linarith

/-- Each point of the circle is a rotation of any other one by an angle at most `π`. -/
private theorem exists_eq_mul_circleExp (z w : Circle) :
    ∃ t : ℝ, |t| ≤ π ∧ z = w * Circle.exp t := by
  refine ⟨Complex.arg (z / w : Circle), Complex.abs_arg_le_pi _, ?_⟩
  rw [Circle.exp_arg, mul_div_cancel]

/-- A point at distance at most `δ` of `z` is `z e^{it}` with `|t| ≤ π δ / 2`. -/
theorem exists_eq_mul_circleExp_of_norm_le {z w : Circle} {δ : ℝ}
    (h : ‖(z : ℂ) - w‖ ≤ δ) : ∃ t : ℝ, |t| ≤ π / 2 * δ ∧ w = z * Circle.exp t := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_mul_circleExp w z
  refine ⟨t, ?_, rfl⟩
  have h1 : ‖(z : ℂ) - (z * Circle.exp t : Circle)‖ = ‖(Circle.exp t : ℂ) - 1‖ := by
    rw [Circle.coe_mul, ← mul_one_sub, norm_mul, Circle.norm_coe, one_mul, norm_sub_rev]
  have h2 := (two_div_pi_mul_abs_le_norm_circleExp_sub_one ht).trans (h1 ▸ h)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ π / 2)
  rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at h3

/-! ## Points in an arc -/

/-- The number of points of a family in the open arc `(x, x + L)`. -/
private noncomputable def arcCard {ι : Type*} (z : ι → Circle) (x L : ℝ) : ℕ :=
  Nat.card {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j}

private theorem arcCard_eq_ncard {ι : Type*} (z : ι → Circle) (x L : ℝ) :
    arcCard z x L = {j | z j ∈ Circle.exp '' Ioo x (x + L)}.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp only [mem_ofPred_eq, mem_image])

/-- An arc of length `L < N L'` is covered by `N` arcs of length `L'`. -/
private theorem arcCard_le_mul {ι : Type*} [Finite ι] {z : ι → Circle} {L L' A : ℝ} {N : ℕ}
    (hN : L < N * L') (hA : ∀ x, (arcCard z x L' : ℝ) ≤ A) (x : ℝ) :
    (arcCard z x L : ℝ) ≤ N * A := by
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA x)
  rcases le_or_gt L 0 with hL | hL
  · have : IsEmpty {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j} :=
      ⟨fun ⟨_, t, ht, _⟩ ↦ by linarith [ht.1, ht.2]⟩
    rw [arcCard, Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg _) hN0.symm
  set d := L / N with hd
  have hdpos : 0 < d := div_pos hL hNpos
  have hNd : N * d = L := mul_div_cancel₀ L hN0
  have hdL : d < L' := by
    rw [hd, div_lt_iff₀ hNpos, mul_comm]
    exact hN
  set y : ℕ → ℝ := fun i ↦ x + i * d - (L' - d) / 2 with hy
  have hsub : {j : ι | ∃ t ∈ Ioo x (x + L), Circle.exp t = z j} ⊆
      ⋃ i ∈ Finset.range N, {j : ι | ∃ t ∈ Ioo (y i) (y i + L'), Circle.exp t = z j} := by
    rintro j ⟨t, ht, e⟩
    have h0 : 0 ≤ (t - x) / d := div_nonneg (by linarith [ht.1]) hdpos.le
    have h1 := (le_div_iff₀ hdpos).1 (Nat.floor_le h0)
    have h2 := (div_lt_iff₀ hdpos).1 (Nat.lt_floor_add_one ((t - x) / d))
    have hi : ⌊(t - x) / d⌋₊ < N := by
      rw [Nat.floor_lt h0, div_lt_iff₀ hdpos, hNd]
      linarith [ht.2]
    refine mem_biUnion (Finset.mem_range.2 hi) ⟨t, ⟨?_, ?_⟩, e⟩
    · simp only [hy]
      linarith
    · simp only [hy]
      linarith
  have hcard := (ncard_le_ncard hsub (toFinite _)).trans (Finset.set_ncard_biUnion_le _ _)
  calc (arcCard z x L : ℝ) ≤ ∑ i ∈ Finset.range N, (arcCard z (y i) L' : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ _i ∈ Finset.range N, A := Finset.sum_le_sum fun i _ ↦ hA _
    _ = N * A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- An arc of length `L` contains at most `L / δ + 1` points of a `δ`-separated family. -/
private theorem arcCard_le_of_separated {ι : Type*} {z : ι → Circle} {δ L : ℝ} (hδ : 0 < δ)
    (hz : ∀ j k, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖) (hL : 0 ≤ L) (x : ℝ) :
    (arcCard z x L : ℝ) ≤ L / δ + 1 := by
  have h (j : {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j}) := j.property
  choose t ht he using h
  have h0 (j) : 0 ≤ (t j - x) / δ := div_nonneg (by linarith [(ht j).1]) hδ.le
  have hlt (j) : ⌊(t j - x) / δ⌋₊ < ⌊L / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (by linarith [(ht j).2]) hδ.le))
  have hinj : Function.Injective fun j ↦ (⟨_, hlt j⟩ : Fin (⌊L / δ⌋₊ + 1)) := by
    intro j k hjk
    by_contra hne
    have hf : ⌊(t j - x) / δ⌋₊ = ⌊(t k - x) / δ⌋₊ := Fin.mk.inj_iff.1 hjk
    have h1 : δ ≤ |t j - t k| := by
      refine (hz j.val k.val fun e ↦ hne (Subtype.ext e)).trans ?_
      rw [← he j, ← he k]
      exact norm_circleExp_sub_circleExp_le _ _
    have h2 : |(t j - x) / δ - (t k - x) / δ| < 1 := by
      have a1 := Nat.floor_le (h0 j)
      have a2 := Nat.lt_floor_add_one ((t j - x) / δ)
      have b1 := Nat.floor_le (h0 k)
      have b2 := Nat.lt_floor_add_one ((t k - x) / δ)
      rw [hf] at a1 a2
      rw [abs_lt]
      constructor <;> linarith
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
    exact absurd h1 (not_le.2 h2)
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at hc
  calc (arcCard z x L : ℝ) ≤ (⌊L / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ L / δ + 1 := by
      gcongr
      exact Nat.floor_le (div_nonneg hL hδ.le)

/-! ## Statements -/

/-- If every arc of length `L'` contains at most `A` points of a finite family, then an arc of
length `L < N L'` contains at most `N A`. -/
theorem ncard_arc_le_mul {ι : Type*} [Finite ι] {z : ι → Circle} {L L' A : ℝ} {N : ℕ}
    (hN : L < N * L') (hA : ∀ x, ({j | z j ∈ Circle.exp '' Ioo x (x + L')}.ncard : ℝ) ≤ A)
    (x : ℝ) : ({j | z j ∈ Circle.exp '' Ioo x (x + L)}.ncard : ℝ) ≤ N * A := by
  simp only [← arcCard_eq_ncard] at hA ⊢
  exact arcCard_le_mul hN hA x

/-- An arc of length `L` contains at most `L / δ + 1` points of a `δ`-separated family. -/
theorem ncard_arc_le_of_separated {ι : Type*} {z : ι → Circle} {δ L : ℝ} (hδ : 0 < δ)
    (hz : Pairwise fun j k ↦ δ ≤ dist (z j) (z k)) (hL : 0 ≤ L) (x : ℝ) :
    ({j | z j ∈ Circle.exp '' Ioo x (x + L)}.ncard : ℝ) ≤ L / δ + 1 := by
  rw [← arcCard_eq_ncard]
  refine arcCard_le_of_separated hδ (fun j k hjk ↦ ?_) hL x
  rw [← dist_eq_norm]
  exact hz hjk

end AnalysisToolkit
