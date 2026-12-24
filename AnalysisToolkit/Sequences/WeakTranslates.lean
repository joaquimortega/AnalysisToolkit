/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sequences.WeakLimits

/-!
# Weak limits of translates of a set

## Main definitions

* `AnalysisToolkit.IsWeakTranslateLimit Λ Γ`: `Γ` is a weak limit of translates of `Λ`.

## Main results

* `exists_subseq_isWeakTranslateLimit`: in a proper space every sequence of translates of a set has
  a weakly convergent subsequence, with a closed limit.
* `IsWeakTranslateLimit.le_dist`: a uniform separation passes to the limit.

**Provenance.** `ulimSet` of `OrtegaCerdaSeip/Beurling/WeakLimits.lean` of MR3223467 (same author,
Apache-2.0).
-/

@[expose] public noncomputable section

open Set Filter

namespace AnalysisToolkit

/-- `Γ` is a **weak limit of translates** of `Λ`: there are translations `x j` such that `Λ + x j`
converges weakly to `Γ`. This determines `Γ` only up to closure, so `Γ` need not be closed. -/
def IsWeakTranslateLimit {E : Type*} [SeminormedAddCommGroup E] (Λ Γ : Set E) : Prop :=
  ∃ x : ℕ → E, TendstoSetWeakly (fun j ↦ (· + x j) '' Λ) atTop Γ

/-- **Compactness of translates**: in a proper space, every sequence of translates of `Λ` has a
subsequence that converges weakly to a closed weak limit of translates of `Λ`. -/
theorem exists_subseq_isWeakTranslateLimit {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    (Λ : Set E) (x : ℕ → E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ, IsClosed Γ ∧ IsWeakTranslateLimit Λ Γ ∧
      TendstoSetWeakly (fun j ↦ (· + x (φ j)) '' Λ) atTop Γ := by
  obtain ⟨φ, Γ, hφ, hc, h⟩ := exists_subseq_tendstoSetWeakly fun j ↦ (· + x j) '' Λ
  exact ⟨φ, hφ, Γ, hc, ⟨_, h⟩, h⟩

/-- A uniform separation passes from a set to its weak limits of translates. -/
theorem IsWeakTranslateLimit.le_dist {E : Type*} [NormedAddCommGroup E] {Λ Γ : Set E} {δ : ℝ}
    (h : IsWeakTranslateLimit Λ Γ) (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b := by
  obtain ⟨x, hx⟩ := h
  refine hx.le_dist (.of_forall fun i ↦ ?_)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  simpa using hδ a ha b hb fun h ↦ hab (by rw [h])

end AnalysisToolkit
