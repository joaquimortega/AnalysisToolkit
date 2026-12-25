/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Defs

/-!
# Monomials and trigonometric polynomials on the torus

Algebraic identities for the monomials and the trigonometric polynomials of the torus
`ι → Circle`, and the uniform density of the trigonometric polynomials in the continuous functions.

## Main results

* `AnalysisToolkit.Torus.exists_trigPoly_near`: trigonometric polynomials are uniformly dense.

**Provenance.** Formalization of MR4608510, `HilbertPoints/Torus/Basic.lean`, copied there from
MR4386412, `IdempotentHardy/Torus.lean`, same author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

open scoped Pointwise

public noncomputable section

namespace AnalysisToolkit.Torus

variable {ι κ : Type*}

/-- A monomial is the coercion of a point of the circle. -/
private theorem mono_eq_coe (α : ι →₀ ℤ) (z : ι → Circle) :
    mono α z = ((α.prod fun i n ↦ z i ^ n : Circle) : ℂ) := by
  change _ = Circle.coeHom (α.prod fun i n ↦ z i ^ n)
  rw [map_finsuppProd]
  exact Finsupp.prod_congr fun i _ ↦ (Circle.coe_zpow _ _).symm

/-- The monomial of frequency `0` is `1`. -/
theorem mono_zero (z : ι → Circle) : mono 0 z = 1 := by simp [mono]

/-- Monomials are multiplicative in the frequency. -/
theorem mono_add (α β : ι →₀ ℤ) (z : ι → Circle) : mono (α + β) z = mono α z * mono β z := by
  classical
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    fun i m n ↦ zpow_add₀ (Circle.coe_ne_zero (z i)) m n

/-- The monomial of frequency `-α` is the conjugate of that of `α`. -/
theorem mono_neg (α : ι →₀ ℤ) (z : ι → Circle) : mono (-α) z = conj (mono α z) := by
  have h : ‖mono α z‖ = 1 := by rw [mono_eq_coe, Circle.norm_coe]
  rw [← Complex.inv_eq_conj h]
  exact eq_inv_of_mul_eq_one_left (by rw [← mono_add, neg_add_cancel, mono_zero])

/-- `z^(α - β)` is `z^α` times the conjugate of `z^β`. -/
theorem mono_sub (α β : ι →₀ ℤ) (z : ι → Circle) :
    mono (α - β) z = mono α z * conj (mono β z) := by
  rw [sub_eq_add_neg, mono_add, mono_neg]

/-- The monomial with frequency `n` in the variable `i` and `0` in the others is `z_i ^ n`. -/
theorem mono_single (i : ι) (n : ℤ) (z : ι → Circle) :
    mono (Finsupp.single i n) z = (z i : ℂ) ^ n := by
  simp [mono]

/-- Monomials are multiplicative on the torus. -/
theorem mono_apply_mul (α : ι →₀ ℤ) (z w : ι → Circle) :
    mono α (z * w) = mono α z * mono α w := by
  simp only [mono, Finsupp.prod, Pi.mul_apply, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]

/-- Monomials take the value `1` at the unit of the torus. -/
theorem mono_apply_one (α : ι →₀ ℤ) : mono α (1 : ι → Circle) = 1 := by
  simp [mono, Finsupp.prod]

/-- Monomials are unimodular. -/
theorem norm_mono (α : ι →₀ ℤ) (z : ι → Circle) : ‖mono α z‖ = 1 := by
  rw [mono_eq_coe, Circle.norm_coe]

/-- Monomials are continuous. -/
theorem continuous_mono (α : ι →₀ ℤ) : Continuous (mono α) := by
  unfold mono Finsupp.prod
  exact continuous_finsetProd _ fun i _ ↦
    (continuous_subtypeVal.comp (continuous_apply i)).zpow₀ _
      fun z ↦ Or.inl (Circle.coe_ne_zero (z i))

/-- Trigonometric polynomials are continuous. -/
theorem continuous_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : Continuous (trigPoly c) := by
  unfold trigPoly Finsupp.sum
  exact continuous_finsetSum _ fun α _ ↦ continuous_const.mul (continuous_mono α)

/-- `trigPoly` is additive in the coefficients. -/
theorem trigPoly_add (c c' : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (c + c') z = trigPoly c z + trigPoly c' z := by
  classical
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- The trigonometric polynomial with the single coefficient `a` at `α` is `a z^α`. -/
theorem trigPoly_single (α : ι →₀ ℤ) (a : ℂ) (z : ι → Circle) :
    trigPoly (Finsupp.single α a) z = a * mono α z := by
  simp [trigPoly]

/-- The monomials at a point, as a character of the group of frequencies. -/
private def monoChar (z : ι → Circle) : AddChar (ι →₀ ℤ) ℂ where
  toFun α := mono α z
  map_zero_eq_one' := mono_zero z
  map_add_eq_mul' α β := mono_add α β z

/-- The maps `monoMap a` are continuous. -/
theorem continuous_monoMap (a : κ → ι →₀ ℤ) : Continuous (monoMap a) := by
  refine continuous_pi fun k ↦ ?_
  unfold monoMap Finsupp.prod
  exact continuous_finsetProd _ fun i _ ↦ (continuous_apply i).zpow _

/-- The monomial of a finite sum of frequencies is the product of the monomials. -/
theorem mono_sum {κ : Type*} (s : Finset κ) (a : κ → ι →₀ ℤ) (z : ι → Circle) :
    mono (∑ k ∈ s, a k) z = ∏ k ∈ s, mono (a k) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [mono_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, mono_add, ih]

/-- The components of `monoMap` are monomials. -/
theorem coe_monoMap (a : κ → ι →₀ ℤ) (z : ι → Circle) (k : κ) :
    (monoMap a z k : ℂ) = mono (a k) z :=
  (mono_eq_coe (a k) z).symm

/-- At the point that is `w` in the variable `i` and `1` in the others, `z^α` equals `w ^ α_i`. -/
theorem mono_mulSingle [DecidableEq ι] (α : ι →₀ ℤ) (i : ι) (w : Circle) :
    mono α (Pi.mulSingle i w) = (w : ℂ) ^ α i := by
  rw [mono, Finsupp.prod, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, Circle.coe_one, one_zpow]
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, zpow_zero]

/-- The value of a trigonometric polynomial at a point is a `Finsupp.linearCombination` of the
values of the monomials. -/
theorem trigPoly_eq_linearCombination (c : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly c z = Finsupp.linearCombination ℂ (fun α ↦ mono α z) c :=
  rfl

/-- The trigonometric polynomial with coefficients `a c_α` is `a` times the one with coefficients
`c_α`. -/
theorem trigPoly_smul (a : ℂ) (c : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (a • c) z = a * trigPoly c z := by
  simp only [trigPoly_eq_linearCombination, map_smul, smul_eq_mul]

/-- The trigonometric polynomial of a difference of coefficients is the difference of the
trigonometric polynomials. -/
theorem trigPoly_sub (c c' : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (c - c') z = trigPoly c z - trigPoly c' z := by
  classical
  exact Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _

/-- `trigPoly` commutes with finite sums of coefficients. -/
theorem trigPoly_sum {κ : Type*} (s : Finset κ) (c : κ → (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (∑ k ∈ s, c k) z = ∑ k ∈ s, trigPoly (c k) z := by
  classical
  exact (Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _).symm

/-- The monomial of frequency `α` at the point `monoMap a z` is the monomial at `z` of frequency
`∑ α_k a_k`. -/
theorem mono_monoMap (a : κ → ι →₀ ℤ) (α : κ →₀ ℤ) (z : ι → Circle) :
    mono α (monoMap a z) = mono (α.sum fun k n ↦ n • a k) z := by
  induction α using Finsupp.induction_linear with
  | zero => simp [mono_zero]
  | add α β hα hβ =>
    rw [mono_add, hα, hβ, ← mono_add, Finsupp.sum_add_index' (h := fun k n ↦ n • a k)
      (fun k ↦ zero_smul ℤ (a k)) fun k m n ↦ add_smul m n (a k)]
  | single k n =>
    rw [mono_single, Finsupp.sum_single_index (h := fun k n ↦ n • a k) (zero_smul ℤ (a k)),
      coe_monoMap]
    exact ((monoChar z).map_zsmul_eq_zpow n (a k)).symm

/-- The trigonometric polynomials are uniformly dense in the continuous functions. -/
theorem exists_trigPoly_near {F : (ι → Circle) → ℂ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (ι →₀ ℤ) →₀ ℂ, ∀ z, ‖F z - trigPoly c z‖ < ε := by
  let M : (ι →₀ ℤ) → C(ι → Circle, ℂ) := fun α ↦ ⟨mono α, continuous_mono α⟩
  let A := StarAlgebra.adjoin ℂ (range M)
  have hsep : A.toSubalgebra.SeparatesPoints := by
    intro z w hzw
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hzw
    refine ⟨_, ⟨M (Finsupp.single i 1),
      StarAlgebra.subset_adjoin ℂ _ (mem_range_self _), rfl⟩, ?_⟩
    simpa [M, mono_single, Circle.coe_inj] using hi
  have hA := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : (⟨F, hF⟩ : C(ι → Circle, ℂ)) ∈ closure (A : Set C(ι → Circle, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hA]
    trivial
  obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  have hsub : (Submonoid.closure (range M ∪ star (range M)) : Set C(ι → Circle, ℂ)) ⊆ range M := by
    intro G hG
    induction hG using Submonoid.closure_induction with
    | mem G hG =>
      rcases hG with hG | hG
      · exact hG
      · obtain ⟨α, hα⟩ := Set.mem_star.1 hG
        refine ⟨-α, ?_⟩
        rw [← star_star G, ← hα]
        ext z
        exact mono_neg α z
    | one => exact ⟨0, by ext z; exact mono_zero z⟩
    | mul G H _ _ hG hH =>
      obtain ⟨α, rfl⟩ := hG
      obtain ⟨β, rfl⟩ := hH
      exact ⟨α + β, by ext z; exact mono_add α β z⟩
  have hspan : G ∈ Submodule.span ℂ (range M) := by
    have h : G ∈ A.toSubalgebra.toSubmodule := hG
    rw [StarAlgebra.adjoin_eq_span] at h
    exact Submodule.span_mono hsub h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  refine ⟨c, fun z ↦ ?_⟩
  have := (ContinuousMap.dist_lt_iff hε).1 hdist z
  simpa [dist_eq_norm, trigPoly, Finsupp.sum, M] using this

end AnalysisToolkit.Torus
