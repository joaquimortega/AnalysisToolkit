/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.Blaschke

/-!
# Division of a bounded holomorphic function by its zeros

If `f` is holomorphic in the upper half-plane, `|f| ≤ C`, and `f` vanishes at the points of a
family `Z` of distinct points, finite or infinite, then `f = B h`, with `B` the Blaschke product of
`Z` and `h` holomorphic with the same bound `|h| ≤ C`. In particular `|f| ≤ C |B|`.

## Main results

* `exists_eq_mul_of_simple_zeros`: division of holomorphic functions, for simple zeros.
* `exists_eq_halfPlaneBlaschkeFactor_mul`: division by one Blaschke factor (the Schwarz lemma).
* `norm_le_mul_prod_pseudoHyperbolicHalfPlane`: `|f(z)| ≤ C ∏_{j ∈ S} |(z - z_j) / (z - z̄_j)|`.
* `exists_eq_halfPlaneBlaschkeProd_mul`, `norm_le_mul_norm_halfPlaneBlaschkeProd`: division by the
  Blaschke product.
* `summable_im_div_of_bounded`: the zeros of a bounded function satisfy the Blaschke condition.

**Provenance.** `InterpolationConstant/{HalfPlane, Blaschke}.lean` of MR2036925 and
`OrtegaCerdaSeip/Products/Blaschke.lean` of MR2500512 (same author, Apache-2.0). They have the
division by one factor and the inequalities; the factorization `f = B h` for an infinite product
and the Blaschke condition for the zeros are consequences added here.
-/

public section

open Complex Filter Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ} {f : ℂ → ℂ} {C : ℝ} {z : ℂ}

/-- Division by a holomorphic function with simple zeros: if `f` and `s` are holomorphic in the open
set `V`, all zeros of `s` in `V` are simple and `f` vanishes at each of them, then `f = h s` in `V`
with `h` holomorphic. -/
theorem exists_eq_mul_of_simple_zeros {V : Set ℂ} (hV : IsOpen V) {f s : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) (hs : DifferentiableOn ℂ s V)
    (hsimple : ∀ z ∈ V, s z = 0 → deriv s z ≠ 0) (hzero : ∀ z ∈ V, s z = 0 → f z = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧ ∀ z ∈ V, f z = h z * s z := by
  let h : ℂ → ℂ := fun z ↦ if s z = 0 then deriv f z / deriv s z else f z / s z
  refine ⟨h, fun z₀ hz₀ ↦ DifferentiableAt.differentiableWithinAt ?_, fun z hz ↦ ?_⟩
  · have hVz := hV.mem_nhds hz₀
    have hfa := hf.differentiableAt hVz
    have hsa := hs.differentiableAt hVz
    by_cases h0 : s z₀ = 0
    · have hdf := ((Complex.differentiableOn_dslope hVz).2 hf).differentiableAt hVz
      have hds := ((Complex.differentiableOn_dslope hVz).2 hs).differentiableAt hVz
      have hne : dslope s z₀ z₀ ≠ 0 := by
        rw [dslope_same]
        exact hsimple z₀ hz₀ h0
      refine (hdf.fun_div hds hne).congr_of_eventuallyEq ?_
      filter_upwards [hds.continuousAt.eventually_ne hne] with z hz
      by_cases hzz : z = z₀
      · subst hzz
        simp [h, h0]
      have e1 := sub_smul_dslope s z₀ z
      have e2 := sub_smul_dslope f z₀ z
      rw [h0, sub_zero, smul_eq_mul] at e1
      rw [hzero z₀ hz₀ h0, sub_zero, smul_eq_mul] at e2
      have hsz : s z ≠ 0 := e1 ▸ mul_ne_zero (sub_ne_zero.2 hzz) hz
      simp only [h, hsz, ite_false]
      rw [← e1, ← e2, mul_div_mul_left _ _ (sub_ne_zero.2 hzz)]
    · refine (hfa.fun_div hsa h0).congr_of_eventuallyEq ?_
      filter_upwards [hsa.continuousAt.eventually_ne h0] with z hz
      simp [h, hz]
  · by_cases h0 : s z = 0
    · simp [h0, hzero z hz h0]
    · simp [h, h0]

/-- Division by one Blaschke factor (the Schwarz lemma in the upper half-plane): a holomorphic
function with `|f| ≤ C` in the upper half-plane and `f(a) = 0` is `f = b_a h`, with `h` holomorphic
and `|h| ≤ C`. -/
theorem exists_eq_halfPlaneBlaschkeFactor_mul (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) {a : ℂ} (ha : 0 < a.im) (hfa : f a = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖h z‖ ≤ C) ∧
      ∀ z ∈ upperHalfPlaneSet, f z = halfPlaneBlaschkeFactor a z * h z := by
  let s : ℂ → ℂ := fun z ↦ (z - a) / (z - conj a)
  have hs : MapsTo s upperHalfPlaneSet (Metric.ball 0 1) := fun z hz ↦
    mem_ball_zero_iff.2 (pseudoHyperbolicHalfPlane_lt_one hz ha)
  have hsd : DifferentiableOn ℂ s upperHalfPlaneSet := fun z hz ↦
    ((differentiableAt_id.sub_const a).fun_div (differentiableAt_id.sub_const (conj a))
      (sub_conj_ne_zero_of_im_add_pos (add_pos hz ha))).differentiableWithinAt
  have hmaps : MapsTo (halfPlaneOfDisc a) (Metric.ball 0 1) upperHalfPlaneSet :=
    (bijOn_halfPlaneOfDisc ha).mapsTo
  set F := f ∘ halfPlaneOfDisc a
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hf.comp (differentiableOn_halfPlaneOfDisc a) hmaps
  have hF0 : F 0 = 0 := by simp [F, hfa]
  have hFs : ∀ z ∈ upperHalfPlaneSet, F (s z) = f z := fun z hz ↦
    congrArg f (halfPlaneOfDisc_div ha hz)
  refine ⟨fun z ↦ cexp (arg (a ^ 2 + 1) * I) * dslope F 0 (s z), ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2 hF).comp hsd
      hs).const_mul _
  · rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := C) hF
      (fun w hw ↦ by rw [hF0, mem_closedBall_zero_iff]; exact hC _ (hmaps hw)) (hs hz)
  · have h1 := sub_smul_dslope F 0 (s z)
    rw [hF0, sub_zero, sub_zero, smul_eq_mul, hFs z hz] at h1
    rw [halfPlaneBlaschkeFactor, exp_neg, ← h1, mul_mul_mul_comm, inv_mul_cancel₀ (exp_ne_zero _),
      one_mul]

/-- The Schwarz lemma for finitely many zeros: a holomorphic function with `|f| ≤ C` in the upper
half-plane that vanishes at the distinct points `z_j`, `j ∈ S`, satisfies
`|f(z)| ≤ C ∏_{j ∈ S} |(z - z_j) / (z - z̄_j)|`. -/
theorem norm_le_mul_prod_pseudoHyperbolicHalfPlane (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) {S : Finset ι} (hZ : ∀ j ∈ S, 0 < (Z j).im)
    (hinj : InjOn Z S) (h0 : ∀ j ∈ S, f (Z j) = 0) (hz : 0 < z.im) :
    ‖f z‖ ≤ C * ∏ j ∈ S, pseudoHyperbolicHalfPlane z (Z j) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using hC z hz
  | insert a S ha ih =>
    have haS := Finset.mem_insert_self a S
    have hS : ∀ j ∈ S, j ∈ insert a S := fun j ↦ Finset.mem_insert_of_mem
    obtain ⟨h, hh, hhC, hfh⟩ := exists_eq_halfPlaneBlaschkeFactor_mul hf hC (hZ a haS) (h0 a haS)
    have hh0 : ∀ j ∈ S, h (Z j) = 0 := by
      intro j hj
      have e := hfh (Z j) (hZ j (hS j hj))
      rw [h0 j (hS j hj)] at e
      refine (mul_eq_zero.1 e.symm).resolve_left fun h1 ↦ ?_
      rw [halfPlaneBlaschkeFactor_eq_zero_iff (sub_conj_ne_zero_of_im_add_pos
        (add_pos (hZ j (hS j hj)) (hZ a haS)))] at h1
      exact ha (hinj (hS j hj) haS h1 ▸ hj)
    have h2 := ih hh hhC (fun j hj ↦ hZ j (hS j hj)) (hinj.mono fun j hj ↦ hS j hj) hh0
    rw [Finset.prod_insert ha, hfh z hz, norm_mul, norm_halfPlaneBlaschkeFactor, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (pseudoHyperbolicHalfPlane_nonneg _ _)

/-- The Schwarz lemma for the zeros `z_j`: a holomorphic function with `|f| ≤ C` in the upper
half-plane that vanishes at the distinct points `z_j` satisfies `|f| ≤ C |B|`, where `B` is their
Blaschke product. -/
theorem norm_le_mul_norm_halfPlaneBlaschkeProd (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) (hZ : ∀ j, 0 < (Z j).im)
    (hinj : Function.Injective Z) (h0 : ∀ j, f (Z j) = 0) (hz : 0 < z.im) :
    ‖f z‖ ≤ C * ‖halfPlaneBlaschkeProd Z z‖ :=
  ge_of_tendsto' ((hasProd_pseudoHyperbolicHalfPlane hZ hz).const_mul C) fun _ ↦
    norm_le_mul_prod_pseudoHyperbolicHalfPlane hf hC (fun j _ ↦ hZ j) hinj.injOn
      (fun j _ ↦ h0 j) hz

/-- The distinct zeros `z_j` of a bounded holomorphic function in the upper half-plane that is not
identically `0` satisfy the Blaschke condition `∑ Im z_j / (1 + |z_j|²) < ∞`. -/
theorem summable_im_div_of_bounded (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) (hZ : ∀ j, 0 < (Z j).im)
    (hinj : Function.Injective Z) (h0 : ∀ j, f (Z j) = 0) (hz : 0 < z.im) (hfz : f z ≠ 0) :
    Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2) := by
  by_contra hs
  have := norm_le_mul_norm_halfPlaneBlaschkeProd hf hC hZ hinj h0 hz
  rw [halfPlaneBlaschkeProd_eq_zero_of_not_summable hZ hs hz, norm_zero, mul_zero] at this
  exact hfz (norm_le_zero_iff.1 this)

/-- Under the Blaschke condition, the Blaschke product of distinct points has simple zeros. -/
theorem deriv_halfPlaneBlaschkeProd_ne_zero (hZ : ∀ j, 0 < (Z j).im)
    (hinj : Function.Injective Z) (hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) (j : ι) :
    deriv (halfPlaneBlaschkeProd Z) (Z j) ≠ 0 := by
  intro h
  have h1 := two_mul_im_mul_norm_deriv_halfPlaneBlaschkeProd hZ j
  have h2 : Summable fun k : {k // k ≠ j} ↦ (Z k).im / (1 + ‖Z k‖ ^ 2) :=
    hs.comp_injective Subtype.val_injective
  rw [h, norm_zero, mul_zero, eq_comm, norm_eq_zero,
    halfPlaneBlaschkeProd_eq_zero_iff (Z := fun k : {k // k ≠ j} ↦ Z k) (fun k ↦ hZ k) h2
      (hZ j)] at h1
  obtain ⟨k, hk⟩ := h1
  exact k.property (hinj hk)

/-- Division by a Blaschke product: a holomorphic function with `|f| ≤ C` in the upper half-plane
that vanishes at the distinct points `z_j` is `f = B h`, where `B` is the Blaschke product of the
points and `h` is holomorphic with `|h| ≤ C`. -/
theorem exists_eq_halfPlaneBlaschkeProd_mul (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) (hZ : ∀ j, 0 < (Z j).im)
    (hinj : Function.Injective Z) (h0 : ∀ j, f (Z j) = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖h z‖ ≤ C) ∧
      ∀ z ∈ upperHalfPlaneSet, f z = halfPlaneBlaschkeProd Z z * h z := by
  have hB := fun (z : ℂ) (hz : 0 < z.im) ↦
    norm_le_mul_norm_halfPlaneBlaschkeProd hf hC hZ hinj h0 hz
  by_cases hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)
  swap
  · refine ⟨fun _ ↦ 0, differentiableOn_const 0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hC z hz)
    · have := hB z hz
      rw [halfPlaneBlaschkeProd_eq_zero_of_not_summable hZ hs hz, norm_zero, mul_zero] at this
      rw [mul_zero, norm_le_zero_iff.1 this]
  have hBd := differentiableOn_halfPlaneBlaschkeProd hZ
  have hsimple : ∀ z ∈ upperHalfPlaneSet, halfPlaneBlaschkeProd Z z = 0 →
      deriv (halfPlaneBlaschkeProd Z) z ≠ 0 := fun z hz hz0 ↦ by
    obtain ⟨j, rfl⟩ := (halfPlaneBlaschkeProd_eq_zero_iff hZ hs hz).1 hz0
    exact deriv_halfPlaneBlaschkeProd_ne_zero hZ hinj hs j
  obtain ⟨h, hh, hfh⟩ := exists_eq_mul_of_simple_zeros isOpen_upperHalfPlaneSet hf hBd hsimple
    fun z hz hz0 ↦ norm_le_zero_iff.1 (by simpa [hz0] using hB z hz)
  have hoff : ∀ z ∈ upperHalfPlaneSet, halfPlaneBlaschkeProd Z z ≠ 0 → ‖h z‖ ≤ C :=
    fun z hz hz0 ↦ by
      have h1 := hB z hz
      rw [hfh z hz, norm_mul] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hz0)
  refine ⟨h, hh, fun z hz ↦ ?_, fun z hz ↦ (hfh z hz).trans (mul_comm _ _)⟩
  by_cases hz0 : halfPlaneBlaschkeProd Z z = 0
  · have hU := isOpen_upperHalfPlaneSet.mem_nhds hz
    have hc := (hh.differentiableAt hU).continuousAt.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ))
    refine le_of_tendsto hc ?_
    filter_upwards [(hBd.differentiableAt hU).hasDerivAt.eventually_ne (c := 0) (hsimple z hz hz0),
      nhdsWithin_le_nhds hU] with w hw hwU using hoff w hwU hw
  · exact hoff z hz hz0

end AnalysisToolkit
