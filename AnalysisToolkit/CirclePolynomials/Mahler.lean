/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Mahler's inequality for the derivative

For a polynomial `q` of degree at most `n`, the Mahler measure satisfies `M(q') ≤ n M(q)`.

## Main results

* `mahlerMeasure_derivative_le`.

## Implementation notes

`q` is compared with the polynomial `R` obtained by reflecting the roots of `q` outside the closed
unit disc: `|q'| ≤ |R'|` on the circle, and Gauss-Lucas applies to `R`. The comparison is only
needed off the roots of `q`, so no continuity argument is used.

**Provenance.** `MarcinkiewiczZygmund/Bernstein.lean` of MR2312468 (same author, Apache-2.0).
Neither Mathlib nor Tau Ceti has the inequality.
-/

public section

open MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

/-! ## Mahler's inequality -/

/-- The logarithmic derivative of a product of polynomials. -/
private lemma eval_derivative_prod_div (z : ℂ) (s : Multiset ℂ[X]) (h : ∀ f ∈ s, f.eval z ≠ 0) :
    s.prod.derivative.eval z / s.prod.eval z =
      (s.map fun f ↦ f.derivative.eval z / f.eval z).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons f s ih =>
    have hf : f.eval z ≠ 0 := h f (Multiset.mem_cons_self _ _)
    have hs : ∀ g ∈ s, g.eval z ≠ 0 := fun g hg ↦ h g (Multiset.mem_cons_of_mem hg)
    have hs0 : s.prod.eval z ≠ 0 := by
      rw [eval_multiset_prod]
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨g, hg, hg0⟩ := Multiset.mem_map.1 h0
      exact hs g hg hg0
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← ih hs, derivative_mul,
      eval_add, eval_mul, eval_mul, eval_mul]
    field_simp

/-- The factor of the reflected polynomial attached to the root `α`. -/
private noncomputable def reflFactor (α : ℂ) : ℂ[X] :=
  if ‖α‖ ≤ 1 then X - C α else 1 - C (starRingEnd ℂ α) * X

/-- On the circle the reflected factor has the modulus of `z - α`. -/
private lemma norm_eval_reflFactor {z : ℂ} (hz : ‖z‖ = 1) (α : ℂ) :
    ‖(reflFactor α).eval z‖ = ‖z - α‖ := by
  unfold reflFactor
  split_ifs
  · simp
  · have h1 : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj']; simp [hz]
    have h2 : 1 - starRingEnd ℂ α * z = z * starRingEnd ℂ (z - α) := by
      rw [map_sub, mul_sub, h1, mul_comm]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [h2, norm_mul, Complex.norm_conj, hz, one_mul]

/-- The reflected factor has degree `1` and leading coefficient of modulus `max 1 |α|`. -/
private lemma norm_leadingCoeff_reflFactor (α : ℂ) :
    ‖(reflFactor α).leadingCoeff‖ = max 1 ‖α‖ ∧ (reflFactor α).natDegree = 1 := by
  unfold reflFactor
  split_ifs with h
  · rw [leadingCoeff_X_sub_C, natDegree_X_sub_C, max_eq_left h]
    simp
  · have h0 : starRingEnd ℂ α ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      simp at h
    have e : (1 - C (starRingEnd ℂ α) * X : ℂ[X]) = C (-starRingEnd ℂ α) * X + C 1 := by
      rw [C_neg, C_1]; ring
    rw [e, leadingCoeff_linear (neg_ne_zero.2 h0), natDegree_linear (neg_ne_zero.2 h0),
      norm_neg, Complex.norm_conj, max_eq_right (le_of_not_ge h)]
    simp

/-- The zero of the reflected factor lies in the closed unit disc. -/
private lemma norm_le_one_of_eval_reflFactor_eq_zero {α z : ℂ}
    (h : (reflFactor α).eval z = 0) : ‖z‖ ≤ 1 := by
  unfold reflFactor at h
  split_ifs at h with hα
  · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
    rwa [h]
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at h
    have := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg z]

/-- The real and imaginary parts of the terms of `z q'/q` and of `z R'/R`. -/
private lemma reflFactor_logDeriv {α z : ℂ} (hz : ‖z‖ = 1) (hzα : z - α ≠ 0) :
    |(z / (z - α)).re| ≤
        (z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).re ∧
      (z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).im =
        (z / (z - α)).im := by
  have hN : 0 < Complex.normSq (z - α) := Complex.normSq_pos.2 hzα
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    simpa using this
  have key : 2 * (z / (z - α)).re - 1 = (1 - ‖α‖ ^ 2) / Complex.normSq (z - α) := by
    rw [eq_div_iff hN.ne', ← Complex.normSq_eq_norm_sq, Complex.div_re]
    field_simp
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    linear_combination hz2
  unfold reflFactor
  split_ifs with h
  · have e : z * ((X - C α).derivative.eval z / (X - C α).eval z) = z / (z - α) := by
      simp [div_eq_mul_inv]
    rw [e]
    refine ⟨?_, rfl⟩
    have : 0 ≤ (1 - ‖α‖ ^ 2) / Complex.normSq (z - α) :=
      div_nonneg (by nlinarith [norm_nonneg α]) hN.le
    rw [abs_of_nonneg (by linarith)]
  · have hlt : (1 - ‖α‖ ^ 2) / Complex.normSq (z - α) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [norm_nonneg α]) hN
    have h1 : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj']; simp [hz]
    have h2 : 1 - starRingEnd ℂ α * z = z * starRingEnd ℂ (z - α) := by
      rw [map_sub, mul_sub, h1, mul_comm]
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hc : starRingEnd ℂ (z - α) ≠ 0 := by rwa [_root_.map_ne_zero]
    have e : z * ((1 - C (starRingEnd ℂ α) * X).derivative.eval z /
        (1 - C (starRingEnd ℂ α) * X).eval z) = 1 - starRingEnd ℂ (z / (z - α)) := by
      have hd : (1 - C (starRingEnd ℂ α) * X).derivative.eval z = -starRingEnd ℂ α := by
        simp
      have he : (1 - C (starRingEnd ℂ α) * X).eval z = z * starRingEnd ℂ (z - α) := by
        rw [← h2]; simp
      have hcz : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [hd, he, map_div₀, hcz]
      rw [map_sub, hcz] at hc ⊢
      have h3 : 1 - z * starRingEnd ℂ α ≠ 0 := by
        have : z⁻¹ - starRingEnd ℂ α = z⁻¹ * (1 - z * starRingEnd ℂ α) := by field_simp
        rw [this] at hc
        exact right_ne_zero_of_mul hc
      field_simp
      ring
    rw [e, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    refine ⟨?_, by ring⟩
    rw [abs_le]
    constructor <;> linarith

/-- A sum of complex numbers is dominated by another one whose terms have the same imaginary parts
and real parts at least as large in modulus. -/
private lemma norm_multiset_sum_le_of_abs_re_le {s : Multiset ℂ} (f g : ℂ → ℂ)
    (h : ∀ α ∈ s, |(f α).re| ≤ (g α).re ∧ (g α).im = (f α).im) :
    ‖(s.map f).sum‖ ≤ ‖(s.map g).sum‖ := by
  have hre (f : ℂ → ℂ) : (s.map f).sum.re = (s.map fun α ↦ (f α).re).sum := by
    rw [← Complex.coe_reAddGroupHom, map_multiset_sum, Multiset.map_map]; rfl
  have him (f : ℂ → ℂ) : (s.map f).sum.im = (s.map fun α ↦ (f α).im).sum := by
    rw [← Complex.coe_imAddGroupHom, map_multiset_sum, Multiset.map_map]; rfl
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply, ← sq, ← sq, ← sq, ← sq]
  refine add_le_add (sq_le_sq.2 ?_) (le_of_eq ?_)
  · rw [hre, hre]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans Multiset.abs_sum_le_sum_abs ?_
    rw [Multiset.map_map]
    exact Multiset.sum_map_le_sum_map _ _ fun α hα ↦ (h α hα).1
  · rw [him, him]
    exact congrArg (fun t ↦ t ^ 2) (congrArg _ (Multiset.map_congr rfl fun α hα ↦
      (h α hα).2.symm))

/-- On the unit circle, `|q'| ≤ |R'|` where `R` is obtained from `q` by reflecting the roots
outside the disc. -/
private lemma norm_eval_derivative_le_refl (a : ℂ) (s : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hs : z ∉ s) :
    ‖(C a * (s.map fun α ↦ X - C α).prod).derivative.eval z‖ ≤
      ‖(C a * (s.map reflFactor).prod).derivative.eval z‖ := by
  set P := (s.map fun α ↦ X - C α).prod with hP
  set R := (s.map reflFactor).prod with hR
  have hne : ∀ α ∈ s, z - α ≠ 0 := fun α hα h ↦ hs (sub_eq_zero.1 h ▸ hα)
  have hnorm : ‖R.eval z‖ = ‖P.eval z‖ := by
    rw [hR, hP, eval_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    -- The norm, seen as a monoid homomorphism, commutes with the product.
    change (normHom : ℂ →*₀ ℝ) ((s.map _).prod) = (normHom : ℂ →*₀ ℝ) ((s.map _).prod)
    rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun α _ ↦ ?_)
    simpa using norm_eval_reflFactor hz α
  have hP0 : P.eval z ≠ 0 := by
    rw [hP, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.1 h0
    exact hne α hα (by simpa using h)
  have hlP : z * (P.derivative.eval z / P.eval z) = (s.map fun α ↦ z / (z - α)).sum := by
    rw [hP, eval_derivative_prod_div, Multiset.map_map, ← Multiset.sum_map_mul_left]
    · refine congrArg _ (Multiset.map_congr rfl fun α _ ↦ ?_)
      simp [div_eq_mul_inv]
    · intro f hf
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hf
      simpa using hne α hα
  have hlR : z * (R.derivative.eval z / R.eval z) =
      (s.map fun α ↦ z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).sum := by
    rw [hR, eval_derivative_prod_div, Multiset.map_map, ← Multiset.sum_map_mul_left]
    · rfl
    · intro f hf
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hf
      rw [← norm_ne_zero_iff, norm_eval_reflFactor hz, norm_ne_zero_iff]
      exact hne α hα
  have hsum : ‖(s.map fun α ↦ z / (z - α)).sum‖ ≤
      ‖(s.map fun α ↦ z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).sum‖ :=
    norm_multiset_sum_le_of_abs_re_le _ _ fun α hα ↦ reflFactor_logDeriv hz (hne α hα)
  rw [← hlP, ← hlR, norm_mul, norm_mul, hz, one_mul, one_mul, norm_div, norm_div, hnorm] at hsum
  have := (div_le_div_iff_of_pos_right (norm_pos_iff.2 hP0)).1 hsum
  rw [derivative_C_mul, derivative_C_mul, eval_C_mul, eval_C_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

/-- The Mahler measure is monotone in the modulus on the circle. -/
private lemma mahlerMeasure_le_of_norm_eval_le {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {S : Set ℂ} (hS : S.Countable)
    (h : ∀ z : ℂ, ‖z‖ = 1 → z ∉ S → ‖f.eval z‖ ≤ ‖g.eval z‖) :
    f.mahlerMeasure ≤ g.mahlerMeasure := by
  rw [mahlerMeasure_def_of_ne_zero hf, mahlerMeasure_def_of_ne_zero hg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le f.intervalIntegrable_mahlerMeasure
    g.intervalIntegrable_mahlerMeasure ?_
  have hc : (circleMap 0 1 ⁻¹' (S ∪ {z | f.IsRoot z})).Countable :=
    (hS.union (finite_setOfPred_isRoot hf).countable).preimage_circleMap 0 one_ne_zero
  filter_upwards [hc.ae_notMem volume] with θ hθ
  rw [mem_preimage, mem_union, not_or] at hθ
  exact Real.log_le_log (norm_pos_iff.2 hθ.2) (h _ (by simp) hθ.1)

/-- For a polynomial with its roots in the closed unit disc, the Mahler measure of the derivative
is the modulus of its leading coefficient: by Gauss-Lucas its roots are in the disc too. -/
private lemma mahlerMeasure_derivative_of_rootSet_subset {R : ℂ[X]} (hd : 0 < R.natDegree)
    (hroots : R.rootSet ℂ ⊆ closedBall 0 1) :
    R.derivative.mahlerMeasure = R.natDegree * ‖R.leadingCoeff‖ := by
  have hR'deg : R.derivative.natDegree = R.natDegree - 1 := by rw [natDegree_derivative]
  have hR'lc : ‖R.derivative.leadingCoeff‖ = R.natDegree * ‖R.leadingCoeff‖ := by
    rw [leadingCoeff, hR'deg, coeff_derivative, Nat.sub_add_cancel hd, coeff_natDegree,
      norm_mul, mul_comm]
    congr 1
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hd, Complex.norm_natCast]
  have hR' : R.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  rw [← hR'lc, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.prod_eq_one, mul_one]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
  have hz' : z ∈ R.derivative.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨hR', (mem_roots hR').1 hz⟩
  have hRpos : 0 < R.degree := natDegree_pos_iff_degree_pos.1 hd
  have := convexHull_min hroots (convex_closedBall (0 : ℂ) 1)
    (rootSet_derivative_subset_convexHull_rootSet hRpos hz')
  exact max_eq_left (by simpa using this)

/-- **Mahler's inequality** `M(q') ≤ n M(q)` for the Mahler measure of the derivative of a
polynomial of degree at most `n`. -/
theorem mahlerMeasure_derivative_le {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    q.derivative.mahlerMeasure ≤ n * q.mahlerMeasure := by
  rcases Nat.eq_zero_or_pos q.natDegree with hd | hd
  · rw [derivative_of_natDegree_zero hd, mahlerMeasure_zero]
    exact mul_nonneg (Nat.cast_nonneg _) q.mahlerMeasure_nonneg
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hd
  have hsplit : q = C q.leadingCoeff * (q.roots.map fun α ↦ X - C α).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  set R := C q.leadingCoeff * (q.roots.map reflFactor).prod with hR
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  have h0 : (0 : ℂ[X]) ∉ q.roots.map reflFactor := by
    intro h
    obtain ⟨α, _, h⟩ := Multiset.mem_map.1 h
    have := (norm_leadingCoeff_reflFactor α).2
    simp [h] at this
  have hRdeg : R.natDegree = q.natDegree := by
    rw [hR, natDegree_C_mul hlc, natDegree_multiset_prod _ h0, Multiset.map_map]
    simp [(norm_leadingCoeff_reflFactor _).2,
      (IsAlgClosed.splits q).natDegree_eq_card_roots]
  have hRlc : ‖R.leadingCoeff‖ = q.mahlerMeasure := by
    rw [hR, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_multiset_prod, norm_mul,
      mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.map_map]
    congr 1
    -- The norm, seen as a monoid homomorphism, commutes with the product.
    change (normHom : ℂ →*₀ ℝ) ((q.roots.map _).prod) = _
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun α _ ↦ (norm_leadingCoeff_reflFactor α).1)
  have hRroots : R.rootSet ℂ ⊆ closedBall 0 1 := by
    intro z hz
    rw [mem_rootSet, coe_aeval_eq_eval] at hz
    obtain ⟨_, hz⟩ := hz
    rw [hR, eval_C_mul, mul_eq_zero, or_iff_right hlc, eval_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
    obtain ⟨α, _, h⟩ := Multiset.mem_map.1 hz
    simpa using norm_le_one_of_eval_reflFactor_eq_zero h
  have hq' : q.derivative ≠ 0 := by
    intro h
    exact hd.ne' (derivative_eq_zero.1 h)
  have hR' : R.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  have hle : q.derivative.mahlerMeasure ≤ R.derivative.mahlerMeasure := by
    refine mahlerMeasure_le_of_norm_eval_le hq' hR' q.roots.toFinset.countable_toSet
      fun z hz hzs ↦ ?_
    have := norm_eval_derivative_le_refl q.leadingCoeff q.roots hz (by simpa using hzs)
    rwa [← hsplit] at this
  refine hle.trans ?_
  rw [mahlerMeasure_derivative_of_rootSet_subset (hRdeg ▸ hd) hRroots, hRdeg, hRlc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) q.mahlerMeasure_nonneg

end AnalysisToolkit
