/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.Blaschke

/-!
# Uniformly separated sequences of the upper half-plane

Carleson's characteristic `δ(Z) = inf_j ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)|` of a family
`Z : ι → ℂ` of points of the upper half-plane. The family is *uniformly separated* if `δ(Z) > 0`;
this is written `0 < carlesonDelta Z`.

## Main definitions

* `carlesonDelta Z`, in `ℝ≥0∞`; it is `∞` for the empty family.

## Main results

* `carlesonDelta_eq_iInf_eNorm`: `δ(Z) = inf_j |B_j(z_j)|`, where `B_j` is the Blaschke product of
  the points `z_k`, `k ≠ j`.
* `ofReal_le_carlesonDelta_iff`: `δ ≤ δ(Z)` in terms of finite products.
* `carlesonDelta_le_comp`: `δ` of a subfamily is at least `δ(Z)`.
* `injective_of_carlesonDelta_pos`, `countable_of_carlesonDelta_pos`,
  `summable_im_div_of_carlesonDelta_pos`: the points of a uniformly separated family are distinct,
  the family is countable, and it satisfies the Blaschke condition.

**Provenance.** The definition and the bounds are in `InterpolationConstant/{Defs, Blaschke}.lean`
of MR2036925 (same author, Apache-2.0); the consequences of `δ(Z) > 0` are new.
-/

@[expose] public noncomputable section

open Complex Filter Set
open scoped ComplexConjugate ENNReal Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ}

/-- Carleson's characteristic `δ(Z) = inf_j ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)|` of a family of
points of the upper half-plane. It is `∞` for the empty family and at most `1` for the others. -/
def carlesonDelta (Z : ι → ℂ) : ℝ≥0∞ :=
  ⨅ j, ENNReal.ofReal (∏' k : {k // k ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z k))

/-- `δ(Z) = inf_j |B_j(z_j)|`, where `B_j` is the Blaschke product of the points `z_k`, `k ≠ j`. -/
theorem carlesonDelta_eq_iInf_eNorm (hZ : ∀ j, 0 < (Z j).im) :
    carlesonDelta Z = ⨅ j, ‖halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) (Z j)‖ₑ :=
  iInf_congr fun j ↦ by
    rw [← ofReal_norm, norm_halfPlaneBlaschkeProd (Z := fun k : {k // k ≠ j} ↦ Z k)
      (fun k ↦ hZ k) (hZ j)]

/-- `δ(Z) ≤ |B_j(z_j)|` for each `j`, where `B_j` is the Blaschke product of the points `z_k`,
`k ≠ j`. -/
theorem carlesonDelta_le_eNorm (hZ : ∀ j, 0 < (Z j).im) (j : ι) :
    carlesonDelta Z ≤ ‖halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) (Z j)‖ₑ := by
  rw [carlesonDelta_eq_iInf_eNorm hZ]
  exact iInf_le _ j

/-- `δ(Z) ≤ 1` for a nonempty family. -/
theorem carlesonDelta_le_one [Nonempty ι] (hZ : ∀ j, 0 < (Z j).im) : carlesonDelta Z ≤ 1 :=
  (carlesonDelta_le_eNorm hZ (Classical.arbitrary ι)).trans <| (ofReal_norm _).symm.trans_le <|
    ENNReal.ofReal_le_one.2 (norm_halfPlaneBlaschkeProd_le_one (fun k ↦ hZ k) (hZ _))

/-- `δ ≤ δ(Z)` if and only if `δ ≤ ∏_{k ∈ S} |(z_j - z_k) / (z_j - z̄_k)|` for every `j` and every
finite set `S` of indices that does not contain `j`. -/
theorem ofReal_le_carlesonDelta_iff (hZ : ∀ j, 0 < (Z j).im) {δ : ℝ} :
    ENNReal.ofReal δ ≤ carlesonDelta Z ↔ ∀ (j : ι) (S : Finset ι), j ∉ S →
      δ ≤ ∏ k ∈ S, pseudoHyperbolicHalfPlane (Z j) (Z k) := by
  classical
  rw [carlesonDelta, le_iInf_iff]
  refine forall_congr' fun j ↦ ?_
  have hP := hasProd_pseudoHyperbolicHalfPlane (Z := fun k : {k // k ≠ j} ↦ Z k) (fun k ↦ hZ k)
    (hZ j)
  rw [← hP.tprod_eq] at hP
  have hP0 := ge_of_tendsto' hP fun _ ↦ Finset.prod_nonneg fun _ _ ↦
    pseudoHyperbolicHalfPlane_nonneg _ _
  rw [ENNReal.ofReal_le_ofReal_iff hP0]
  refine ⟨fun h S hj ↦ ?_, fun h ↦ ge_of_tendsto' hP fun S ↦ ?_⟩
  · refine h.trans ((tprod_pseudoHyperbolicHalfPlane_le_prod (Z := fun k : {k // k ≠ j} ↦ Z k)
      (fun k ↦ (hZ k).le) (hZ j).le (S.subtype (· ≠ j))).trans_eq ?_)
    rw [Finset.prod_subtype_eq_prod_filter
      (f := fun k ↦ pseudoHyperbolicHalfPlane (Z j) (Z k)), Finset.filter_true_of_mem]
    rintro k hk rfl
    exact hj hk
  · simpa using h (S.map (Function.Embedding.subtype _)) (by simp)

/-- `δ(Z) ≤ |(z_j - z_k) / (z_j - z̄_k)|` for `j ≠ k`: a uniformly separated family is separated for
the pseudohyperbolic distance. -/
theorem carlesonDelta_le_pseudoHyperbolicHalfPlane (hZ : ∀ j, 0 < (Z j).im) {j k : ι}
    (h : k ≠ j) : carlesonDelta Z ≤ ENNReal.ofReal (pseudoHyperbolicHalfPlane (Z j) (Z k)) :=
  (carlesonDelta_le_eNorm hZ j).trans <| (ofReal_norm _).symm.trans_le <|
    ENNReal.ofReal_le_ofReal <|
    norm_halfPlaneBlaschkeProd_le (Z := fun k : {k // k ≠ j} ↦ Z k) (fun k ↦ hZ k) (hZ j) ⟨k, h⟩

/-- `δ(Z) ≤ δ(Z ∘ e)`: a subfamily of a family of points of the upper half-plane is at least as
separated as the family. -/
theorem carlesonDelta_le_comp {κ : Type*} (hZ : ∀ j, 0 < (Z j).im) {e : κ → ι}
    (he : Function.Injective e) : carlesonDelta Z ≤ carlesonDelta (Z ∘ e) := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨k₀⟩⟩
  · simp [carlesonDelta]
  have : Nonempty ι := ⟨e k₀⟩
  have ht : carlesonDelta Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (carlesonDelta_le_one hZ)
  rw [← ENNReal.ofReal_toReal ht, ofReal_le_carlesonDelta_iff (Z := Z ∘ e) fun k ↦ hZ (e k)]
  intro j S hj
  simpa using (ofReal_le_carlesonDelta_iff hZ).1 (ENNReal.ofReal_toReal ht).le (e j)
    (S.map ⟨e, he⟩) ((Finset.mem_map' ⟨e, he⟩).not.2 hj)

/-- The points of a uniformly separated family are distinct. -/
theorem injective_of_carlesonDelta_pos (h : 0 < carlesonDelta Z) : Function.Injective Z := by
  intro j k hjk
  by_contra hne
  refine (h.trans_le (iInf_le _ j)).ne' ?_
  rw [tprod_of_exists_eq_zero ⟨⟨k, Ne.symm hne⟩, by simp [hjk]⟩, ENNReal.ofReal_zero]

/-- If `∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)| ≠ 0` for one `j`, the family satisfies the Blaschke
condition `∑ Im z_k / (1 + |z_k|²) < ∞`. -/
theorem summable_im_div_of_tprod_compl_ne_zero (hZ : ∀ j, 0 < (Z j).im) (j : ι)
    (h : ∏' k : {k // k ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z k) ≠ 0) :
    Summable fun k ↦ (Z k).im / (1 + ‖Z k‖ ^ 2) :=
  (Set.finite_singleton j).summable_compl_iff.1
    (summable_im_div_of_tprod_ne_zero (Z := fun k : {k // k ≠ j} ↦ Z k) (fun k ↦ hZ k) (hZ j) h)

/-- A family of points of the upper half-plane with the Blaschke condition is countable. -/
theorem countable_of_summable_im_div (hZ : ∀ j, 0 < (Z j).im)
    (hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) : Countable ι := by
  rw [← Set.countable_univ_iff]
  refine hs.countable_support.mono fun j _ ↦ ?_
  have := hZ j
  exact (by positivity : 0 < (Z j).im / (1 + ‖Z j‖ ^ 2)).ne'

/-- A uniformly separated family satisfies the Blaschke condition `∑ Im z_j / (1 + |z_j|²) < ∞`. -/
theorem summable_im_div_of_carlesonDelta_pos (hZ : ∀ j, 0 < (Z j).im) (h : 0 < carlesonDelta Z) :
    Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨j⟩⟩
  · exact summable_empty
  · exact summable_im_div_of_tprod_compl_ne_zero hZ j
      (ENNReal.ofReal_pos.1 (h.trans_le (iInf_le _ j))).ne'

/-- A uniformly separated family is countable. -/
theorem countable_of_carlesonDelta_pos (hZ : ∀ j, 0 < (Z j).im) (h : 0 < carlesonDelta Z) :
    Countable ι :=
  countable_of_summable_im_div hZ (summable_im_div_of_carlesonDelta_pos hZ h)

end AnalysisToolkit
