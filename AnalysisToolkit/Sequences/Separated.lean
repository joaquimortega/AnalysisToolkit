/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Topology.MetricSpace.MetricSeparated

/-!
# Uniformly separated sets

Separation is defined for an arbitrary "distance" `d : X → X → ℝ`: the Euclidean distance, the
pseudo-hyperbolic and hyperbolic distances, scaled distances `dist z w / ρ z`. Each result states
the properties of `d` that it uses.

The counting results need a symmetric distance, so they do not apply to the scaled distances. Those
with a triangle inequality ask for it on a set `S` that contains the points and the centres
(`S = univ` for a distance on the whole type). For `TauCeti.hyperbolicDist` and
`TauCeti.pseudoHyperbolicExpr` on `ℂ` take `S = ball 0 1`: outside the unit disc their values are
junk, the triangle inequality of `hyperbolicDist` fails, and the balls of centres in the disc also
contain points outside it.

## Main definitions

* `AnalysisToolkit.dBall d z r`: the ball `{w | d z w < r}`.
* `AnalysisToolkit.IsSeparatedFor d Γ`: the values `d a b`, for distinct points of `Γ`, are bounded
  below by a positive constant.
* `AnalysisToolkit.IsFiniteUnionSeparatedFor d Γ`: `Γ` is a finite union of such sets.

## Main results

* `isFiniteUnionSeparatedFor_iff`: a set is a finite union of separated sets if and only if the
  number of its points in balls of some fixed radius is bounded.
* `exists_subset_separated_cover`, `exists_finset_subset_separated_cover`: maximal separated
  subsets; a finite one for a totally bounded set.
* `finite_of_separated_of_totallyBounded`: separated subsets of totally bounded sets are finite.
* `encard_mul_le_measure`: the packing bound.
* `encard_inter_ball_le`: a `δ`-separated set in a real normed space of dimension `n` has at most
  `(2r/δ + 1)ⁿ` points in a ball of radius `r`.

**Provenance.** `BerndtssonOrtegaCerda/Geometry/Separated.lean` of MR1655834 (also
`OrtegaCerdaMultipliers/Foundations/Separated.lean` of MR1949832), generalized from `ℂ` with the
Euclidean distance to an arbitrary distance and to finite-dimensional normed spaces; the grid
argument of `BeurlingDensity/BasicNecessary.lean` of MR1655834 for finite unions is replaced by
maximal separated subsets (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {X Y : Type*} {d : X → X → ℝ} {S Γ Γ' : Set X} {δ : ℝ}

/-! ## Balls and the definitions -/

/-- The ball `{w | d z w < r}` of the distance `d` (first argument of `d`: the centre). For
`TauCeti.hyperbolicDist` and `TauCeti.pseudoHyperbolicExpr` on `ℂ` the ball also contains points
outside the unit disc (junk values); use measures carried by the disc, such as `hyperbolicArea` and
`Measure.count.restrict Γ` with `Γ ⊆ ball 0 1`, and centres in the disc. -/
def dBall (d : X → X → ℝ) (z : X) (r : ℝ) : Set X := {w | d z w < r}

/-- Membership in the `d`-ball of centre `z`, by definition. -/
@[simp]
theorem mem_dBall {z w : X} {r : ℝ} : w ∈ dBall d z r ↔ d z w < r := Iff.rfl

/-- `dBall` is monotone in the radius. -/
theorem dBall_mono (z : X) {r s : ℝ} (h : r ≤ s) : dBall d z r ⊆ dBall d z s :=
  fun _ hw ↦ lt_of_lt_of_le hw h

/-- The balls of `dist` are the metric balls. -/
@[simp]
theorem dBall_dist [PseudoMetricSpace X] (z : X) (r : ℝ) : dBall dist z r = ball z r := by
  ext w
  exact mem_ball'.symm

/-- The balls of the scaled distance `dist z w / ρ z` are the balls of radius `r ρ z`. -/
theorem dBall_dist_div [PseudoMetricSpace X] {ρ : X → ℝ} {z : X} (hz : 0 < ρ z) (r : ℝ) :
    dBall (fun a b ↦ dist a b / ρ a) z r = ball z (r * ρ z) := by
  ext w
  rw [mem_dBall, mem_ball', div_lt_iff₀ hz]

/-- `Γ` is *uniformly separated* for `d`: there is `δ > 0` with `δ ≤ d a b` for all distinct
`a, b ∈ Γ`. -/
def IsSeparatedFor (d : X → X → ℝ) (Γ : Set X) : Prop :=
  ∃ δ > 0, ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ d a b

/-- `Γ` is a finite union of sets that are uniformly separated for `d`. -/
def IsFiniteUnionSeparatedFor (d : X → X → ℝ) (Γ : Set X) : Prop :=
  ∃ (n : ℕ) (Γs : Fin n → Set X), (∀ i, IsSeparatedFor d (Γs i)) ∧ Γ = ⋃ i, Γs i

/-! ## Elementary properties -/

/-- Subsets of separated sets are separated. -/
theorem IsSeparatedFor.mono (h : IsSeparatedFor d Γ) (hs : Γ' ⊆ Γ) : IsSeparatedFor d Γ' := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun a ha b hb ↦ h a (hs ha) b (hs hb)⟩

/-- A set with at most one point is separated. -/
theorem _root_.Set.Subsingleton.isSeparatedFor (h : Γ.Subsingleton) : IsSeparatedFor d Γ :=
  ⟨1, one_pos, fun _ ha _ hb hab ↦ (hab (h ha hb)).elim⟩

/-- A finite set on which `d` is positive off the diagonal is separated. -/
theorem _root_.Set.Finite.isSeparatedFor (hΓ : Γ.Finite)
    (h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → 0 < d a b) : IsSeparatedFor d Γ := by
  rcases Γ.offDiag.eq_empty_or_nonempty with h0 | h0
  · exact (offDiag_eq_empty.1 h0).isSeparatedFor
  · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun q ↦ d q.1 q.2) hΓ.offDiag h0
    exact ⟨d p.1 p.2, h p.1 hp.1 p.2 hp.2.1 hp.2.2,
      fun a ha b hb hab ↦ hmin (a, b) ⟨ha, hb, hab⟩⟩

/-- Separation for `d` implies separation for any `d'` that dominates a positive multiple of `d`
on `Γ`. -/
theorem IsSeparatedFor.of_le {d' : X → X → ℝ} (h : IsSeparatedFor d Γ) {c : ℝ} (hc : 0 < c)
    (hle : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → c * d a b ≤ d' a b) : IsSeparatedFor d' Γ := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨c * δ, mul_pos hc hδ, fun a ha b hb hab ↦
    (mul_le_mul_of_nonneg_left (h a ha b hb hab) hc.le).trans (hle a ha b hb hab)⟩

/-- The image of a separated set under a map that does not contract `d` by more than a constant
factor is separated. -/
theorem IsSeparatedFor.image {d' : Y → Y → ℝ} (h : IsSeparatedFor d Γ) {f : X → Y} {c : ℝ}
    (hc : 0 < c) (hle : ∀ a ∈ Γ, ∀ b ∈ Γ, c * d a b ≤ d' (f a) (f b)) :
    IsSeparatedFor d' (f '' Γ) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨c * δ, mul_pos hc hδ, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact (mul_le_mul_of_nonneg_left (h a ha b hb fun e ↦ hab (e ▸ rfl)) hc.le).trans
    (hle a ha b hb)

/-- Separation of an injective image is separation for the pulled back distance. This transfers the
results of this file to a subset of the ambient space, such as the unit disc. -/
theorem isSeparatedFor_image_iff {d : Y → Y → ℝ} {f : X → Y} (hf : InjOn f Γ) :
    IsSeparatedFor d (f '' Γ) ↔ IsSeparatedFor (fun a b ↦ d (f a) (f b)) Γ := by
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  simp only [forall_mem_image]
  exact forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ by rw [Ne, hf.eq_iff ha hb, Ne]

/-- A union of two separated sets whose points are uniformly far from each other is separated. -/
theorem IsSeparatedFor.union (h : IsSeparatedFor d Γ) (h' : IsSeparatedFor d Γ')
    (hfar : ∃ η > 0, ∀ a ∈ Γ, ∀ b ∈ Γ', a ≠ b → η ≤ d a b ∧ η ≤ d b a) :
    IsSeparatedFor d (Γ ∪ Γ') := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  obtain ⟨η, hη, hfar⟩ := hfar
  refine ⟨min (min δ δ') η, lt_min (lt_min hδ hδ') hη, ?_⟩
  rintro a (ha | ha) b (hb | hb) hab
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h a ha b hb hab)
  · exact (min_le_right _ _).trans (hfar a ha b hb hab).1
  · exact (min_le_right _ _).trans (hfar b hb a ha hab.symm).2
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h' a ha b hb hab)

/-! ## Disjoint balls and counting -/

/-- The balls of radius `δ/2` around the points of a `δ`-separated set `Γ ⊆ S`, cut with `S`, are
disjoint; `d` is symmetric and satisfies the triangle inequality on `S`. -/
theorem pairwiseDisjoint_dBall (hsymm : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, d a c ≤ d a b + d b c) (hΓ : Γ ⊆ S)
    (h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ d a b) :
    Γ.PairwiseDisjoint fun a ↦ dBall d a (δ / 2) ∩ S := by
  intro a ha b hb hab
  refine Set.disjoint_left.2 fun w hwa hwb ↦ ?_
  have h1 := htri a (hΓ ha) w hwa.2 b (hΓ hb)
  rw [hsymm w hwa.2 b (hΓ hb)] at h1
  have h2 := h a ha b hb hab
  have h3 : d a w < δ / 2 := hwa.1
  have h4 : d b w < δ / 2 := hwb.1
  linarith

/-- A ball of centre in `S` and radius at most `δ/2` contains at most one point of a `δ`-separated
set `Γ ⊆ S`; `d` is symmetric and satisfies the triangle inequality on `S`. -/
theorem subsingleton_inter_dBall (hsymm : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, d a c ≤ d a b + d b c) (hΓ : Γ ⊆ S)
    (h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ d a b) {z : X} (hz : z ∈ S) {r : ℝ} (hr : r ≤ δ / 2) :
    (Γ ∩ dBall d z r).Subsingleton := by
  rintro a ⟨ha, hza⟩ b ⟨hb, hzb⟩
  by_contra hab
  have h1 := htri a (hΓ ha) z hz b (hΓ hb)
  rw [hsymm a (hΓ ha) z hz] at h1
  have h2 := h a ha b hb hab
  rw [mem_dBall] at hza hzb
  linarith

/-- If a set `T` is covered by finitely many balls of radius `δ/2` with centres in `S`, then it
contains at most as many points of a `δ`-separated set `Γ ⊆ S` as there are balls. -/
theorem encard_inter_le_of_subset_iUnion_dBall {ι : Type*}
    (hsymm : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, d a c ≤ d a b + d b c) (hΓ : Γ ⊆ S)
    (h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ d a b) {T : Set X} {t : Finset ι} {c : ι → X}
    (hc : ∀ i ∈ t, c i ∈ S) (hT : T ⊆ ⋃ i ∈ t, dBall d (c i) (δ / 2)) :
    (Γ ∩ T).encard ≤ t.card := by
  have hsub : Γ ∩ T ⊆ ⋃ i ∈ t, Γ ∩ dBall d (c i) (δ / 2) := by
    rintro x ⟨hx, hxT⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hT hxT)
    exact mem_iUnion₂.2 ⟨i, hi, hx, hxi⟩
  refine (encard_le_encard hsub).trans ((t.set_encard_biUnion_le _).trans ?_)
  refine (Finset.sum_le_sum fun i hi ↦ encard_le_one_iff_subsingleton.2
    (subsingleton_inter_dBall hsymm htri hΓ h (hc i hi) le_rfl)).trans ?_
  simp

/-- **Packing.** If sets `B a`, `a ∈ Γ`, are disjoint, lie in `T` and have measure at least `c`,
then `#Γ · c ≤ μ T`. No countability of `Γ` is assumed. -/
theorem encard_mul_le_measure {ι α : Type*} [MeasurableSpace α] (μ : Measure α) {Γ : Set ι}
    {B : ι → Set α} {T : Set α} {c : ℝ≥0∞} (hd : Γ.PairwiseDisjoint B)
    (hB : ∀ a ∈ Γ, MeasurableSet (B a)) (hT : ∀ a ∈ Γ, B a ⊆ T) (hc : ∀ a ∈ Γ, c ≤ μ (B a)) :
    (Γ.encard : ℝ≥0∞) * c ≤ μ T := by
  calc (Γ.encard : ℝ≥0∞) * c = ∑' _ : Γ, c := (ENNReal.tsum_set_const _ _).symm
    _ ≤ ∑' a : Γ, μ (B a) := tsum_le_tsum fun a ↦ hc a a.property
    _ ≤ μ (⋃ a : Γ, B a) :=
      tsum_meas_le_meas_iUnion_of_disjoint μ (fun a ↦ hB a a.property) fun a b hab ↦
        hd a.property b.property (Subtype.coe_injective.ne hab)
    _ ≤ μ T := measure_mono (iUnion_subset fun a ↦ hT a a.property)

/-! ## Maximal separated subsets -/

/-- Every set contains a maximal `δ`-separated subset: the balls of radius `δ` around its points
cover the set. -/
theorem exists_subset_separated_cover (hsymm : ∀ a ∈ Γ, ∀ b ∈ Γ, d a b = d b a)
    (hself : ∀ a ∈ Γ, d a a = 0) (hδ : 0 < δ) :
    ∃ Γ' ⊆ Γ, (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → δ ≤ d a b) ∧ ∀ x ∈ Γ, ∃ y ∈ Γ', d x y < δ := by
  obtain ⟨Γ', hmax⟩ := zorn_subset {A : Set X | A ⊆ Γ ∧ A.Pairwise fun a b ↦ δ ≤ d a b}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun A hA ↦ (hc hA).1,
      (pairwise_sUnion hchain.directedOn).2 fun A hA ↦ (hc hA).2⟩,
      fun _ ↦ subset_sUnion_of_mem⟩
  refine ⟨Γ', hmax.prop.1, fun a ha b hb hab ↦ hmax.prop.2 ha hb hab, fun x hx ↦ ?_⟩
  by_contra! hfar
  have hins : insert x Γ' ∈ {A : Set X | A ⊆ Γ ∧ A.Pairwise fun a b ↦ δ ≤ d a b} :=
    ⟨insert_subset hx hmax.prop.1,
      hmax.prop.2.insert fun y hy _ ↦
        ⟨hfar y hy, (hfar y hy).trans_eq (hsymm x hx y (hmax.prop.1 hy))⟩⟩
  have hxΓ' : x ∈ Γ' := hmax.le_of_ge hins (subset_insert _ _) (mem_insert _ _)
  have := hfar x hxΓ'
  rw [hself x hx] at this
  exact absurd hδ this.not_gt

/-- A `δ`-separated subset of a totally bounded set of a pseudometric space is finite. -/
theorem finite_of_separated_of_totallyBounded {Y : Type*} [PseudoMetricSpace Y] {Γ Γ' : Set Y}
    {δ : ℝ} (hΓ : TotallyBounded Γ) (hδ : 0 < δ) (hsub : Γ' ⊆ Γ)
    (hsep : Γ'.Pairwise fun a b ↦ δ ≤ dist a b) : Γ'.Finite := by
  obtain ⟨s, hs, hΓs⟩ := Metric.totallyBounded_iff.1 hΓ (δ / 2) (half_pos hδ)
  refine (hs.biUnion fun c _ ↦ Set.Subsingleton.finite
    (s := Γ' ∩ Metric.ball c (δ / 2)) fun a ha b hb ↦ ?_).subset fun a ha ↦ ?_
  · by_contra hab
    have h1 := dist_triangle_right a b c
    have h2 := hsep ha.1 hb.1 hab
    have ha' := Metric.mem_ball.1 ha.2
    have hb' := Metric.mem_ball.1 hb.2
    linarith
  · obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hΓs (hsub ha))
    exact mem_iUnion₂.2 ⟨c, hc, ha, hac⟩

/-- In a totally bounded subset `Γ` of a pseudometric space there is a finite `δ`-separated set
such that the balls of radius `δ` around its points cover `Γ`. -/
theorem exists_finset_subset_separated_cover {Y : Type*} [PseudoMetricSpace Y] {Γ : Set Y}
    {δ : ℝ} (hΓ : TotallyBounded Γ) (hδ : 0 < δ) :
    ∃ t : Finset Y, ↑t ⊆ Γ ∧ (∀ a ∈ t, ∀ b ∈ t, a ≠ b → δ ≤ dist a b) ∧
      ∀ x ∈ Γ, ∃ y ∈ t, dist x y < δ := by
  obtain ⟨Γ', hsub, hsep, hcov⟩ := exists_subset_separated_cover (d := dist) (Γ := Γ)
    (fun a _ b _ ↦ dist_comm a b) (fun a _ ↦ dist_self a) hδ
  have hfin : Γ'.Finite := finite_of_separated_of_totallyBounded hΓ hδ hsub
    fun a ha b hb hab ↦ hsep a ha b hb hab
  exact ⟨hfin.toFinset, by simpa using hsub, by simpa using hsep, by simpa using hcov⟩

/-! ## Finite unions -/

/-- A separated set is a finite union of separated sets. -/
theorem IsSeparatedFor.isFiniteUnionSeparatedFor (h : IsSeparatedFor d Γ) :
    IsFiniteUnionSeparatedFor d Γ :=
  ⟨1, fun _ ↦ Γ, fun _ ↦ h, (iUnion_const _).symm⟩

/-- A union of two finite unions of separated sets is one. -/
theorem IsFiniteUnionSeparatedFor.union (h : IsFiniteUnionSeparatedFor d Γ)
    (h' : IsFiniteUnionSeparatedFor d Γ') : IsFiniteUnionSeparatedFor d (Γ ∪ Γ') := by
  obtain ⟨n, Γs, hs, rfl⟩ := h
  obtain ⟨m, Γs', hs', rfl⟩ := h'
  refine ⟨n + m, Fin.append Γs Γs', fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (motive := fun i ↦ IsSeparatedFor d (Fin.append Γs Γs' i))
      (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa using hs j
    · simpa using hs' j
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd m i, by simpa using hi⟩
      · exact ⟨Fin.natAdd n i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left j => exact Or.inl ⟨j, by simpa using hi⟩
      | right j => exact Or.inr ⟨j, by simpa using hi⟩

/-- Subsets of finite unions of separated sets are finite unions of separated sets. -/
theorem IsFiniteUnionSeparatedFor.mono (h : IsFiniteUnionSeparatedFor d Γ) (hs : Γ' ⊆ Γ) :
    IsFiniteUnionSeparatedFor d Γ' := by
  obtain ⟨n, Γs, hsep, rfl⟩ := h
  refine ⟨n, fun i ↦ Γ' ∩ Γs i, fun i ↦ (hsep i).mono inter_subset_right, ?_⟩
  rw [← inter_iUnion, inter_eq_left.2 hs]

/-- If the balls of radius `δ` centred at points of `Γ` contain at most `N` points of `Γ`, then
`Γ` is a finite union of separated sets. No triangle inequality is needed. -/
theorem isFiniteUnionSeparatedFor_of_encard_le (hsymm : ∀ a ∈ Γ, ∀ b ∈ Γ, d a b = d b a)
    (hself : ∀ a ∈ Γ, d a a = 0) (hδ : 0 < δ) {N : ℕ}
    (h : ∀ z ∈ Γ, (Γ ∩ dBall d z δ).encard ≤ N) : IsFiniteUnionSeparatedFor d Γ := by
  induction N generalizing Γ with
  | zero =>
    have : Γ = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have h0 := h z hz
      rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h0
      exact h0.subset ⟨hz, by simpa [hself z hz] using hδ⟩
    exact ⟨0, fun _ ↦ ∅, fun i ↦ i.elim0, by simp [this]⟩
  | succ N ih =>
    obtain ⟨Γ', hsub, hsep, hcov⟩ := exists_subset_separated_cover hsymm hself hδ
    have hrest : IsFiniteUnionSeparatedFor d (Γ \ Γ') := by
      refine ih (fun a ha b hb ↦ hsymm a ha.1 b hb.1) (fun a ha ↦ hself a ha.1) fun z hz ↦ ?_
      obtain ⟨y, hy, hzy⟩ := hcov z hz.1
      have hsub' : insert y ((Γ \ Γ') ∩ dBall d z δ) ⊆ Γ ∩ dBall d z δ :=
        insert_subset ⟨hsub hy, hzy⟩ (inter_subset_inter_left _ sdiff_subset)
      have := (encard_le_encard hsub').trans (h z hz.1)
      have hy' : y ∉ (Γ \ Γ') ∩ dBall d z δ := fun h' ↦ h'.1.2 hy
      rw [encard_insert_of_notMem hy', Nat.cast_add, Nat.cast_one] at this
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 this
    have := (IsSeparatedFor.isFiniteUnionSeparatedFor ⟨δ, hδ, hsep⟩).union hrest
    rwa [union_sdiff_cancel hsub] at this

/-- A finite union `Γ ⊆ S` of separated sets has a bounded number of points in the balls of small
radius with centres in `S`; `d` is symmetric and satisfies the triangle inequality on `S`. -/
theorem IsFiniteUnionSeparatedFor.exists_encard_le (h : IsFiniteUnionSeparatedFor d Γ)
    (hsymm : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, d a c ≤ d a b + d b c) (hΓ : Γ ⊆ S) :
    ∃ r > 0, ∃ N : ℕ, ∀ z ∈ S, (Γ ∩ dBall d z r).encard ≤ N := by
  obtain ⟨n, Γs, hsep, rfl⟩ := h
  choose δs hδs hs using hsep
  obtain ⟨r, hr, hrle⟩ : ∃ r > 0, ∀ i, r ≤ δs i / 2 := by
    have h0 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i, r ≤ δs i / 2 :=
      Filter.eventually_all.2 fun i ↦ nhdsWithin_le_nhds (eventually_le_nhds (half_pos (hδs i)))
    obtain ⟨r, hr, hrpos⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨r, hrpos, hr⟩
  refine ⟨r, hr, n, fun z hz ↦ ?_⟩
  rw [iUnion_inter]
  have h1 := Finset.univ.set_encard_biUnion_le fun i ↦ Γs i ∩ dBall d z r
  simp only [Finset.mem_univ, iUnion_true] at h1
  refine h1.trans ((Finset.sum_le_sum fun i _ ↦ encard_le_one_iff_subsingleton.2
    (subsingleton_inter_dBall hsymm htri ((subset_iUnion Γs i).trans hΓ) (hs i) hz
      (hrle i))).trans ?_)
  simp

/-- A set `Γ ⊆ S` is a finite union of separated sets if and only if, for some `r > 0`, the number
of its points in the balls of radius `r` with centres in `S` is bounded; `d` is symmetric, vanishes
on the diagonal and satisfies the triangle inequality on `S`. -/
theorem isFiniteUnionSeparatedFor_iff (hsymm : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a)
    (hself : ∀ a ∈ S, d a a = 0) (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, d a c ≤ d a b + d b c)
    (hΓ : Γ ⊆ S) :
    IsFiniteUnionSeparatedFor d Γ ↔ ∃ r > 0, ∃ N : ℕ, ∀ z ∈ S, (Γ ∩ dBall d z r).encard ≤ N :=
  ⟨fun h ↦ h.exists_encard_le hsymm htri hΓ, fun ⟨_, hr, _, h⟩ ↦
    isFiniteUnionSeparatedFor_of_encard_le (fun a ha b hb ↦ hsymm a (hΓ ha) b (hΓ hb))
      (fun a ha ↦ hself a (hΓ ha)) hr fun z hz ↦ h z (hΓ hz)⟩

/-! ## Metric spaces -/

section Metric

variable [PseudoMetricSpace X]

/-- Separation for `dist` in terms of Mathlib's `Metric.IsSeparated` (which asks for the strict
inequality `ε < edist a b`). -/
theorem isSeparatedFor_dist_iff_isSeparated :
    IsSeparatedFor dist Γ ↔ ∃ ε : ℝ≥0, 0 < ε ∧ Metric.IsSeparated ε Γ := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨(δ / 2).toNNReal, Real.toNNReal_pos.2 (half_pos hδ), fun a ha b hb hab ↦ ?_⟩
    change ENNReal.ofReal (δ / 2) < edist a b
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans_le (h a ha b hb hab))).2
      ((half_lt_self hδ).trans_le (h a ha b hb hab))
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun a ha b hb hab ↦ ?_⟩
    have : (ε : ℝ≥0∞) < edist a b := h ha hb hab
    rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at this
    exact this.le

/-- A separated subset of a separable set is countable. -/
theorem IsSeparatedFor.countable [TopologicalSpace.SeparableSpace X] (h : IsSeparatedFor dist Γ) :
    Γ.Countable := by
  obtain ⟨ε, hε, h⟩ := isSeparatedFor_dist_iff_isSeparated.1 h
  exact h.countable_of_isSeparable (by simpa using hε.ne')
    (TopologicalSpace.IsSeparable.of_separableSpace Γ)

/-- A separated set meets a totally bounded set in a finite set. -/
theorem IsSeparatedFor.finite_inter (h : IsSeparatedFor dist Γ) {K : Set X}
    (hK : TotallyBounded K) : (Γ ∩ K).Finite := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK (δ / 2) (half_pos hδ)
  refine finite_of_encard_le_coe (encard_inter_le_of_subset_iUnion_dBall (S := univ)
    (fun a _ b _ ↦ dist_comm a b) (fun a _ b _ c _ ↦ dist_triangle a b c) (subset_univ _) h
    (t := ht.toFinset) (c := id) (fun _ _ ↦ mem_univ _) ?_)
  simpa using hcov

/-- A separated set has finitely many points in each ball of a proper space. -/
theorem IsSeparatedFor.finite_inter_ball [ProperSpace X] (h : IsSeparatedFor dist Γ) (z : X)
    (r : ℝ) : (Γ ∩ ball z r).Finite :=
  h.finite_inter ((isCompact_closedBall z r).totallyBounded.subset ball_subset_closedBall)

/-- The balls of a fixed radius around the points of a separated set are locally finite. -/
theorem IsSeparatedFor.locallyFinite_ball [ProperSpace X] (h : IsSeparatedFor dist Γ) (r : ℝ) :
    LocallyFinite fun a : Γ ↦ ball (a : X) r := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds _ one_pos, ?_⟩
  refine ((h.finite_inter_ball x (r + 1)).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨a, ha⟩ ⟨w, hw1, hw2⟩
  refine ⟨ha, ?_⟩
  rw [mem_ball] at hw1 hw2 ⊢
  have := dist_triangle a w x
  rw [dist_comm] at hw1
  linarith

end Metric

/-- A separated set of a metric space is closed. -/
theorem IsSeparatedFor.isClosed [MetricSpace X] (h : IsSeparatedFor dist Γ) : IsClosed Γ := by
  obtain ⟨δ, hδ, h⟩ := h
  exact Metric.isClosed_of_pairwise_le_dist hδ fun a ha b hb hab ↦ h a ha b hb hab

/-! ## Finite-dimensional normed spaces -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Γ : Set E}

/-- A `δ`-separated set in a real normed space of dimension `n` has at most `(2r/δ + 1)ⁿ` points in
a ball of radius `r`. -/
theorem encard_inter_ball_le (hδ : 0 < δ) (h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b)
    (z : E) (r : ℝ) :
    ((Γ ∩ ball z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ finrank ℝ E) := by
  borelize E
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set μ : Measure E := Measure.addHaar
  set n := finrank ℝ E
  have hd : (Γ ∩ ball z r).PairwiseDisjoint fun a ↦ ball a (δ / 2) := by
    simpa only [dBall_dist, inter_univ] using
      (pairwiseDisjoint_dBall (S := univ) (fun a _ b _ ↦ dist_comm a b)
        (fun a _ b _ c _ ↦ dist_triangle a b c) (subset_univ Γ) h).subset inter_subset_left
  have hpack := encard_mul_le_measure μ hd (T := ball z (r + δ / 2))
    (c := ENNReal.ofReal ((δ / 2) ^ n) * μ (ball 0 1)) (fun _ _ ↦ measurableSet_ball)
    (fun a ha ↦ ball_subset_ball' (by have := mem_ball.1 ha.2; linarith))
    (fun a _ ↦ (Measure.addHaar_ball_of_pos μ a (half_pos hδ)).ge)
  have hsum : (r + δ / 2) ^ n = (2 * r / δ + 1) ^ n * (δ / 2) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [Measure.addHaar_ball_of_pos μ z (by positivity : 0 < r + δ / 2), hsum,
    ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal _)] at hpack
  have h0 : ENNReal.ofReal ((δ / 2) ^ n) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact (ENNReal.mul_le_mul_iff_left (mul_ne_zero h0 (measure_ball_pos μ 0 one_pos).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).1 hpack

/-- The number of points of a separated set in the balls of a fixed radius is bounded. -/
theorem IsSeparatedFor.exists_encard_inter_ball_le (h : IsSeparatedFor dist Γ) (r : ℝ) :
    ∃ N : ℕ, ∀ z, (Γ ∩ ball z r).encard ≤ N := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨⌊(2 * r / δ + 1) ^ finrank ℝ E⌋₊, fun z ↦ ?_⟩
  have h1 := encard_inter_ball_le hδ h z r
  have hfin : (Γ ∩ ball z r).Finite :=
    IsSeparatedFor.finite_inter_ball ⟨δ, hδ, h⟩ z r
  rw [← hfin.cast_ncard_eq] at h1 ⊢
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h1
  rcases le_or_gt 0 ((2 * r / δ + 1) ^ finrank ℝ E) with h0 | h0
  · exact_mod_cast Nat.le_floor ((ENNReal.ofReal_le_ofReal_iff h0).1 h1)
  · rw [ENNReal.ofReal_of_nonpos h0.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    have : (Γ ∩ ball z r).ncard = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
    simp [this]

/-- A finite union of separated sets has a bounded number of points in the balls of any fixed
radius. -/
theorem IsFiniteUnionSeparatedFor.exists_encard_inter_ball_le
    (h : IsFiniteUnionSeparatedFor dist Γ) (r : ℝ) :
    ∃ N : ℕ, ∀ z, (Γ ∩ ball z r).encard ≤ N := by
  obtain ⟨n, Γs, hsep, rfl⟩ := h
  choose N hN using fun i ↦ (hsep i).exists_encard_inter_ball_le r
  refine ⟨∑ i, N i, fun z ↦ ?_⟩
  rw [iUnion_inter, Nat.cast_sum]
  have h1 := Finset.univ.set_encard_biUnion_le fun i ↦ Γs i ∩ ball z r
  simp only [Finset.mem_univ, iUnion_true] at h1
  exact h1.trans (Finset.sum_le_sum fun i _ ↦ hN i z)

/-- In a finite-dimensional normed space, a set is a finite union of separated sets if and only if
the number of its points in the balls of radius `r` is bounded; any `r > 0` can be taken. -/
theorem isFiniteUnionSeparatedFor_dist_iff {r : ℝ} (hr : 0 < r) :
    IsFiniteUnionSeparatedFor dist Γ ↔ ∃ N : ℕ, ∀ z, (Γ ∩ ball z r).encard ≤ N := by
  refine ⟨fun h ↦ h.exists_encard_inter_ball_le r, fun ⟨N, h⟩ ↦ ?_⟩
  exact isFiniteUnionSeparatedFor_of_encard_le (fun a _ b _ ↦ dist_comm a b)
    (fun a _ ↦ dist_self a) hr fun z _ ↦ by
    simpa only [dBall_dist] using h z

end Normed

end AnalysisToolkit
