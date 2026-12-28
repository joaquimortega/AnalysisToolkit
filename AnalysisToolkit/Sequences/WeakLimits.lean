/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sequences.Separated

/-!
# Weak convergence of sets

The sets `Λ i ⊆ X` of a metric space converge weakly to `Γ` along a filter `l` if on every compact
set `K`, and for every `ε > 0`, eventually `Γ ∩ K` lies in the `ε`-neighbourhood of `Λ i` and
`Λ i ∩ K` lies in the `ε`-neighbourhood of `Γ`. For a closed `Γ` in a locally compact space this is
convergence in the sense of Kuratowski (`tendstoSetWeakly_iff_kuratowski`).

## Main definitions

* `AnalysisToolkit.TendstoSetWeakly Λ l Γ`: weak convergence of the sets `Λ i` to `Γ` along `l`.

## Main results

* `tendstoSetWeakly_iff_kuratowski`: the relation with Kuratowski convergence;
  `tendstoSetWeakly_iff_ball`: in a proper space, balls around a point instead of compact sets.
* `exists_subseq_tendstoSetWeakly`: in a proper space every sequence of sets has a weakly convergent
  subsequence (simultaneously for countably many sequences); `tendstoSetWeakly_ultrafilter`: along
  an ultrafilter the sets converge, to a closed set
  (`isClosed_setOf_eventually_inter_nonempty`).
* `TendstoSetWeakly.image_isometryEquiv`, `TendstoSetWeakly.image_add`: isometries, translations.
* `TendstoSetWeakly.le_dist`, `TendstoSetWeakly.encard_inter_ball_le`: a uniform separation and a
  uniform bound on the number of points in the balls of a fixed radius pass to the limit.
* `TendstoSetWeakly.tendsto_tsum`: convergence of the sums over uniformly separated sets of a
  continuous function with compact support.

Weak limits of translates are in `AnalysisToolkit.Sequences.WeakTranslates`.
Lemmas on Lipschitz deformations of sets are not included.

**Relation with Tau Ceti.** The two conditions in `tendstoSetWeakly_iff_kuratowski` are the fields
of `TauCeti.IsKuratowskiLimit l Λ Γ` (`TauCeti/Topology/Sets/KuratowskiLimit.lean`). That module
is not imported; the compactness argument of
`TauCeti.exists_strictMono_isKuratowskiLimit` is repeated here, for countably many sequences.

**Provenance.** `StrictDensity/Defs.lean` and `StrictDensity/Abstract/WeakSets.lean` of MR4019089
(copied in `GaborDeformation/Localization` of MR3336091), generalized from sequences in
finite-dimensional normed spaces to filters and metric spaces; `ulimSet` of
`OrtegaCerdaSeip/Beurling/WeakLimits.lean` of MR3223467 (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open Metric Set Filter
open scoped Topology ENNReal

namespace AnalysisToolkit

variable {ι ι' X Y : Type*} {l : Filter ι} {Λ Λ' : ι → Set X} {Γ Γ' : Set X}

/-! ## The definition -/

section Pseudo

variable [PseudoMetricSpace X]

/-- The sets `Λ i` **converge weakly** to `Γ` along `l`: for every compact set `K` and every
`ε > 0`, eventually `Γ ∩ K` is contained in the open `ε`-neighbourhood of `Λ i` and `Λ i ∩ K` in the
open `ε`-neighbourhood of `Γ`. The limit is determined only up to closure. -/
def TendstoSetWeakly (Λ : ι → Set X) (l : Filter ι) (Γ : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, Γ ∩ K ⊆ thickening ε (Λ i) ∧ Λ i ∩ K ⊆ thickening ε Γ

/-- Weak convergence is preserved by reindexing, in particular by passing to a subsequence. -/
theorem TendstoSetWeakly.comp (h : TendstoSetWeakly Λ l Γ) {k : ι' → ι} {l' : Filter ι'}
    (hk : Tendsto k l' l) : TendstoSetWeakly (fun j ↦ Λ (k j)) l' Γ :=
  fun K hK ε hε ↦ hk.eventually (h K hK ε hε)

/-- Weak convergence along a filter implies weak convergence along every finer filter. -/
theorem TendstoSetWeakly.mono_left (h : TendstoSetWeakly Λ l Γ) {l' : Filter ι} (hl : l' ≤ l) :
    TendstoSetWeakly Λ l' Γ :=
  fun K hK ε hε ↦ (h K hK ε hε).filter_mono hl

/-- Every point of the limit is eventually approximated by points of the sets. -/
theorem TendstoSetWeakly.eventually_exists_dist_lt (h : TendstoSetWeakly Λ l Γ) {a : X}
    (ha : a ∈ Γ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∃ b ∈ Λ i, dist a b < ε :=
  (h {a} isCompact_singleton ε hε).mono fun _ hi ↦ mem_thickening_iff.1 (hi.1 ⟨ha, rfl⟩)

/-- A point of the limit is a limit of points of the sets. -/
theorem TendstoSetWeakly.exists_tendsto {Λ : ℕ → Set X} (h : TendstoSetWeakly Λ atTop Γ) {a : X}
    (ha : a ∈ Γ) : ∃ x : ℕ → X, (∀ᶠ j in atTop, x j ∈ Λ j) ∧ Tendsto x atTop (𝓝 a) := by
  classical
  have hch : ∀ j : ℕ, ∃ b : X, (Λ j).Nonempty →
      b ∈ Λ j ∧ dist a b < infDist a (Λ j) + 1 / (j + 1) := by
    intro j
    by_cases hne : (Λ j).Nonempty
    · have hpos : (0 : ℝ) < 1 / (j + 1) := by positivity
      obtain ⟨b, hb, hab⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist a (Λ j)) hpos)
      exact ⟨b, fun _ ↦ ⟨hb, hab⟩⟩
    · exact ⟨a, fun h ↦ absurd h hne⟩
  choose x hx using hch
  have hne : ∀ᶠ j in atTop, (Λ j).Nonempty := by
    filter_upwards [h.eventually_exists_dist_lt ha one_pos] with j ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  have h0 : Tendsto (fun j ↦ infDist a (Λ j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [h.eventually_exists_dist_lt ha hε] with j ⟨b, hb, hab⟩
    rw [dist_zero_right, Real.norm_of_nonneg infDist_nonneg]
    exact (infDist_le_dist_of_mem hb).trans_lt hab
  refine ⟨x, hne.mono fun j hj ↦ (hx j hj).1, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h1 := h0.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h1
  filter_upwards [hne] with j hj
  rw [dist_comm]
  exact (hx j hj).2.le

/-- A limit of the sets is also a limit if it is replaced by its closure. -/
theorem tendstoSetWeakly_closure_iff [WeaklyLocallyCompactSpace X] :
    TendstoSetWeakly Λ l (closure Γ) ↔ TendstoSetWeakly Λ l Γ := by
  constructor
  · intro h K hK ε hε
    filter_upwards [h K hK ε hε] with i hi
    exact ⟨(inter_subset_inter_left _ subset_closure).trans hi.1,
      hi.2.trans thickening_closure.subset⟩
  · intro h K hK ε hε
    obtain ⟨r, hr, hKr⟩ := hK.exists_isCompact_cthickening
    filter_upwards [h _ hKr (ε / 2) (half_pos hε), h K hK ε hε] with i hi hi'
    refine ⟨fun x hx ↦ ?_, hi'.2.trans thickening_closure.symm.subset⟩
    obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.1 hx.1 (min r (ε / 2))
      (lt_min hr (half_pos hε))
    have haK : a ∈ cthickening r K :=
      mem_cthickening_of_dist_le a x r K hx.2 (by
        rw [dist_comm]
        exact hxa.le.trans (min_le_left _ _))
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hi.1 ⟨ha, haK⟩)
    refine mem_thickening_iff.2 ⟨b, hb, ?_⟩
    linarith [dist_triangle x a b, hxa.trans_le (min_le_right _ _)]

/-- In a proper space it is enough to test weak convergence on the balls around one point. -/
theorem tendstoSetWeakly_iff_ball [ProperSpace X] (c : X) :
    TendstoSetWeakly Λ l Γ ↔ ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∀ᶠ i in l, Γ ∩ ball c R ⊆ thickening ε (Λ i) ∧ Λ i ∩ ball c R ⊆ thickening ε Γ := by
  constructor
  · intro h R ε _ hε
    filter_upwards [h _ (isCompact_closedBall c R) ε hε] with i hi
    exact ⟨(inter_subset_inter_right _ ball_subset_closedBall).trans hi.1,
      (inter_subset_inter_right _ ball_subset_closedBall).trans hi.2⟩
  · intro h K hK ε hε
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 c
    filter_upwards [h R ε hR hε] with i hi
    exact ⟨(inter_subset_inter_right _ hKR).trans hi.1,
      (inter_subset_inter_right _ hKR).trans hi.2⟩

/-- **Relation with Kuratowski convergence.** In a locally compact space, the sets `Λ i` converge
weakly to the closed set `Γ` if and only if every neighbourhood of a point of `Γ` eventually meets
`Λ i`, and every point outside `Γ` has a neighbourhood that `Λ i` eventually misses. These two
conditions are those of `TauCeti.IsKuratowskiLimit l Λ Γ`. -/
theorem tendstoSetWeakly_iff_kuratowski [WeaklyLocallyCompactSpace X] (hΓ : IsClosed Γ) :
    TendstoSetWeakly Λ l Γ ↔ (∀ x ∈ Γ, ∀ U ∈ 𝓝 x, ∀ᶠ i in l, (Λ i ∩ U).Nonempty) ∧
      ∀ x ∉ Γ, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, Disjoint (Λ i) U := by
  constructor
  · intro h
    constructor
    · intro x hx U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      filter_upwards [h.eventually_exists_dist_lt hx hε] with i ⟨b, hb, hxb⟩
      exact ⟨b, hb, hεU (mem_ball'.2 hxb)⟩
    · intro x hx
      obtain ⟨r, hr, hrΓ⟩ := Metric.isOpen_iff.1 hΓ.isOpen_compl x hx
      obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
      refine ⟨K ∩ ball x (r / 2), inter_mem hKx (ball_mem_nhds _ (half_pos hr)), ?_⟩
      filter_upwards [h K hK (r / 2) (half_pos hr)] with i hi
      refine disjoint_left.2 fun b hb hbU ↦ ?_
      obtain ⟨a, ha, hba⟩ := mem_thickening_iff.1 (hi.2 ⟨hb, hbU.1⟩)
      refine hrΓ (mem_ball.2 ?_) ha
      have := mem_ball.1 hbU.2
      linarith [dist_triangle_left a x b]
  · rintro ⟨h1, h2⟩ K hK ε hε
    refine Eventually.and ?_ ?_
    · obtain ⟨t, ht, htfin, hcov⟩ := finite_approx_of_totallyBounded
        ((hK.inter_left hΓ).totallyBounded) (ε / 2) (half_pos hε)
      filter_upwards [(eventually_all_finite htfin).2 fun y hy ↦
        h1 y (ht hy).1 _ (ball_mem_nhds y (half_pos hε))] with i hi x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
      obtain ⟨b, hb, hby⟩ := hi y hy
      refine mem_thickening_iff.2 ⟨b, hb, ?_⟩
      rw [mem_ball] at hxy hby
      linarith [dist_triangle_right x b y]
    · have hC : IsCompact (K \ thickening ε Γ) := hK.diff isOpen_thickening
      have hch : ∀ x, ∃ U : Set X, x ∈ K \ thickening ε Γ →
          U ∈ 𝓝 x ∧ ∀ᶠ i in l, Disjoint (Λ i) U := by
        intro x
        by_cases hx : x ∈ K \ thickening ε Γ
        · obtain ⟨U, hU⟩ := h2 x fun h ↦ hx.2 (self_subset_thickening hε Γ h)
          exact ⟨U, fun _ ↦ hU⟩
        · exact ⟨∅, fun h ↦ absurd h hx⟩
      choose U hU using hch
      obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover U fun x hx ↦ (hU x hx).1
      filter_upwards [(eventually_all_finset t).2 fun x hx ↦ (hU x (ht x hx)).2] with i hi b hb
      by_contra hbΓ
      obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.1 (hcov ⟨hb.2, hbΓ⟩)
      exact disjoint_left.1 (hi x hx) hb.1 hbx

/-- A limit of points of the sets lies in the closure of the limit of the sets. -/
theorem TendstoSetWeakly.mem_closure [WeaklyLocallyCompactSpace X]
    (h : TendstoSetWeakly Λ l Γ) {x : ι → X} (hx : ∃ᶠ i in l, x i ∈ Λ i) {a : X}
    (ha : Tendsto x l (𝓝 a)) : a ∈ closure Γ := by
  by_contra hcon
  obtain ⟨U, hU, hdisj⟩ := ((tendstoSetWeakly_iff_kuratowski isClosed_closure).1
    (tendstoSetWeakly_closure_iff.2 h)).2 a hcon
  obtain ⟨i, hi, hiU, hd⟩ := (hx.and_eventually ((ha.eventually_mem hU).and hdisj)).exists
  exact disjoint_left.1 hd hi hiU

/-- Along a nontrivial filter the weak limit is unique up to closure. -/
theorem TendstoSetWeakly.closure_eq [WeaklyLocallyCompactSpace X] [l.NeBot]
    (h : TendstoSetWeakly Λ l Γ) (h' : TendstoSetWeakly Λ l Γ') : closure Γ = closure Γ' := by
  have key : ∀ {A B : Set X}, TendstoSetWeakly Λ l A → TendstoSetWeakly Λ l B →
      closure A ⊆ closure B := by
    intro A B hA hB x hx
    by_contra hcon
    obtain ⟨U, hU, hdisj⟩ := ((tendstoSetWeakly_iff_kuratowski isClosed_closure).1
      (tendstoSetWeakly_closure_iff.2 hB)).2 x hcon
    obtain ⟨i, hi, hi'⟩ := ((((tendstoSetWeakly_iff_kuratowski isClosed_closure).1
      (tendstoSetWeakly_closure_iff.2 hA)).1 x hx U hU).and hdisj).exists
    exact hi.ne_empty (disjoint_iff_inter_eq_empty.1 hi')
  exact (key h h').antisymm (key h' h)

/-- The weak limit of unions is the union of the weak limits. -/
theorem TendstoSetWeakly.union (h : TendstoSetWeakly Λ l Γ) (h' : TendstoSetWeakly Λ' l Γ') :
    TendstoSetWeakly (fun i ↦ Λ i ∪ Λ' i) l (Γ ∪ Γ') := by
  intro K hK ε hε
  filter_upwards [h K hK ε hε, h' K hK ε hε] with i hi hi'
  rw [union_inter_distrib_right, union_inter_distrib_right, thickening_union, thickening_union]
  exact ⟨union_subset_union hi.1 hi'.1, union_subset_union hi.2 hi'.2⟩

/-- The weak limit of finite unions is the union of the weak limits. -/
theorem TendstoSetWeakly.iUnion {κ : Type*} [Finite κ] {Λ : κ → ι → Set X} {Γ : κ → Set X}
    (h : ∀ k, TendstoSetWeakly (Λ k) l (Γ k)) :
    TendstoSetWeakly (fun i ↦ ⋃ k, Λ k i) l (⋃ k, Γ k) := by
  intro K hK ε hε
  filter_upwards [eventually_all.2 fun k ↦ h k K hK ε hε] with i hi
  simp only [iUnion_inter, thickening_iUnion]
  exact ⟨iUnion_mono fun k ↦ (hi k).1, iUnion_mono fun k ↦ (hi k).2⟩

/-- Weak limits do not change if the sets are moved by errors that tend to `0` on every compact
set. -/
theorem TendstoSetWeakly.of_close [WeaklyLocallyCompactSpace X] (h : TendstoSetWeakly Λ l Γ)
    (hclose : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      Λ i ∩ K ⊆ thickening ε (Λ' i) ∧ Λ' i ∩ K ⊆ thickening ε (Λ i)) :
    TendstoSetWeakly Λ' l Γ := by
  intro K hK ε hε
  obtain ⟨r, hr, hKr⟩ := hK.exists_isCompact_cthickening
  have hρ : 0 < min r (ε / 2) := lt_min hr (half_pos hε)
  have hmem : ∀ a ∈ K, ∀ b : X, dist a b < min r (ε / 2) → b ∈ cthickening r K := by
    intro a ha b hab
    refine mem_cthickening_of_dist_le b a r K ha ?_
    rw [dist_comm]
    exact hab.le.trans (min_le_left _ _)
  filter_upwards [h _ hKr _ hρ, hclose _ hKr _ hρ] with i hi hc
  have hsub : K ⊆ cthickening r K := self_subset_cthickening K
  constructor
  · intro a ha
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hi.1 ⟨ha.1, hsub ha.2⟩)
    obtain ⟨c, hc', hbc⟩ := mem_thickening_iff.1 (hc.1 ⟨hb, hmem a ha.2 b hab⟩)
    refine mem_thickening_iff.2 ⟨c, hc', ?_⟩
    linarith [dist_triangle a b c, hab.trans_le (min_le_right _ _),
      hbc.trans_le (min_le_right _ _)]
  · intro a ha
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hc.2 ⟨ha.1, hsub ha.2⟩)
    obtain ⟨c, hc', hbc⟩ := mem_thickening_iff.1 (hi.2 ⟨hb, hmem a ha.2 b hab⟩)
    refine mem_thickening_iff.2 ⟨c, hc', ?_⟩
    linarith [dist_triangle a b c, hab.trans_le (min_le_right _ _),
      hbc.trans_le (min_le_right _ _)]

/-! ## Compactness -/

/-- **Compactness of weak convergence** for countably many sequences at once: in a proper space
there is one subsequence along which each of the sequences of sets `Λ · k` converges weakly, with a
closed limit. -/
theorem exists_subseq_forall_tendstoSetWeakly [ProperSpace X] {κ : Type*} [Countable κ]
    (Λ : ℕ → κ → Set X) :
    ∃ (φ : ℕ → ℕ) (Γ : κ → Set X), StrictMono φ ∧ (∀ k, IsClosed (Γ k)) ∧
      ∀ k, TendstoSetWeakly (fun j ↦ Λ (φ j) k) atTop (Γ k) := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have := hBc.to_subtype
  -- record which basic open sets `Λ n k` meets, as a point of a compact metrizable space
  obtain ⟨w, φ, hφ, hw⟩ := CompactSpace.tendsto_subseq
    fun n (p : κ × B) ↦ decide ((Λ n p.1 ∩ (p.2 : Set X)).Nonempty)
  have hw' (p : κ × B) :
      ∀ᶠ n in atTop, decide ((Λ (φ n) p.1 ∩ (p.2 : Set X)).Nonempty) = w p := by
    have := tendsto_pi_nhds.1 hw p
    rwa [nhds_discrete, tendsto_pure] at this
  set Γ : κ → Set X := fun k ↦ {x | ∀ b : B, x ∈ (b : Set X) → w (k, b) = true} with hΓ
  have hcompl : ∀ k x, x ∉ Γ k → ∃ b : B, x ∈ (b : Set X) ∧ w (k, b) = false := by
    intro k x hx
    simpa [hΓ] using hx
  have hclosed : ∀ k, IsClosed (Γ k) := by
    intro k
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
    obtain ⟨b, hxb, hb⟩ := hcompl k x hx
    refine mem_of_superset ((hB.isOpen b.property).mem_nhds hxb) fun y hy hyΓ ↦ ?_
    simp [hyΓ b hy] at hb
  refine ⟨φ, Γ, hφ, hclosed, fun k ↦ (tendstoSetWeakly_iff_kuratowski (hclosed k)).2
    ⟨fun x hx U hU ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨b, hb, hxb, hbU⟩ := hB.mem_nhds_iff.1 hU
    filter_upwards [hw' (k, ⟨b, hb⟩)] with n hn
    rw [hx ⟨b, hb⟩ hxb, decide_eq_true_iff] at hn
    exact hn.mono (inter_subset_inter_right _ hbU)
  · obtain ⟨b, hxb, hb⟩ := hcompl k x hx
    refine ⟨b, (hB.isOpen b.property).mem_nhds hxb, ?_⟩
    filter_upwards [hw' (k, b)] with n hn
    rw [hb, decide_eq_false_iff_not, not_nonempty_iff_eq_empty] at hn
    exact disjoint_iff_inter_eq_empty.2 hn

/-- **Compactness of weak convergence**: in a proper space every sequence of sets has a weakly
convergent subsequence, with a closed limit. -/
theorem exists_subseq_tendstoSetWeakly [ProperSpace X] (Λ : ℕ → Set X) :
    ∃ (φ : ℕ → ℕ) (Γ : Set X), StrictMono φ ∧ IsClosed Γ ∧
      TendstoSetWeakly (fun j ↦ Λ (φ j)) atTop Γ := by
  obtain ⟨φ, Γ, hφ, hc, h⟩ := exists_subseq_forall_tendstoSetWeakly fun n (_ : Unit) ↦ Λ n
  exact ⟨φ, Γ (), hφ, hc (), h ()⟩

/-- The set of the points every neighbourhood of which meets `Λ i` eventually along `l` is closed.
-/
theorem isClosed_setOf_eventually_inter_nonempty {Z : Type*} [TopologicalSpace Z] (l : Filter ι)
    (Λ : ι → Set Z) : IsClosed {x | ∀ U ∈ 𝓝 x, ∀ᶠ i in l, (Λ i ∩ U).Nonempty} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hx
  obtain ⟨U, hU, h⟩ := hx
  obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.1 hU
  refine mem_of_superset (hV.mem_nhds hxV) fun y hy hyΓ ↦ h ?_
  exact (hyΓ V (hV.mem_nhds hy)).mono fun i hi ↦ hi.mono (inter_subset_inter_right _ hVU)

/-- Along an ultrafilter, sets of a locally compact space converge weakly to the set of the points
every neighbourhood of which meets `Λ i` for `𝒰`-most `i`. -/
theorem tendstoSetWeakly_ultrafilter [WeaklyLocallyCompactSpace X] (𝒰 : Ultrafilter ι)
    (Λ : ι → Set X) :
    TendstoSetWeakly Λ 𝒰 {x | ∀ U ∈ 𝓝 x, ∀ᶠ i in (𝒰 : Filter ι), (Λ i ∩ U).Nonempty} := by
  have hout : ∀ x, x ∉ {x | ∀ U ∈ 𝓝 x, ∀ᶠ i in (𝒰 : Filter ι), (Λ i ∩ U).Nonempty} →
      ∃ U ∈ 𝓝 x, ∀ᶠ i in (𝒰 : Filter ι), Disjoint (Λ i) U := by
    intro x hx
    simp only [mem_ofPred_eq, not_forall] at hx
    obtain ⟨U, hU, h⟩ := hx
    refine ⟨U, hU, (Ultrafilter.eventually_not.2 h).mono fun i hi ↦ ?_⟩
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hi)
  exact (tendstoSetWeakly_iff_kuratowski (isClosed_setOf_eventually_inter_nonempty _ Λ)).2
    ⟨fun x hx ↦ hx, hout⟩

/-! ## Isometries and translations -/

/-- Isometries that converge pointwise converge uniformly on compact sets. -/
private theorem eventually_forall_dist_lt_of_isometry {Z W : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace W] {F : ι → Z → W} {G : Z → W} (hF : ∀ i, Isometry (F i)) (hG : Isometry G)
    (hlim : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (G x))) {C : Set Z} (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ C, dist (F i x) (G x) < ε := by
  obtain ⟨t, -, htfin, hcov⟩ := finite_approx_of_totallyBounded hC.totallyBounded (ε / 3)
    (by positivity)
  filter_upwards [(eventually_all_finite htfin).2 fun y _ ↦
    Metric.tendsto_nhds.1 (hlim y) (ε / 3) (by positivity)] with i hi x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  rw [mem_ball] at hxy
  have h1 := dist_triangle4 (F i x) (F i y) (G y) (G x)
  rw [(hF i).dist_eq, hG.dist_eq, dist_comm y x] at h1
  linarith [hi y hy]

/-- Weak convergence is preserved by isometries `f i` that converge pointwise to an isometry `g`. -/
theorem TendstoSetWeakly.image_isometryEquiv [PseudoMetricSpace Y] [WeaklyLocallyCompactSpace X]
    (h : TendstoSetWeakly Λ l Γ) {f : ι → X ≃ᵢ Y} {g : X ≃ᵢ Y}
    (hf : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    TendstoSetWeakly (fun i ↦ f i '' Λ i) l (g '' Γ) := by
  have hsymm : ∀ y, Tendsto (fun i ↦ (f i).symm y) l (𝓝 (g.symm y)) := by
    intro y
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h1 : ∀ i, dist ((f i).symm y) (g.symm y) = dist (f i (g.symm y)) (g (g.symm y)) := by
      intro i
      rw [← (f i).dist_eq, (f i).apply_symm_apply, g.apply_symm_apply, dist_comm]
    simp only [h1]
    exact tendsto_iff_dist_tendsto_zero.1 (hf (g.symm y))
  intro K hK ε hε
  have hK' : IsCompact (g.symm '' K) := hK.image g.symm.continuous
  obtain ⟨r, hr, hKr⟩ := hK'.exists_isCompact_cthickening
  filter_upwards [h _ hKr (ε / 2) (half_pos hε),
    eventually_forall_dist_lt_of_isometry (fun i ↦ (f i).isometry) g.isometry hf hKr
      (half_pos hε),
    eventually_forall_dist_lt_of_isometry (fun i ↦ (f i).symm.isometry) g.symm.isometry hsymm hK
      hr]
    with i hi hfi hsi
  constructor
  · rintro _ ⟨⟨a, ha, rfl⟩, haK⟩
    have haK' : a ∈ cthickening r (g.symm '' K) :=
      self_subset_cthickening _ ⟨g a, haK, g.symm_apply_apply a⟩
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hi.1 ⟨ha, haK'⟩)
    refine mem_thickening_iff.2 ⟨f i b, mem_image_of_mem _ hb, ?_⟩
    have h1 := hfi a haK'
    rw [dist_comm] at h1
    have h2 := dist_triangle (g a) (f i a) (f i b)
    rw [(f i).dist_eq a b] at h2
    linarith
  · rintro _ ⟨⟨b, hb, rfl⟩, hbK⟩
    have hbK' : b ∈ cthickening r (g.symm '' K) := by
      refine mem_cthickening_of_dist_le b (g.symm (f i b)) r _ (mem_image_of_mem _ hbK) ?_
      have h1 := hsi _ hbK
      rw [(f i).symm_apply_apply] at h1
      exact h1.le
    obtain ⟨a, ha, hba⟩ := mem_thickening_iff.1 (hi.2 ⟨hb, hbK'⟩)
    refine mem_thickening_iff.2 ⟨g a, mem_image_of_mem _ ha, ?_⟩
    have h2 := dist_triangle (f i b) (g b) (g a)
    rw [g.dist_eq b a] at h2
    linarith [hfi b hbK']

/-- Weak convergence is preserved by convergent translations. -/
theorem TendstoSetWeakly.image_add {E : Type*} [SeminormedAddCommGroup E]
    [WeaklyLocallyCompactSpace E] {Λ : ι → Set E} {Γ : Set E} (h : TendstoSetWeakly Λ l Γ)
    {v : ι → E} {v₀ : E} (hv : Tendsto v l (𝓝 v₀)) :
    TendstoSetWeakly (fun i ↦ (· + v i) '' Λ i) l ((· + v₀) '' Γ) :=
  h.image_isometryEquiv (f := fun i ↦ IsometryEquiv.addRight (v i))
    (g := IsometryEquiv.addRight v₀) fun _ ↦ tendsto_const_nhds.add hv

end Pseudo

/-! ## Separation and counting in the limit -/

section Metric

variable [MetricSpace X]

/-- A uniform separation passes to weak limits. -/
theorem TendstoSetWeakly.le_dist [l.NeBot] (h : TendstoSetWeakly Λ l Γ) {δ : ℝ}
    (hδ : ∀ᶠ i in l, ∀ a ∈ Λ i, ∀ b ∈ Λ i, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b := by
  intro a ha b hb hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hd : 0 < dist a b := dist_pos.2 hab
  have hη : 0 < min (ε / 2) (dist a b / 3) := lt_min (half_pos hε) (by positivity)
  obtain ⟨i, ⟨x, hx, hax⟩, ⟨y, hy, hby⟩, hsep⟩ :=
    ((h.eventually_exists_dist_lt ha hη).and
      ((h.eventually_exists_dist_lt hb hη).and hδ)).exists
  have h1 := hax.trans_le (min_le_left _ _)
  have h2 := hby.trans_le (min_le_left _ _)
  have hxy : x ≠ y := by
    rintro rfl
    have h3 := hax.trans_le (min_le_right _ _)
    have h4 := hby.trans_le (min_le_right _ _)
    linarith [dist_triangle_right a b x]
  have h5 := dist_triangle4 x a b y
  rw [dist_comm x a] at h5
  linarith [hsep x hx y hy hxy]

/-- A weak limit of uniformly separated sets is separated, with the same constant. -/
theorem TendstoSetWeakly.isSeparatedFor [l.NeBot] (h : TendstoSetWeakly Λ l Γ) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ᶠ i in l, ∀ a ∈ Λ i, ∀ b ∈ Λ i, a ≠ b → δ ≤ dist a b) :
    IsSeparatedFor dist Γ :=
  ⟨δ, hδ, h.le_dist hsep⟩

/-- A uniform bound for the number of points in the balls of radius `r` passes to weak limits. -/
theorem TendstoSetWeakly.encard_inter_ball_le [l.NeBot] (h : TendstoSetWeakly Λ l Γ) {r : ℝ}
    {N : ℕ} (hN : ∀ᶠ i in l, ∀ x, (Λ i ∩ ball x r).encard ≤ N) (x : X) :
    (Γ ∩ ball x r).encard ≤ N := by
  classical
  by_contra hcon
  have hlt : ((N + 1 : ℕ) : ℕ∞) ≤ (Γ ∩ ball x r).encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.1 hcon)
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq hlt
  have htf : t.Finite := finite_of_encard_eq_coe htc
  -- one radius that keeps the points of `t` in the ball and apart from each other
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ t, ε < r - dist a x :=
    (eventually_all_finite htf).2 fun a ha ↦ nhdsWithin_le_nhds
      (eventually_lt_nhds (sub_pos.2 (mem_ball.1 (ht ha).2)))
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ t, ∀ b ∈ t, a ≠ b → 2 * ε < dist a b := by
    refine (eventually_all_finite htf).2 fun a _ ↦ (eventually_all_finite htf).2 fun b _ ↦ ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h ↦ absurd hab h
    · refine nhdsWithin_le_nhds ((eventually_lt_nhds (half_pos (dist_pos.2 hab))).mono
        fun ε hε _ ↦ by linarith)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  obtain ⟨i, hi, hiN⟩ := (((eventually_all_finite htf).2 fun a ha ↦
    h.eventually_exists_dist_lt (ht ha).1 hε).and hN).exists
  choose! y hy hya using hi
  have hmaps : ∀ a ∈ t, y a ∈ Λ i ∩ ball x r := by
    intro a ha
    refine ⟨hy a ha, mem_ball.2 ?_⟩
    linarith [dist_triangle_left (y a) x a, hε1 a ha, hya a ha]
  have hinj : InjOn y t := by
    intro a ha b hb hab
    by_contra hne
    have h3 := dist_triangle_right a b (y a)
    have h4 := hya b hb
    rw [← hab] at h4
    linarith [hε2 a ha b hb hne, hya a ha]
  have hle := (encard_le_encard_of_injOn hmaps hinj).trans (hiN x)
  rw [htc] at hle
  exact absurd (ENat.natCast_le_natCast.1 hle) (Nat.not_succ_le_self N)

/-- A finite union of separated sets of a metric space is closed. -/
theorem IsFiniteUnionSeparatedFor.isClosed (h : IsFiniteUnionSeparatedFor dist Γ) : IsClosed Γ := by
  obtain ⟨n, Γs, hs, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i ↦ (hs i).isClosed

/-! ## Sums over the sets -/

/-- Eventually the sum of `f` over `Λ i` is the sum over the points `y i a` of `Λ i` close to the
points `a` of the limit set that are near the support of `f`. -/
private theorem TendstoSetWeakly.eventually_tsum_eq_sum [l.NeBot] {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (h : TendstoSetWeakly Λ l Γ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᶠ i in l, ∀ a ∈ Λ i, ∀ b ∈ Λ i, a ≠ b → δ ≤ dist a b) {f : X → M}
    (hfc : HasCompactSupport f) {F : Finset X}
    (hmemF : ∀ a, a ∈ F ↔ a ∈ Γ ∧ a ∈ cthickening 1 (tsupport f)) (y : ι → X → X)
    (hspec : ∀ i a, (∃ b ∈ Λ i, dist a b < δ / 4) → y i a ∈ Λ i ∧ dist a (y i a) < δ / 4) :
    ∀ᶠ i in l, ∑' a : Λ i, f a = ∑ a ∈ F, f (y i a) := by
  classical
  have hρ : 0 < min (δ / 4) 1 := lt_min (by positivity) one_pos
  have hnear : ∀ᶠ i in l, ∀ a ∈ F, ∃ b ∈ Λ i, dist a b < δ / 4 :=
    (eventually_all_finset F).2 fun a ha ↦
      h.eventually_exists_dist_lt ((hmemF a).1 ha).1 (by positivity)
  filter_upwards [hnear, h _ hfc _ hρ, hsep] with i hi hi' hsi
  have hinj : InjOn (y i) F := by
    intro a ha b hb hab
    by_contra hne
    have h1 := (hspec i a (hi a ha)).2
    have h2 := (hspec i b (hi b hb)).2
    rw [← hab] at h2
    have h3 := h.le_dist hsep a ((hmemF a).1 ha).1 b ((hmemF b).1 hb).1 hne
    linarith [dist_triangle_right a b (y i a)]
  rw [tsum_subtype (Λ i) f, tsum_eq_sum (s := F.image (y i)) fun b hb ↦ ?_,
    Finset.sum_image hinj]
  · exact Finset.sum_congr rfl fun a ha ↦ indicator_of_mem (hspec i a (hi a ha)).1 f
  refine indicator_apply_eq_zero.2 fun hbΛ ↦ image_eq_zero_of_notMem_tsupport fun hbt ↦ hb ?_
  obtain ⟨a, ha, hba⟩ := mem_thickening_iff.1 (hi'.2 ⟨hbΛ, hbt⟩)
  have haF : a ∈ F := by
    refine (hmemF a).2 ⟨ha, mem_cthickening_of_dist_le a b 1 _ hbt ?_⟩
    rw [dist_comm]
    exact hba.le.trans (min_le_right _ _)
  refine Finset.mem_image.2 ⟨a, haF, ?_⟩
  have h1 := hspec i a (hi a haF)
  by_contra hne
  have h2 := hsi _ h1.1 b hbΛ hne
  have h3 := dist_triangle_left (y i a) b a
  rw [dist_comm a b] at h3
  linarith [h1.2, hba.trans_le (min_le_left _ _)]

/-- **Convergence of the sums over uniformly separated sets.** If the `δ`-separated sets `Λ i`
converge weakly to `Γ`, and `f` is continuous with compact support, then `∑_{a ∈ Λ i} f a` tends to
`∑_{a ∈ Γ} f a`. All these sums have finitely many nonzero terms
(`IsSeparatedFor.summable_of_hasCompactSupport`). For a finite union of separated sets apply it to
each of them: the limit then counts the points of `Γ` with multiplicity. -/
theorem TendstoSetWeakly.tendsto_tsum [ProperSpace X] {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (h : TendstoSetWeakly Λ l Γ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᶠ i in l, ∀ a ∈ Λ i, ∀ b ∈ Λ i, a ≠ b → δ ≤ dist a b) {f : X → M}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun i ↦ ∑' a : Λ i, f a) l (𝓝 (∑' a : Γ, f a)) := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hΓsep : IsSeparatedFor dist Γ := h.isSeparatedFor hδ hsep
  have hK : IsCompact (cthickening 1 (tsupport f)) := hfc.cthickening
  have hfin : (Γ ∩ cthickening 1 (tsupport f)).Finite := hΓsep.finite_inter hK.totallyBounded
  set F := hfin.toFinset with hF
  have hmemF : ∀ a, a ∈ F ↔ a ∈ Γ ∧ a ∈ cthickening 1 (tsupport f) := fun a ↦ by simp [hF]
  have hΓsum : ∑' a : Γ, f a = ∑ a ∈ F, f a := by
    rw [tsum_subtype Γ f, tsum_eq_sum (s := F) fun a ha ↦ ?_]
    · exact Finset.sum_congr rfl fun a ha ↦ indicator_of_mem ((hmemF a).1 ha).1 f
    · refine indicator_apply_eq_zero.2 fun haΓ ↦ image_eq_zero_of_notMem_tsupport fun hat ↦ ha ?_
      exact (hmemF a).2 ⟨haΓ, self_subset_cthickening _ hat⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have : ∀ i, ∑' a : Λ i, f a = ∑' a : Γ, f a := fun i ↦ by
      rw [tsum_congr fun a : Λ i ↦ (hX.false a.val).elim,
        tsum_congr fun a : Γ ↦ (hX.false a.val).elim, tsum_zero, tsum_zero]
    simp only [this]
    exact tendsto_const_nhds
  -- the point of `Λ i` near the point `a` of `Γ`
  set y : ι → X → X := fun i a ↦ Classical.epsilon fun b ↦ b ∈ Λ i ∧ dist a b < δ / 4
  have hspec : ∀ i a, (∃ b ∈ Λ i, dist a b < δ / 4) → y i a ∈ Λ i ∧ dist a (y i a) < δ / 4 :=
    fun i a hex ↦ Classical.epsilon_spec (p := fun b ↦ b ∈ Λ i ∧ dist a b < δ / 4) hex
  -- it converges to `a`, since two points of `Λ i` closer than `δ` coincide
  have hlim : ∀ a ∈ F, Tendsto (fun i ↦ y i a) l (𝓝 a) := by
    intro a ha
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [h.eventually_exists_dist_lt ((hmemF a).1 ha).1
      (lt_min hε (by positivity : 0 < δ / 4)), hsep] with i ⟨b, hb, hab⟩ hi
    have h1 := hspec i a ⟨b, hb, hab.trans_le (min_le_right _ _)⟩
    have h2 : y i a = b := by
      by_contra hne
      have h3 := hi _ h1.1 b hb hne
      have h4 := dist_triangle_left (y i a) b a
      linarith [h1.2, hab.trans_le (min_le_right _ _)]
    rw [h2, dist_comm]
    exact hab.trans_le (min_le_left _ _)
  have hsum : Tendsto (fun i ↦ ∑ a ∈ F, f (y i a)) l (𝓝 (∑ a ∈ F, f a)) :=
    tendsto_finsetSum F fun a ha ↦ (hf.tendsto a).comp (hlim a ha)
  rw [hΓsum]
  refine hsum.congr' ?_
  filter_upwards [h.eventually_tsum_eq_sum hδ hsep hfc hmemF y hspec] with i hi using hi.symm

/-- The sum over a separated set of a function with compact support has finitely many nonzero
terms. -/
theorem IsSeparatedFor.summable_of_hasCompactSupport {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (h : IsSeparatedFor dist Γ) {f : X → M} (hf : HasCompactSupport f) :
    Summable fun a : Γ ↦ f a := by
  refine summable_of_hasFiniteSupport <|
    ((h.finite_inter hf.totallyBounded).preimage Subtype.val_injective.injOn).subset ?_
  intro a ha
  exact ⟨a.property, subset_tsupport f ha⟩

end Metric

end AnalysisToolkit
