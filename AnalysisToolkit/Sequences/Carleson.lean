/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sequences.Separated

/-!
# Carleson measures, and sums over separated sets

A measure is *Carleson* on a set `S` of centres if `ν (ball x r) ≤ K r` for all `x ∈ S`. The real
line in `ℂ` (two-sided Carleson measures) and the whole space are special cases.

## Main definitions

* `AnalysisToolkit.IsCarlesonWith S r₀ ν K`: `ν (ball x r) ≤ K r` for `x ∈ S` and `r ≥ r₀`, `r > 0`.
* `AnalysisToolkit.IsCarleson S ν`: the same for all `r > 0` with some constant.
* `AnalysisToolkit.IsRelativelyDense μ E`: `μ (E ∩ ball z R)` is bounded below uniformly in `z`;
  `AnalysisToolkit.IsRelativelyDenseFor d S μ E` is the same for the balls of a distance `d` with
  centres in `S`.

## Main results

* `count_restrict_withDensity_apply`: the measure `∑_{a ∈ Γ} c a δ_a` on measurable sets.
* `isFiniteUnionSeparatedFor_dist_iff_measure_ball_le`: `Γ` is a finite union of separated sets if
  and only if its counting measure is uniformly bounded on unit balls.
* `tsum_setLIntegral_le_of_encard_le`: bounded overlap.
* `tsum_mul_measure_ball_le_lintegral`, `IsSeparatedFor.exists_tsum_one_add_dist_rpow_le`,
  `IsSeparatedFor.exists_tsum_exp_neg_dist_le`: sums of radial decreasing kernels over separated
  sets.

**Provenance.** `OrtegaCerdaSeip/Carleson/Basic.lean` of MR1682065 (Carleson measures, general
metric space and centres instead of discs centred on `ℝ`), `SamplingMeasures/Carleson.lean` and
`SamplingMeasures/Defs.lean` of MR1676043 (Fubini bound, relative denseness), and
`BerndtssonOrtegaCerda/Geometry/Separated.lean` of MR1655834 (bounded overlap). The decay sums
replace the lattice estimates of `BeurlingDensity` (MR1655834) by a volume comparison (same author,
Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {X : Type*}

/-! ## Sums of point masses -/

section Count

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The counting measure of `Γ` is the sum of the Dirac masses at its points. -/
theorem count_restrict_eq_sum_dirac (Γ : Set X) :
    Measure.count.restrict Γ = Measure.sum fun a : Γ ↦ Measure.dirac (a : X) := by
  ext s hs
  have h : ∀ a : X, Measure.dirac a s = s.indicator 1 a := fun a ↦ Measure.dirac_apply' _ hs
  rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
  simp only [h]
  rw [tsum_subtype Γ (s.indicator 1), indicator_indicator, ← tsum_subtype]
  simp only [Pi.one_apply]
  rw [ENNReal.tsum_set_one, inter_comm Γ]
  rcases (s ∩ Γ).finite_or_infinite with hfin | hinf
  · rw [Measure.count_apply_finite _ hfin, hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  · rw [Measure.count_apply_infinite hinf, hinf.encard_eq, ENat.toENNReal_top]

/-- Integrals for the counting measure of `Γ` are sums over `Γ`, for every function. -/
theorem lintegral_count_restrict (Γ : Set X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂Measure.count.restrict Γ = ∑' a : Γ, f a := by
  rw [count_restrict_eq_sum_dirac, lintegral_sum_measure]
  simp only [lintegral_dirac]

/-- The measure `∑_{a ∈ Γ} c a δ_a`, written `(count.restrict Γ).withDensity c`, on a measurable
set. -/
theorem count_restrict_withDensity_apply (Γ : Set X) (c : X → ℝ≥0∞) {s : Set X}
    (hs : MeasurableSet s) :
    (Measure.count.restrict Γ).withDensity c s = ∑' a : (Γ ∩ s : Set X), c a := by
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count_restrict,
    tsum_subtype Γ (s.indicator c), indicator_indicator, tsum_subtype (Γ ∩ s) c]

/-- The counting measure of `Γ` on a measurable set counts the points of `Γ` in it. -/
theorem count_restrict_apply_eq_encard (Γ : Set X) {s : Set X} (hs : MeasurableSet s) :
    Measure.count.restrict Γ s = ((Γ ∩ s).encard : ℝ≥0∞) := by
  rw [← withDensity_one (μ := Measure.count.restrict Γ), count_restrict_withDensity_apply Γ 1 hs]
  exact ENNReal.tsum_set_one _

end Count

/-! ## Carleson measures -/

section Carleson

variable [PseudoMetricSpace X] [MeasurableSpace X] {S S' : Set X} {r₀ r₁ : ℝ} {ν ν' : Measure X}
  {K K' : ℝ≥0}

/-- `ν (ball x r) ≤ K r` for all centres `x ∈ S` and all radii `r > 0` with `r₀ ≤ r`. For `r₀ = 0`
this is all radii; for `r₀ > 0` it is the Carleson condition at large scales.

This is one-dimensional growth, the classical condition for Hardy spaces. It is not the embedding
`∫ |f|^p dμ ≤ K ‖f‖^p` that MR1676043 calls Carleson measure, nor the condition for Fock spaces
(`exists_measure_ball_le_of_radius`). -/
def IsCarlesonWith (S : Set X) (r₀ : ℝ) (ν : Measure X) (K : ℝ≥0) : Prop :=
  ∀ x ∈ S, ∀ r : ℝ, 0 < r → r₀ ≤ r → ν (ball x r) ≤ K * ENNReal.ofReal r

/-- `ν` is a *Carleson measure* for the centres `S`: `ν (ball x r) ≤ K r` for all `x ∈ S`, `r > 0`,
with some constant `K`.

This is one-dimensional growth, the classical condition for Hardy spaces. It is not the embedding
`∫ |f|^p dμ ≤ K ‖f‖^p` that MR1676043 calls Carleson measure, nor the condition for Fock spaces
(`exists_measure_ball_le_of_radius`). -/
def IsCarleson (S : Set X) (ν : Measure X) : Prop :=
  ∃ K : ℝ≥0, IsCarlesonWith S 0 ν K

/-- The Carleson condition passes to smaller sets of centres, larger radii, smaller measures and
larger constants. -/
theorem IsCarlesonWith.mono (h : IsCarlesonWith S r₀ ν K) (hS : S' ⊆ S) (hr : r₀ ≤ r₁)
    (hν : ν' ≤ ν) (hK : K ≤ K') : IsCarlesonWith S' r₁ ν' K' := fun x hx r hr0 hr1 ↦
  (hν _).trans <| (h x (hS hx) r hr0 (hr.trans hr1)).trans
    (mul_le_mul_left (by exact_mod_cast hK) _)

/-- Sums of Carleson measures are Carleson measures. -/
theorem IsCarlesonWith.add (h : IsCarlesonWith S r₀ ν K) (h' : IsCarlesonWith S r₀ ν' K') :
    IsCarlesonWith S r₀ (ν + ν') (K + K') := fun x hx r hr0 hr1 ↦ by
  rw [add_apply, ENNReal.coe_add, add_mul]
  exact add_le_add (h x hx r hr0 hr1) (h' x hx r hr0 hr1)

/-- A measure dominated by a multiple of a Carleson measure is Carleson. -/
theorem IsCarlesonWith.of_le_smul (h : IsCarlesonWith S r₀ ν K) {c : ℝ≥0} (hν : ν' ≤ c • ν) :
    IsCarlesonWith S r₀ ν' (c * K) := fun x hx r hr0 hr1 ↦ by
  refine (hν _).trans ?_
  change (c : ℝ≥0∞) * ν (ball x r) ≤ _
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h x hx r hr0 hr1) _

/-- A density bounded by `c` almost everywhere multiplies the constant at most by `c`. -/
theorem IsCarlesonWith.withDensity [OpensMeasurableSpace X] (h : IsCarlesonWith S r₀ ν K)
    {f : X → ℝ≥0∞} {c : ℝ≥0} (hf : ∀ᵐ z ∂ν, f z ≤ c) :
    IsCarlesonWith S r₀ (ν.withDensity f) (c * K) := fun x hx r hr0 hr1 ↦ by
  rw [withDensity_apply _ measurableSet_ball]
  refine (lintegral_mono_ae (ae_restrict_of_ae hf)).trans ?_
  rw [setLIntegral_const, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h x hx r hr0 hr1) _

/-- The push-forward of a Carleson measure under a map for which preimages of balls centred on
`S'` lie in balls of the same radius centred on `S`. -/
theorem IsCarlesonWith.map {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {T : Set Y} {f : X → Y} (hf : Measurable f)
    (h : IsCarlesonWith S r₀ ν K) (hT : ∀ y ∈ T, ∃ x ∈ S, ∀ r, f ⁻¹' ball y r ⊆ ball x r) :
    IsCarlesonWith T r₀ (ν.map f) K := fun y hy r hr0 hr1 ↦ by
  obtain ⟨x, hx, hsub⟩ := hT y hy
  rw [Measure.map_apply hf measurableSet_ball]
  exact (measure_mono (hsub r)).trans (h x hx r hr0 hr1)

/-- Below the scale `r₀ > 0` the large-scale condition still gives `ν (ball x r) ≤ K r₀`. -/
theorem IsCarlesonWith.measure_ball_le_max (h : IsCarlesonWith S r₀ ν K) (hr₀ : 0 < r₀) {x : X}
    (hx : x ∈ S) (r : ℝ) : ν (ball x r) ≤ K * ENNReal.ofReal (max r r₀) :=
  (measure_mono (ball_subset_ball (le_max_left _ _))).trans
    (h x hx _ (lt_max_of_lt_right hr₀) (le_max_right _ _))

/-- A finite measure is Carleson at the scales `r ≥ r₀ > 0`. -/
theorem isCarlesonWith_of_isFiniteMeasure (S : Set X) (hr₀ : 0 < r₀) (ν : Measure X)
    [IsFiniteMeasure ν] : IsCarlesonWith S r₀ ν ((ν univ).toNNReal / r₀.toNNReal) := by
  intro x _ r _ hr
  have h0 : r₀.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hr₀).ne'
  rw [ENNReal.coe_div h0, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  calc ν (ball x r) ≤ ν univ := measure_mono (subset_univ _)
    _ = ν univ / r₀.toNNReal * r₀.toNNReal :=
      (ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 h0) ENNReal.coe_ne_top).symm
    _ ≤ ν univ / r₀.toNNReal * ENNReal.ofReal r :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hr) _

end Carleson

/-! ## Measures bounded on balls of a fixed radius -/

section Bounded

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]

/-- In a proper normed group, a measure uniformly bounded on the balls of one radius `r > 0` is
uniformly bounded on the balls of every radius. -/
theorem exists_measure_ball_le_of_radius {ν : Measure E} {r : ℝ} (hr : 0 < r)
    (h : ∃ C : ℝ≥0, ∀ x, ν (ball x r) ≤ C) (R : ℝ) : ∃ C : ℝ≥0, ∀ x, ν (ball x R) ≤ C := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : E) R).finite_cover_balls hr
  refine ⟨ht.toFinset.card * C, fun x ↦ ?_⟩
  have hsub : ball x R ⊆ ⋃ c ∈ ht.toFinset, ball (x + c) r := by
    intro w hw
    have hw' : w - x ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hw).le
    obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 (hcov hw')
    refine mem_iUnion₂.2 ⟨c, ht.mem_toFinset.2 hc, ?_⟩
    rwa [mem_ball, dist_eq_norm, sub_add_eq_sub_sub, ← dist_eq_norm]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c _ ↦ hC (x + c)).trans_eq ?_
  simp

end Bounded

/-- In a finite-dimensional normed space, `Γ` is a finite union of separated sets if and only if its
counting measure is uniformly bounded on the balls of radius `r`; any `r > 0` can be taken. -/
theorem isFiniteUnionSeparatedFor_dist_iff_measure_ball_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : Set E}
    {r : ℝ} (hr : 0 < r) :
    IsFiniteUnionSeparatedFor dist Γ ↔
      ∃ C : ℝ≥0, ∀ z, Measure.count.restrict Γ (ball z r) ≤ C := by
  simp only [isFiniteUnionSeparatedFor_dist_iff hr,
    count_restrict_apply_eq_encard Γ measurableSet_ball]
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun z ↦ (ENat.toENNReal_le.2 (h z)).trans_eq (by simp)⟩
  · rintro ⟨C, h⟩
    refine ⟨⌊C⌋₊, fun z ↦ ?_⟩
    have hfin : (Γ ∩ ball z r).Finite := by
      rw [← encard_lt_top_iff]
      exact ENat.toENNReal_lt_top.1 ((h z).trans_lt ENNReal.coe_lt_top)
    have h1 := h z
    rw [← hfin.cast_ncard_eq] at h1 ⊢
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe] at h1
    exact ENat.natCast_le_natCast.2 (Nat.le_floor h1)

/-! ## Bounded overlap -/

section Overlap

variable {ι : Type*} {Γ : Set ι} {B : ι → Set X} {N : ℕ}

/-- If every point lies in at most `N` of the sets `B a`, `a ∈ Γ`, then
`∑_{a ∈ Γ} 1_{B a} F ≤ N F`. -/
theorem tsum_indicator_le_of_encard_le {x : X} (h : {a ∈ Γ | x ∈ B a}.encard ≤ N)
    (F : X → ℝ≥0∞) : ∑' a : Γ, (B a).indicator F x ≤ N * F x := by
  have h1 : (fun a ↦ (B a).indicator F x) = {a | x ∈ B a}.indicator fun _ ↦ F x := by
    rfl
  rw [tsum_subtype Γ (fun a ↦ (B a).indicator F x), h1, indicator_indicator, ← tsum_subtype,
    ENNReal.tsum_set_const]
  exact mul_le_mul_left (by exact_mod_cast h) _

/-- **Bounded overlap.** If every point lies in at most `N` of the sets `B a`, `a ∈ Γ`, then
`∑_{a ∈ Γ} ∫_{B a} F ≤ N ∫ F`. -/
theorem tsum_setLIntegral_le_of_encard_le [MeasurableSpace X] (μ : Measure X) [Countable Γ]
    (hB : ∀ a ∈ Γ, MeasurableSet (B a)) (h : ∀ x, {a ∈ Γ | x ∈ B a}.encard ≤ N) {F : X → ℝ≥0∞}
    (hF : Measurable F) : ∑' a : Γ, ∫⁻ x in B a, F x ∂μ ≤ N * ∫⁻ x, F x ∂μ := by
  have hm : ∀ a : Γ, Measurable ((B a).indicator F) :=
    fun a ↦ hF.indicator (hB a a.property)
  calc ∑' a : Γ, ∫⁻ x in B a, F x ∂μ = ∑' a : Γ, ∫⁻ x, (B a).indicator F x ∂μ :=
        tsum_congr fun a ↦ (lintegral_indicator (hB a a.property) F).symm
    _ = ∫⁻ x, ∑' a : Γ, (B a).indicator F x ∂μ :=
        (lintegral_tsum fun a ↦ (hm a).aemeasurable).symm
    _ ≤ ∫⁻ x, N * F x ∂μ := lintegral_mono fun x ↦ tsum_indicator_le_of_encard_le (h x) F
    _ = N * ∫⁻ x, F x ∂μ := lintegral_const_mul _ hF

end Overlap

/-- For a finite union of separated sets in a finite-dimensional normed space,
`∑_{a ∈ Γ} ∫_{ball a R} F ≤ N ∫ F` with `N` depending only on `Γ` and `R`. -/
theorem IsFiniteUnionSeparatedFor.exists_tsum_setLIntegral_ball_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Γ : Set E} (h : IsFiniteUnionSeparatedFor dist Γ) (R : ℝ) :
    ∃ N : ℕ, ∀ (μ : Measure E) (F : E → ℝ≥0∞), Measurable F →
      ∑' a : Γ, ∫⁻ x in ball (a : E) R, F x ∂μ ≤ N * ∫⁻ x, F x ∂μ := by
  have : Countable Γ := by
    obtain ⟨n, Γs, hsep, rfl⟩ := h
    exact (countable_iUnion fun i ↦ (hsep i).countable).to_subtype
  obtain ⟨N, hN⟩ := h.exists_encard_inter_ball_le R
  refine ⟨N, fun μ F hF ↦ tsum_setLIntegral_le_of_encard_le (B := fun a ↦ ball a R) μ
    (fun _ _ ↦ measurableSet_ball) (fun x ↦ ?_) hF⟩
  refine (encard_le_encard ?_).trans (hN x)
  exact fun a ha ↦ ⟨ha.1, mem_ball_comm.1 ha.2⟩

/-- **Fubini bound.** `∫ (∫_{ball z R} G dm) dμ(z) ≤ sup_w μ (ball w R) · ∫ G dm`. -/
theorem lintegral_setLIntegral_ball_le [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ m : Measure X} [SFinite m] {R : ℝ} {C : ℝ≥0}
    (hC : ∀ z, μ (ball z R) ≤ C) {G : X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, ∫⁻ w in ball z R, G w ∂m ∂μ ≤ C * ∫⁻ w, G w ∂m := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun z ↦ ⟨ball z R, ball_mem_nhds z hR, (hC z).trans_lt ENNReal.coe_lt_top⟩⟩
  have hS : MeasurableSet {q : X × X | dist q.2 q.1 < R} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hkernel : Measurable (Function.uncurry fun z w : X ↦ (ball z R).indicator G w) := by
    have h : (Function.uncurry fun z w : X ↦ (ball z R).indicator G w) =
        {q : X × X | dist q.2 q.1 < R}.indicator fun q ↦ G q.2 := by
      ext ⟨z, w⟩
      simp [indicator, mem_ball]
    rw [h]
    exact (hG.comp measurable_snd).indicator hS
  calc ∫⁻ z, ∫⁻ w in ball z R, G w ∂m ∂μ
      = ∫⁻ z, ∫⁻ w, (ball z R).indicator G w ∂m ∂μ :=
        lintegral_congr fun z ↦ (lintegral_indicator measurableSet_ball G).symm
    _ = ∫⁻ w, ∫⁻ z, (ball z R).indicator G w ∂μ ∂m :=
        lintegral_lintegral_swap hkernel.aemeasurable
    _ = ∫⁻ w, G w * μ (ball w R) ∂m := by
        refine lintegral_congr fun w ↦ ?_
        have h : (fun z ↦ (ball z R).indicator G w) = (ball w R).indicator fun _ ↦ G w := by
          ext z
          simp [indicator, mem_ball, dist_comm z w]
        rw [h, lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ ≤ ∫⁻ w, G w * C ∂m := lintegral_mono fun w ↦ mul_le_mul_right (hC w) _
    _ = C * ∫⁻ w, G w ∂m := by rw [lintegral_mul_const _ hG, mul_comm]

/-! ## Sums of decreasing radial kernels over separated sets -/

section Decay

/-- **Comparison of a sum with an integral.** For a `δ`-separated set `Γ` and a decreasing `f`,
`∑_{a ∈ Γ} f (dist z a) μ (ball a (δ/2)) ≤ ∫ f (dist z w - δ/2) dμ(w)`. -/
theorem tsum_mul_measure_ball_le_lintegral [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) {Γ : Set X} [Countable Γ] {δ : ℝ}
    (h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) {f : ℝ → ℝ≥0∞} (hf : Antitone f) (z : X) :
    ∑' a : Γ, f (dist z a) * μ (ball (a : X) (δ / 2)) ≤ ∫⁻ w, f (dist z w - δ / 2) ∂μ := by
  have hd : Pairwise (Function.onFun Disjoint fun a : Γ ↦ ball (a : X) (δ / 2)) := fun a b hab ↦ by
    have := pairwiseDisjoint_dBall (S := univ) (fun a _ b _ ↦ dist_comm a b)
      (fun a _ b _ c _ ↦ dist_triangle a b c) (subset_univ Γ) h a.property b.property
      (Subtype.coe_injective.ne hab)
    simpa only [Function.onFun, dBall_dist, inter_univ] using this
  calc ∑' a : Γ, f (dist z a) * μ (ball (a : X) (δ / 2))
      ≤ ∑' a : Γ, ∫⁻ w in ball (a : X) (δ / 2), f (dist z w - δ / 2) ∂μ := by
        refine tsum_le_tsum fun a ↦ ?_
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ hf ?_
        have := dist_triangle z a w
        rw [mem_ball'] at hw
        linarith
    _ = ∫⁻ w in ⋃ a : Γ, ball (a : X) (δ / 2), f (dist z w - δ / 2) ∂μ :=
        (lintegral_iUnion (fun _ ↦ measurableSet_ball) hd _).symm
    _ ≤ ∫⁻ w, f (dist z w - δ / 2) ∂μ := setLIntegral_le_lintegral _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Γ : Set E}

/-- In a normed space of dimension `n`, the sums `∑_{a ∈ Γ} (1 + dist z a)^(-s)`, `s > n`, over a
separated set `Γ` are bounded uniformly in `z`. -/
theorem IsSeparatedFor.exists_tsum_one_add_dist_rpow_le (h : IsSeparatedFor dist Γ) {s : ℝ}
    (hs : (finrank ℝ E : ℝ) < s) :
    ∃ C : ℝ≥0, ∀ z : E, ∑' a : Γ, ENNReal.ofReal ((1 + dist z a) ^ (-s)) ≤ C := by
  borelize E
  have : Countable Γ := h.countable.to_subtype
  obtain ⟨δ₀, hδ₀, h₀⟩ := h
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have h : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b :=
    fun a ha b hb hab ↦ (min_le_left _ _).trans (h₀ a ha b hb hab)
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  set μ : Measure E := Measure.addHaar
  set f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 + max t 0) ^ (-s))
  have hf : Antitone f := fun a b hab ↦ ENNReal.ofReal_le_ofReal <|
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.2 hs0)
  set I : ℝ≥0∞ := ∫⁻ w : E, ENNReal.ofReal ((1 + ‖w‖) ^ (-s)) ∂μ
  have hI : I ≠ ∞ := (finite_integral_one_add_norm hs).ne
  set J : ℝ≥0∞ := ENNReal.ofReal (2 ^ s) * I
  set V := μ (ball (0 : E) (δ / 2))
  have hV : V ≠ 0 := (measure_ball_pos μ 0 (half_pos hδ)).ne'
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  have hJ : J / V ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hV
  refine ⟨(J / V).toNNReal, fun z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hJ, ENNReal.le_div_iff_mul_le (Or.inl hV) (Or.inl hVtop),
    ← ENNReal.tsum_mul_right]
  have h1 := tsum_mul_measure_ball_le_lintegral μ h hf z
  have h2 : ∀ a : Γ, ENNReal.ofReal ((1 + dist z a) ^ (-s)) * V =
      f (dist z a) * μ (ball (a : E) (δ / 2)) := fun a ↦ by
    simp only [f, V, max_eq_left dist_nonneg, Measure.addHaar_ball_center μ (a : E)]
  rw [tsum_congr h2]
  refine h1.trans ?_
  have h3 : ∀ w : E, f (dist z w - δ / 2) ≤
      ENNReal.ofReal (2 ^ s) * ENNReal.ofReal ((1 + ‖z - w‖) ^ (-s)) := fun w ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (1 + ‖z - w‖) / 2 ≤ 1 + max (dist z w - δ / 2) 0 := by
      have := le_max_left (dist z w - δ / 2) 0
      rw [← dist_eq_norm]
      linarith [dist_nonneg (x := z) (y := w)]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.2 hs0)).trans_eq ?_
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  refine (lintegral_mono h3).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_left_eq_self (fun w : E ↦ ENNReal.ofReal ((1 + ‖w‖) ^ (-s))) z]

/-- The sums `∑_{a ∈ Γ} exp (-ε dist z a)`, `ε > 0`, over a separated set `Γ` of a
finite-dimensional normed space are bounded uniformly in `z`. -/
theorem IsSeparatedFor.exists_tsum_exp_neg_dist_le (h : IsSeparatedFor dist Γ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ z : E, ∑' a : Γ, ENNReal.ofReal (Real.exp (-ε * dist z a)) ≤ C := by
  set n : ℕ := finrank ℝ E + 1
  obtain ⟨C, hC⟩ := h.exists_tsum_one_add_dist_rpow_le (s := n) (by simp [n])
  set A : ℝ := n.factorial * Real.exp ε / ε ^ n
  refine ⟨A.toNNReal * C, fun z ↦ ?_⟩
  have hpt : ∀ a : Γ, ENNReal.ofReal (Real.exp (-ε * dist z a)) ≤
      ENNReal.ofReal A * ENNReal.ofReal ((1 + dist z a) ^ (-(n : ℝ))) := fun a ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set t := dist z (a : E)
    have : 0 ≤ t := dist_nonneg
    have h1 := Real.pow_div_factorial_le_exp (ε * (1 + t)) (by positivity) n
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h1
    have h2 : (1 + t) ^ n ≤ Real.exp (ε * t) * A := by
      rw [show Real.exp (ε * t) * A = Real.exp ε * Real.exp (ε * t) * n.factorial / ε ^ n by
        simp only [A]; ring, le_div_iff₀ (by positivity)]
      linarith
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h2
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.coe_mul]
  exact mul_le_mul_right (hC z) _

end Decay

/-! ## Relative denseness -/

/-- `E` is *relatively dense* for `μ`: there are `R, η > 0` with `η ≤ μ (E ∩ ball z R)` for all
`z`. -/
def IsRelativelyDense [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (E : Set X) :
    Prop :=
  ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ z, ENNReal.ofReal η ≤ μ (E ∩ ball z R)

/-- `E` is *relatively dense* for `μ` and the distance `d` at the centres of `S`: there are
`R, η > 0` with `η ≤ μ (E ∩ dBall d z R)` for all `z ∈ S`. -/
def IsRelativelyDenseFor [MeasurableSpace X] (d : X → X → ℝ) (S : Set X) (μ : Measure X)
    (E : Set X) : Prop :=
  ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ z ∈ S, ENNReal.ofReal η ≤ μ (E ∩ dBall d z R)

/-- Supersets of relatively dense sets are relatively dense, also for a larger measure and fewer
centres. -/
theorem IsRelativelyDenseFor.mono [MeasurableSpace X] {d : X → X → ℝ} {S T : Set X}
    {μ ν : Measure X} {E F : Set X} (h : IsRelativelyDenseFor d S μ E) (hS : T ⊆ S) (hE : E ⊆ F)
    (hμ : μ ≤ ν) : IsRelativelyDenseFor d T ν F := by
  obtain ⟨R, η, hR, hη, h⟩ := h
  exact ⟨R, η, hR, hη, fun z hz ↦
    (h z (hS hz)).trans ((measure_mono (inter_subset_inter_left _ hE)).trans (hμ _))⟩

/-- `IsRelativelyDense` is relative denseness for `dist` at all centres. -/
theorem isRelativelyDense_iff_isRelativelyDenseFor [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (E : Set X) :
    IsRelativelyDense μ E ↔ IsRelativelyDenseFor dist univ μ E := by
  simp only [IsRelativelyDense, IsRelativelyDenseFor, dBall_dist, mem_univ, forall_const]

section RelativelyDense

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- Supersets of relatively dense sets are relatively dense, also for a larger measure. -/
theorem IsRelativelyDense.mono {μ ν : Measure X} {E F : Set X} (h : IsRelativelyDense μ E)
    (hE : E ⊆ F) (hμ : μ ≤ ν) : IsRelativelyDense ν F := by
  obtain ⟨R, η, hR, hη, h⟩ := h
  exact ⟨R, η, hR, hη, fun z ↦
    (h z).trans ((measure_mono (inter_subset_inter_left _ hE)).trans (hμ _))⟩

/-- For the counting measure, relative denseness means that every ball of a fixed radius contains a
point of the set. -/
theorem isRelativelyDense_count_iff [MeasurableSingletonClass X] {E : Set X} :
    IsRelativelyDense Measure.count E ↔ ∃ R > 0, ∀ z, (E ∩ ball z R).Nonempty := by
  constructor
  · rintro ⟨R, η, hR, hη, h⟩
    refine ⟨R, hR, fun z ↦ ne_empty_iff_nonempty.1 fun h0 ↦ ?_⟩
    have := h z
    rw [h0, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact hη.not_ge this
  · rintro ⟨R, hR, h⟩
    refine ⟨R, 1, hR, one_pos, fun z ↦ ?_⟩
    obtain ⟨x, hx⟩ := h z
    rw [ENNReal.ofReal_one, ← Measure.count_singleton x]
    exact measure_mono (singleton_subset_iff.2 hx)

end RelativelyDense

end AnalysisToolkit
