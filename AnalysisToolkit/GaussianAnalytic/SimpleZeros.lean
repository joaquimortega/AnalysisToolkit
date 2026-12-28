/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.GaussianAnalytic.Law
public import AnalysisToolkit.GaussianAnalytic.Zeros

/-!
# The zeros of a Gaussian analytic function are simple

Almost surely the derivative of `∑ aₙ uₙ` does not vanish at any zero `z` with `K(z, z) > 0`
(`AnalysisToolkit.ae_deriv_gaf_ne_zero`), so these zeros have mass one in the counting measure of
the zeros (`AnalysisToolkit.ae_zeroMeasure_gaf_singleton_le_one`).

## Implementation notes

One coefficient `aₙ` is separated from the others, which are independent of it: for fixed values of
the others only countably many values of `aₙ` give a double zero outside the zeros of `uₙ`.  The
measurable set that contains the bad pairs is described by values on a countable dense subset, so no
infimum over a compact set has to be measurable.

**Provenance.** MR3254523, `RandomZeros/GAF/Zeros.lean` (same author, Apache-2.0).  The assumption
that `K` is positive everywhere became a condition on the zero.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate

public section

namespace AnalysisToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- For entire `g` and `v`, the numbers `y` for which `g + y v` has a double zero outside the
zeros of `v` form a countable set. -/
private theorem countable_setOf_double_zero {g v : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hv : Differentiable ℂ v) :
    {y : ℂ | ∃ z, v z ≠ 0 ∧ g z + y * v z = 0 ∧ deriv g z + y * deriv v z = 0}.Countable := by
  set W : ℂ → ℂ := fun z ↦ deriv g z * v z - g z * deriv v z with hW
  have hderiv : ∀ {h : ℂ → ℂ}, Differentiable ℂ h → Differentiable ℂ (deriv h) := fun hh z ↦
    ((hh.analyticAt z).deriv).differentiableAt
  have hWd : Differentiable ℂ W := ((hderiv hg).mul hv).sub (hg.mul (hderiv hv))
  have hsol : ∀ y z, v z ≠ 0 → g z + y * v z = 0 → deriv g z + y * deriv v z = 0 →
      y = -g z / v z ∧ W z = 0 := by
    intro y z hz h1 h2
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hz]
      linear_combination h1
    · simp only [hW]
      linear_combination v z * h2 - deriv v z * h1
  by_cases hW0 : W = 0
  · by_cases hv0 : ∃ z₁, v z₁ ≠ 0
    · obtain ⟨z₁, hz₁⟩ := hv0
      set c := g z₁ / v z₁
      obtain ⟨r, hr, hrv⟩ := Metric.eventually_nhds_iff_ball.1
        (hv.continuous.continuousAt.eventually_ne hz₁)
      have hq : ∀ z ∈ ball z₁ r, g z / v z = c := fun z hz ↦ by
        refine isOpen_ball.is_const_of_deriv_eq_zero (f := fun z ↦ g z / v z)
          (convex_ball z₁ r).isPreconnected
          (fun w hw ↦ ((hg w).div (hv w) (hrv w hw)).differentiableWithinAt)
          (fun w hw ↦ ?_) hz (mem_ball_self hr)
        rw [deriv_fun_div (hg w) (hv w) (hrv w hw)]
        have : W w = 0 := by rw [hW0, Pi.zero_apply]
        simp only [hW] at this
        rw [this, zero_div, Pi.zero_apply]
      have hall : EqOn (fun z ↦ g z - c * v z) 0 univ := by
        refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun w _ ↦ (hg.sub (hv.const_mul c)).analyticAt w) isPreconnected_univ (mem_univ z₁) ?_
        filter_upwards [ball_mem_nhds z₁ hr] with z hz
        rw [Pi.zero_apply, sub_eq_zero, ← hq z hz, div_mul_cancel₀ _ (hrv z hz)]
      refine (countable_singleton (-c)).mono fun y ⟨z, hz, h1, h2⟩ ↦ ?_
      have hgz : g z = c * v z := sub_eq_zero.1 (hall (mem_univ z))
      rw [mem_singleton_iff, (hsol y z hz h1 h2).1, hgz, neg_div, mul_div_cancel_right₀ _ hz]
    · refine countable_empty.mono fun y ⟨z, hz, _⟩ ↦ hv0 ⟨z, hz⟩
  · refine ((hWd.countable_setOf_eq_zero hW0).image fun z ↦ -g z / v z).mono
      fun y ⟨z, hz, h1, h2⟩ ↦ ?_
    obtain ⟨hy, hWz⟩ := hsol y z hz h1 h2
    exact ⟨z, hWz, hy.symm⟩

/-- Replacing the `n`-th variable of an independent sequence by zero gives a random sequence
which is independent of the `n`-th variable. -/
private theorem indepFun_update_zero (hm : ∀ n, Measurable (a n)) (hind : iIndepFun a P)
    (n : ℕ) : IndepFun (fun ω ↦ Function.update (fun m ↦ a m ω) n 0) (a n) P := by
  have h := indep_iSup_of_disjoint (m := fun m ↦ MeasurableSpace.comap (a m) inferInstance)
    (fun m ↦ (hm m).comap_le) hind (S := {n}ᶜ) (T := {n}) disjoint_compl_left
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_)
    (le_iSup₂_of_le n rfl le_rfl)
  refine Measurable.comap_le (@Measurable.of_eval _ _ _ (_) _ _ fun m ↦ ?_)
  by_cases hmn : m = n
  · subst hmn
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne hmn]
    exact Measurable.of_comap_le (le_iSup₂_of_le m hmn le_rfl)

/-- The sum of the series `∑ xₘ uₘ(z)`: `gaf` with the coordinates as coefficients. -/
private noncomputable abbrev seriesSum (u : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  gaf u (fun m (y : ℕ → ℂ) ↦ y m) x z

/-- The sum of a series is a measurable function of its coefficients. -/
private theorem measurable_seriesSum (u : ℕ → ℂ → ℂ) (z : ℂ) :
    Measurable fun x ↦ seriesSum u x z :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun N (x : ℕ → ℂ) ↦ ∑ m ∈ Finset.range N, x m * u m z) fun _ ↦
      (Finset.measurable_sum _ fun m _ ↦
        (measurable_pi_apply m).mul_const _).stronglyMeasurable).measurable

/-- Almost surely the series without its `n`-th term is an entire function, which can be
differentiated term by term, and `f = (series without the `n`-th term) + aₙ uₙ`. -/
private theorem ae_gaf_eq_seriesSum_update (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ x, x = Function.update (fun m ↦ a m ω) n 0 →
      Differentiable ℂ (seriesSum u x) ∧
      (∀ z, seriesSum (fun m ↦ deriv (u m)) x z = deriv (seriesSum u x) z) ∧
      gaf u a ω = fun z ↦ seriesSum u x z + a n ω * u n z := by
  filter_upwards [ae_tendstoLocallyUniformly_gaf hu ha] with ω hω x hx
  set S : ℕ → ℂ → ℂ := fun N z ↦ ∑ m ∈ Finset.range N, x m * u m z with hS
  have hsum : ∀ N, n < N → ∀ z, S N z =
      (∑ m ∈ Finset.range N, a m ω * u m z) - a n ω * u n z := by
    intro N hN z
    have hn : n ∈ Finset.range N := Finset.mem_range.2 hN
    simp only [hS, hx]
    rw [← Finset.sum_erase_add _ _ hn, ← Finset.sum_erase_add _ (fun m ↦ a m ω * u m z) hn,
      Function.update_self, zero_mul, add_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  set g : ℂ → ℂ := fun z ↦ gaf u a ω z - a n ω * u n z with hg
  have hconv : TendstoLocallyUniformlyOn S g atTop univ := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun K _ hKc ↦ ?_
    have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1
      (tendstoLocallyUniformlyOn_univ.2 hω) K (subset_univ _) hKc
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε, eventually_gt_atTop n] with N hN hnN z hz
    rw [hsum N hnN, hg, dist_sub_right]
    exact hN z hz
  have hGg : seriesSum u x = g := funext fun z ↦ (hconv.tendsto_at (mem_univ z)).limUnder_eq
  have hSd : ∀ N, Differentiable ℂ (S N) := fun N ↦
    Differentiable.fun_sum fun m _ ↦ (hu.differentiable m).const_mul _
  have hgd : DifferentiableOn ℂ g univ :=
    hconv.differentiableOn (.of_forall fun N ↦ (hSd N).differentiableOn) isOpen_univ
  refine ⟨hGg ▸ differentiableOn_univ.1 hgd, fun z ↦ ?_,
    funext fun z ↦ by rw [hGg, hg, sub_add_cancel]⟩
  have hd := hconv.deriv (.of_forall fun N ↦ (hSd N).differentiableOn) isOpen_univ
  have he : ∀ N, deriv (S N) z = ∑ m ∈ Finset.range N, x m * deriv (u m) z := fun N ↦ by
    simp only [hS]
    rw [deriv_fun_sum fun m _ ↦ ((hu.differentiable m) z).const_mul _]
    exact Finset.sum_congr rfl fun m _ ↦ deriv_const_mul _ (hu.differentiable m z)
  rw [hGg]
  exact ((hd.tendsto_at (mem_univ z)).congr he).limUnder_eq

/-- A nonnegative continuous function has a zero in the compact set `K` if and only if it takes
arbitrarily small values on a dense subset `D` of `K`. -/
private theorem exists_eq_zero_iff_forall_exists_lt {K D : Set ℂ} (hK : IsCompact K) (hDK : D ⊆ K)
    (hKD : K ⊆ closure D) {Φ : ℂ → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ z, 0 ≤ Φ z) :
    (∃ z ∈ K, Φ z = 0) ↔ ∀ q : ℕ, ∃ w ∈ D, Φ w < 1 / ((q : ℝ) + 1) := by
  constructor
  · rintro ⟨z, hzK, hz⟩ q
    have hopen : IsOpen {w | Φ w < 1 / ((q : ℝ) + 1)} := isOpen_lt hΦ continuous_const
    obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 (hKD hzK) _ hopen
      (by rw [mem_ofPred_eq, hz]; exact Nat.one_div_pos_of_nat)
    exact ⟨w, hwD, hw⟩
  · intro hy
    obtain ⟨z₀, hz₀, -⟩ := hy 0
    obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨z₀, hDK hz₀⟩ hΦ.continuousOn
    refine ⟨z, hz, le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (hΦ0 z)⟩
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨w, hw, hwq⟩ := hy q
    rw [zero_add]
    exact (hmin (hDK hw)).trans_lt (hwq.trans hq)

/-- Let `Gₓ` be a family of functions, measurable in the parameter `x`, and `v` an entire
function.  There is a measurable set of pairs `(x, y)` whose section at every `x` with `Gₓ` entire
is the set of the `y` for which `Gₓ + y v` has a double zero outside the zeros of `v`. -/
private theorem exists_measurableSet_double_zero {α : Type*} [MeasurableSpace α]
    {G G' : α → ℂ → ℂ} (hGm : ∀ z, Measurable fun x ↦ G x z)
    (hG'm : ∀ z, Measurable fun x ↦ G' x z) {v : ℂ → ℂ} (hvd : Differentiable ℂ v) :
    ∃ E : Set (α × ℂ), MeasurableSet E ∧ ∀ x, Differentiable ℂ (G x) →
      (∀ z, G' x z = deriv (G x) z) → Prod.mk x ⁻¹' E =
        {y | ∃ z, v z ≠ 0 ∧ G x z + y * v z = 0 ∧ deriv (G x) z + y * deriv v z = 0} := by
  have hvd' : Differentiable ℂ (deriv v) := fun z ↦ ((hvd.analyticAt z).deriv).differentiableAt
  -- compact sets on which `v` does not vanish, with countable dense subsets
  set Kc : ℕ → ℕ → Set ℂ := fun j k ↦ closedBall 0 j ∩ {z | 1 / ((k : ℝ) + 1) ≤ ‖v z‖}
  have hKcc : ∀ j k, IsCompact (Kc j k) := fun j k ↦
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const hvd.continuous.norm)
  have hdense : ∀ j k, ∃ D ⊆ Kc j k, D.Countable ∧ Kc j k ⊆ closure D := fun j k ↦
    (hKcc j k).isSeparable.exists_countable_dense_subset
  choose D hDK hDc hKD using hdense
  set Φ : α × ℂ → ℂ → ℝ := fun p z ↦
    ‖G p.1 z + p.2 * v z‖ + ‖G' p.1 z + p.2 * deriv v z‖ with hΦ
  have hΦm : ∀ z, Measurable fun p ↦ Φ p z := fun z ↦
    ((((hGm z).comp measurable_fst).add (measurable_snd.mul_const _)).norm).add
      ((((hG'm z).comp measurable_fst).add (measurable_snd.mul_const _)).norm)
  refine ⟨⋃ (j : ℕ) (k : ℕ), ⋂ q : ℕ, ⋃ z ∈ D j k, {p | Φ p z < 1 / ((q : ℝ) + 1)},
    .iUnion fun j ↦ .iUnion fun k ↦ .iInter fun q ↦ .biUnion (hDc j k) fun z _ ↦
      measurableSet_lt (hΦm z) measurable_const, fun x hGd hG'e ↦ ?_⟩
  have hcont : ∀ y, Continuous (Φ (x, y)) := fun y ↦ by
    simp only [hΦ, hG'e]
    have : Differentiable ℂ (deriv (G x)) := fun z ↦ ((hGd.analyticAt z).deriv).differentiableAt
    exact ((hGd.continuous.add (continuous_const.mul hvd.continuous)).norm).add
      ((this.continuous.add (continuous_const.mul hvd'.continuous)).norm)
  have hΦ0 : ∀ y z, Φ (x, y) z = 0 ↔
      G x z + y * v z = 0 ∧ deriv (G x) z + y * deriv v z = 0 := fun y z ↦ by
    simp only [hΦ, hG'e]
    rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero, norm_eq_zero]
  ext y
  simp only [preimage_iUnion, preimage_iInter, mem_iUnion, mem_iInter, mem_preimage,
    mem_ofPred_eq, exists_prop]
  have key (j k : ℕ) := exists_eq_zero_iff_forall_exists_lt (hKcc j k) (hDK j k) (hKD j k)
    (hcont y) fun z ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  simp only [← key]
  constructor
  · rintro ⟨j, k, z, hz, h0⟩
    exact ⟨z, norm_pos_iff.1 (lt_of_lt_of_le Nat.one_div_pos_of_nat hz.2), (hΦ0 y z).1 h0⟩
  · rintro ⟨z, hz, h0⟩
    obtain ⟨j, hj⟩ := exists_nat_ge ‖z‖
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hz)
    exact ⟨j, k, z, ⟨mem_closedBall_zero_iff.2 hj, hk.le⟩, (hΦ0 y z).2 h0⟩

/-- **The zeros of a Gaussian analytic function are simple**: almost surely the derivative does
not vanish at any zero `z` with `K(z, z) > 0`. -/
theorem ae_deriv_gaf_ne_zero (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P) :
    ∀ᵐ ω ∂P, ∀ z, 0 < (covKernel u z z).re → gaf u a ω z = 0 → deriv (gaf u a ω) z ≠ 0 := by
  have := ha.isProbabilityMeasure
  obtain ⟨a', hm, ha', hae⟩ := ha.exists_measurable
  have hgaf : ∀ᵐ ω ∂P, gaf u a ω = gaf u a' ω := by
    filter_upwards [hae] with ω hω
    funext z
    simp only [gaf, hω]
  -- it is enough to treat each `n` separately
  suffices h : ∀ n, ∀ᵐ ω ∂P, ∀ z, u n z ≠ 0 → gaf u a' ω z = 0 →
      deriv (gaf u a' ω) z ≠ 0 by
    filter_upwards [hgaf, ae_all_iff.2 h] with ω hω h z hK hz
    rw [hω] at hz ⊢
    obtain ⟨n, hn⟩ : ∃ n, u n z ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [covKernel, hc] at hK
    exact h n z hn hz
  intro n
  have hvd : Differentiable ℂ (u n) := hu.differentiable n
  -- the other coefficients
  set X : Ω → ℕ → ℂ := fun ω ↦ Function.update (fun m ↦ a' m ω) n 0 with hX
  have hXm : Measurable X := Measurable.of_eval fun m ↦ by
    by_cases hmn : m = n
    · subst hmn
      simp only [hX, Function.update_self]
      exact measurable_const
    · simp only [hX, Function.update_of_ne hmn]
      exact hm m
  have hind : IndepFun X (a' n) P := indepFun_update_zero hm ha'.iIndepFun n
  obtain ⟨E, hEm, hE⟩ := exists_measurableSet_double_zero (measurable_seriesSum u)
    (measurable_seriesSum fun m ↦ deriv (u m)) hvd
  have hgood : ∀ᵐ ω ∂P, Differentiable ℂ (seriesSum u (X ω)) ∧
      (∀ z, seriesSum (fun m ↦ deriv (u m)) (X ω) z = deriv (seriesSum u (X ω)) z) ∧
      gaf u a' ω = fun z ↦ seriesSum u (X ω) z + a' n ω * u n z :=
    (ae_gaf_eq_seriesSum_update hu ha' n).mono fun ω h ↦ h (X ω) rfl
  -- the sections of `E` are countable
  have hnull : ∀ᵐ ω ∂P, properComplexGaussianScalar (Prod.mk (X ω) ⁻¹' E) = 0 := by
    filter_upwards [hgood] with ω ⟨hGd, hG'e, _⟩
    rw [hE _ hGd hG'e]
    exact properComplexGaussianScalar_absolutelyContinuous
      ((countable_setOf_double_zero hGd hvd).measure_zero _)
  have hlaw : P.map (a' n) = properComplexGaussianScalar := by
    exact (ha'.hasLaw n).map_eq
  have hzero : P ((fun ω ↦ (X ω, a' n ω)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (hXm.prodMk (hm n)) hEm,
      (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable (hm n).aemeasurable).1 hind,
      hlaw, Measure.prod_apply hEm, lintegral_map (measurable_measure_prodMk_left hEm) hXm]
    exact (lintegral_congr_ae hnull).trans lintegral_zero
  filter_upwards [hgood, compl_mem_ae_iff.2 hzero] with ω ⟨hGd, hG'e, hdec⟩ hω z hz h0 h1
  -- a double zero would give a point of `E`
  refine hω (?_ : a' n ω ∈ Prod.mk (X ω) ⁻¹' E)
  rw [hE _ hGd hG'e]
  refine ⟨z, hz, by rw [← h0, hdec], ?_⟩
  rw [← h1, hdec, deriv_fun_add (hGd z) ((hvd z).const_mul _), deriv_const_mul _ (hvd z)]

/-- **The zeros of a Gaussian analytic function are simple**, in terms of the counting measure:
almost surely every `z` with `K(z, z) > 0` has mass at most one.  If `K(z, z) > 0` everywhere,
this says that the point measure is simple (`TauCeti.PointMeasure.IsSimple`). -/
theorem ae_zeroMeasure_gaf_singleton_le_one (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) :
    ∀ᵐ ω ∂P, ∀ z, 0 < (covKernel u z z).re → zeroMeasure (gaf u a ω) {z} ≤ 1 := by
  filter_upwards [ae_deriv_gaf_ne_zero hu ha, ae_differentiable_gaf hu ha] with ω h hd z hK
  have : analyticOrderNatAt (gaf u a ω) z ≤ 1 := by
    by_cases h0 : gaf u a ω z = 0
    · have h1 := h z hK h0
      have h2 := (hd.analyticAt z).analyticOrderAt_deriv_add_one
      rw [((hd.analyticAt z).deriv.analyticOrderAt_eq_zero).2 h1] at h2
      simp only [h0, sub_zero, zero_add] at h2
      rw [analyticOrderNatAt, ← h2]
      rfl
    · rw [analyticOrderNatAt, (hd.analyticAt z).analyticOrderAt_eq_zero.2 h0]
      simp
  rw [zeroMeasure_singleton]
  exact_mod_cast this

end AnalysisToolkit
