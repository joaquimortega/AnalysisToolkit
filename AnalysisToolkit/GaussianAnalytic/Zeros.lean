/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import AnalysisToolkit.GaussianAnalytic.Law
import AnalysisToolkit.Complex.LogModulus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The zeros of an entire function and of a Gaussian analytic function

`zeroMeasure f` is the counting measure of the zeros of `f`, with multiplicity.  For an entire `f`
it is a point measure in the sense of Tau Ceti, and `∫ ψ dn = (2π)⁻¹ ∫ Δψ log ‖f‖` (the
Poincaré–Lelong formula in one variable).  With these, the smooth linear statistics of the zeros of
a Gaussian analytic function, and the number of its zeros in a bounded open set, are random
variables.

## Main definitions

* `AnalysisToolkit.zeroMeasure f`, `AnalysisToolkit.zeroPointMeasure hf`.

## Main results

* `AnalysisToolkit.integral_zeroMeasure`: the Poincaré–Lelong formula.
* `AnalysisToolkit.ae_integral_zeroMeasure_gaf`: the linear statistics in terms of the normalized
  function.
* `AnalysisToolkit.aemeasurable_integral_zeroMeasure`, `AnalysisToolkit.aemeasurable_zeroMeasure`.

## Implementation notes

The formula `Δ log ‖f‖ = 2π ∑ δ_a` is `AnalysisToolkit.isWeakLogModulus_log_norm`.  The zero
function has order `⊤` everywhere, hence `zeroMeasure 0 = 0`; statements that also hold for it do
not assume `f ≠ 0`.

**Provenance.** MR3254523, `RandomZeros/GAF/Zeros.lean` and `RandomZeros/Defs.lean` (same author,
Apache-2.0).  The point measure is new; the hypotheses `f ≠ 0` and `0 < K(z, z)` are removed where
they are not needed.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

@[expose] public noncomputable section

namespace AnalysisToolkit

/-- The counting measure of the zeros of `f`, with multiplicity: the mass of a point is the order of
`f` there, `analyticOrderNatAt f z`.  This is `0` at a point where `f` is not analytic or vanishes
identically nearby, so `zeroMeasure 0 = 0`. -/
def zeroMeasure (f : ℂ → ℂ) : Measure ℂ :=
  Measure.sum fun z : ℂ ↦ (analyticOrderNatAt f z : ℝ≥0∞) • Measure.dirac z

end AnalysisToolkit

end

public section

namespace AnalysisToolkit

variable {f : ℂ → ℂ}

/-- The zero function has no zeros counted by `zeroMeasure`. -/
@[simp]
theorem zeroMeasure_zero : zeroMeasure 0 = 0 := by
  have h (z : ℂ) : analyticOrderNatAt (0 : ℂ → ℂ) z = 0 := by
    have : analyticOrderAt (0 : ℂ → ℂ) z = ⊤ :=
      analyticOrderAt_eq_top.2 (Eventually.of_forall fun _ ↦ rfl)
    rw [analyticOrderNatAt, this, ENat.toNat_top]
  simp [zeroMeasure, h]

/-- The zeros of a nonzero entire function in a compact set are finitely many. -/
private theorem finite_zeros_inter (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : (K ∩ {z | f z = 0}).Finite := by
  have hfa : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have h := (hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    fun h ↦ hf0 (funext fun z ↦ h (mem_univ z))
  refine (hK.finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ K) h)).subset fun z hz ↦ ⟨hz.1, fun hne ↦ hne hz.2⟩

/-- The order of a nonzero entire function at a point is finite. -/
private theorem analyticOrderAt_ne_top_of_ne_zero (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have hfa : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf.analyticAt w
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hf0
  exact hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ w) (mem_univ z)
    (by rw [(hf.analyticAt w).analyticOrderAt_eq_zero.2 hw]; exact ENat.zero_ne_top)

/-- A nonzero entire function has order zero exactly at the points where it does not vanish. -/
private theorem analyticOrderNatAt_eq_zero_iff_ne (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (z : ℂ) : analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
  rw [← (hf.analyticAt z).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_ne_zero hf hf0 z), Nat.cast_eq_zero]

/-- The counting measure of the zeros, evaluated on a measurable subset of a compact set. -/
private theorem zeroMeasure_eq_sum (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K S : Set ℂ}
    (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K) :
    zeroMeasure f S = ∑ z ∈ (finite_zeros_inter hf hf0 hK).toFinset,
      (analyticOrderNatAt f z : ℝ≥0∞) * S.indicator 1 z := by
  rw [zeroMeasure, Measure.sum_apply _ hS]
  simp only [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  refine tsum_eq_sum fun z hz ↦ ?_
  by_cases hzS : z ∈ S
  · have hfz : f z ≠ 0 := fun h ↦ hz ((Set.Finite.mem_toFinset _).2 ⟨hSK hzS, h⟩)
    rw [(analyticOrderNatAt_eq_zero_iff_ne hf hf0 z).2 hfz, Nat.cast_zero, zero_mul]
  · rw [indicator_of_notMem hzS, mul_zero]

/-- The integral against the counting measure of a function supported in a compact set. -/
private theorem integral_zeroMeasure_eq_sum (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) {ψ : ℂ → ℝ} (hψ : ∀ z ∉ K, ψ z = 0) :
    ∫ z, ψ z ∂zeroMeasure f = ∑ z ∈ (finite_zeros_inter hf hf0 hK).toFinset,
      (analyticOrderNatAt f z : ℝ) * ψ z := by
  set Z := (finite_zeros_inter hf hf0 hK).toFinset
  have hrestr : (zeroMeasure f).restrict K =
      ∑ z ∈ Z, (analyticOrderNatAt f z : ℝ≥0∞) • Measure.dirac z := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, zeroMeasure_eq_sum hf hf0 hK (hS.inter hK.measurableSet)
      inter_subset_right, sum_apply]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzK : z ∈ K := ((Set.Finite.mem_toFinset _).1 hz).1
    rw [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    congr 1
    by_cases hzS : z ∈ S <;> simp [hzS, hzK]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ, hrestr, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun z _ ↦ by simp
  · exact fun z _ ↦ (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.natCast_ne_top _)

/-- A bounded set contains finitely many zeros of an entire function, counted with multiplicity. -/
theorem zeroMeasure_lt_top (hf : Differentiable ℂ f) {S : Set ℂ}
    (hS : Bornology.IsBounded S) : zeroMeasure f S < ∞ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  refine (measure_mono subset_closure).trans_lt ?_
  rw [zeroMeasure_eq_sum hf hf0 hS.isCompact_closure isClosed_closure.measurableSet Subset.rfl]
  refine ENNReal.sum_lt_top.2 fun z _ ↦ ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_
  exact (indicator_le_self _ _ z).trans_lt ENNReal.one_lt_top

/-- For a measurable set `U`, a nonzero entire function has no zeros in `U` if and only if its
counting measure vanishes on `U`. -/
theorem zeroMeasure_eq_zero_iff (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {U : Set ℂ}
    (hU : MeasurableSet U) : zeroMeasure f U = 0 ↔ ∀ z ∈ U, f z ≠ 0 := by
  rw [zeroMeasure, Measure.sum_apply _ hU, tsum_eq_zero_iff]
  refine forall_congr' fun z ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hU, smul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
    analyticOrderNatAt_eq_zero_iff_ne hf hf0]
  by_cases hz : z ∈ U <;> simp [hz]

/-- The counting measure of the zeros of an entire function is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_zeroMeasure (hf : Differentiable ℂ f) :
    IsFiniteMeasureOnCompacts (zeroMeasure f) :=
  ⟨fun _ hK ↦ zeroMeasure_lt_top hf hK.isBounded⟩

/-- The counting measure of the zeros is integer-valued. -/
theorem isIntegerValued_zeroMeasure (f : ℂ → ℂ) : (zeroMeasure f).IsIntegerValued :=
  Measure.IsIntegerValued.sum fun z ↦ by
    rw [Nat.cast_smul_eq_nsmul]
    exact (Measure.isIntegerValued_dirac z).nsmul _

/-- The zeros of an entire function, with multiplicity, as a point measure. -/
noncomputable def zeroPointMeasure (hf : Differentiable ℂ f) : TauCeti.PointMeasure ℂ :=
  have := isFiniteMeasureOnCompacts_zeroMeasure hf
  TauCeti.PointMeasure.mk (zeroMeasure f) (isIntegerValued_zeroMeasure f)

/-- The measure underlying `zeroPointMeasure` is `zeroMeasure`. -/
@[simp]
theorem toMeasure_zeroPointMeasure (hf : Differentiable ℂ f) :
    (zeroPointMeasure hf : Measure ℂ) = zeroMeasure f := by
  have := isFiniteMeasureOnCompacts_zeroMeasure hf
  exact TauCeti.PointMeasure.toMeasure_mk _ _

/-- `Δ log ‖f‖ = 2π ∑ δ_a`, from `isWeakLogModulus_log_norm`. -/
private theorem isWeakLogModulus_log_norm_entire (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    IsWeakLogModulus univ (fun z ↦ Real.log ‖f z‖) (analyticOrderNatAt f) := by
  exact isWeakLogModulus_log_norm isOpen_univ (fun z _ ↦ hf.analyticAt z) fun z _ ↦
    (Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_ne_zero hf hf0 z)).symm

/-- `log ‖f‖` is locally integrable for an entire function `f`. -/
theorem locallyIntegrable_log_norm (hf : Differentiable ℂ f) :
    LocallyIntegrable (fun z ↦ Real.log ‖f z‖) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have h : LocallyIntegrable (fun _ : ℂ ↦ (0 : ℝ)) := locallyIntegrable_const 0
    simpa using h
  exact locallyIntegrableOn_univ.1 (isWeakLogModulus_log_norm_entire hf hf0).locallyIntegrableOn

/-- **Poincaré–Lelong formula** in one variable: `Δ log ‖f‖ = 2π n` in the sense of distributions,
where `n` is the counting measure of the zeros of the entire function `f`. -/
theorem integral_zeroMeasure (hf : Differentiable ℂ f) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, ψ z ∂zeroMeasure f = (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖f z‖ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have h := (isWeakLogModulus_log_norm_entire hf hf0).integral_mul_laplacian ψ hψ hψc
    (subset_univ _)
  simp_rw [mul_comm (Δ ψ _)]
  rw [h, inv_mul_cancel_left₀ (by positivity),
    integral_zeroMeasure_eq_sum hf hf0 hψc fun z hz ↦ image_eq_zero_of_notMem_tsupport hz]
  refine (finsum_eq_sum_of_support_subset _ fun z hz ↦ ?_).symm
  have hz' : (analyticOrderNatAt f z : ℝ) ≠ 0 ∧ ψ z ≠ 0 := mul_ne_zero_iff.1 hz
  refine (Set.Finite.coe_toFinset _).symm ▸ ⟨subset_tsupport _ hz'.2, ?_⟩
  by_contra hfz
  exact hz'.1 (Nat.cast_eq_zero.2 ((analyticOrderNatAt_eq_zero_iff_ne hf hf0 z).2 hfz))

/-- The zeros of a nonzero entire function form a countable set. -/
theorem countable_setOf_eq_zero (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    {z | f z = 0}.Countable := by
  have h : {z | f z = 0} = ⋃ n : ℕ, closedBall (0 : ℂ) n ∩ {z | f z = 0} := by
    rw [← iUnion_inter, iUnion_closedBall_nat, univ_inter]
  rw [h]
  exact countable_iUnion fun n ↦ (finite_zeros_inter hf hf0 (isCompact_closedBall _ _)).countable

/-! ### Gaussian analytic functions -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- If `K(z, z) > 0` then almost surely the Gaussian analytic function does not vanish at `z`. -/
theorem ae_gaf_ne_zero (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {z : ℂ}
    (hz : 0 < (covKernel u z z).re) : ∀ᵐ ω ∂P, gaf u a ω z ≠ 0 := by
  have h := hasLaw_normGaf_apply hu ha hz
  have h0 := ae_ne_zero_properComplexGaussianScalar
  rw [← h.map_eq] at h0
  filter_upwards [ae_of_ae_map h.aemeasurable h0] with ω hω hg
  exact hω (by rw [normGaf, hg, zero_div])

/-- Almost surely `∑ aₙ uₙ` is a nonzero entire function. -/
private theorem ae_gaf_entire_ne_zero (hu : IsGAFSystem u) {z₀ : ℂ}
    (hz₀ : 0 < (covKernel u z₀ z₀).re) (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) ∧ gaf u a ω ≠ 0 := by
  filter_upwards [ae_differentiable_gaf hu ha, ae_gaf_ne_zero hu ha hz₀] with ω h1 h2
  exact ⟨h1, fun h ↦ h2 (by rw [h, Pi.zero_apply])⟩

/-- The linear statistics in terms of the normalized function `f̂`. -/
theorem ae_integral_zeroMeasure_gaf (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, ∫ z, ψ z ∂zeroMeasure (gaf u a ω) =
      (2 * Real.pi)⁻¹ * (∫ z, Δ ψ z * Real.log ‖normGaf u a ω z‖) +
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  filter_upwards [ae_gaf_entire_ne_zero hu (hK 0) ha] with ω ⟨hd, h0⟩
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔ : Continuous (Δ ψ) := hψ2.continuous_laplacian
  have hK1 : Continuous fun z ↦ Real.log (covKernel u z z).re :=
    Continuous.log (continuous_re.comp
      (hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id))) fun z ↦ (hK z).ne'
  have hi1 : Integrable fun z ↦ Δ ψ z * Real.log ‖gaf u a ω z‖ := by
    have h := (locallyIntegrable_log_norm hd).integrable_smul_left_of_hasCompactSupport hΔ
      hψc.laplacian
    exact h
  have hi2 : Integrable fun z ↦ Δ ψ z * Real.log (covKernel u z z).re :=
    (hΔ.mul hK1).integrable_of_hasCompactSupport hψc.laplacian.mul_right
  have hae : (fun z ↦ Δ ψ z * Real.log ‖normGaf u a ω z‖) =ᵐ[volume] fun z ↦
      Δ ψ z * Real.log ‖gaf u a ω z‖ - 2⁻¹ * (Δ ψ z * Real.log (covKernel u z z).re) := by
    filter_upwards [(countable_setOf_eq_zero hd h0).ae_notMem volume] with z hz
    have hs : 0 < √(covKernel u z z).re := Real.sqrt_pos.2 (hK z)
    rw [normGaf, norm_div, norm_real, Real.norm_of_nonneg hs.le,
      Real.log_div (norm_ne_zero_iff.2 hz) hs.ne', Real.log_sqrt (hK z).le]
    ring
  rw [integral_zeroMeasure hd hψ hψc, integral_congr_ae hae,
    integral_sub hi1 (hi2.const_mul _), integral_const_mul,
    show (4 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ * 2⁻¹ by rw [← mul_inv]; ring_nf]
  ring

/-- The smooth linear statistics of the zeros are random variables. -/
theorem aemeasurable_integral_zeroMeasure (hu : IsGAFSystem u) (ha : IsGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    AEMeasurable (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P := by
  obtain ⟨F, hF, hFae⟩ := exists_measurable_gaf hu ha
  have hΔ : Continuous (Δ ψ) := (hψ.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have hm : StronglyMeasurable
      (Function.uncurry fun ω z ↦ Δ ψ z * Real.log ‖F ω z‖) :=
    ((hΔ.measurable.comp measurable_snd).mul hF.norm.log).stronglyMeasurable
  refine ⟨fun ω ↦ (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖F ω z‖,
    (hm.integral_prod_right (ν := volume)).measurable.const_mul _, ?_⟩
  filter_upwards [ae_differentiable_gaf hu ha, hFae] with ω hd hω
  rw [integral_zeroMeasure hd hψ hψc]
  simp_rw [hω]

/-- The number of zeros in a bounded open set is a random variable. -/
theorem aemeasurable_zeroMeasure (hu : IsGAFSystem u) (ha : IsGaussianSeq a P)
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    AEMeasurable (fun ω ↦ zeroMeasure (gaf u a ω) U) P := by
  obtain ⟨φ, hsupp, hφ, hrange⟩ := hU.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  set ψ : ℕ → ℂ → ℝ := fun k z ↦ Real.smoothTransition (k * φ z) with hψ
  have hψd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := fun k ↦
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hφ)
  have hψ0 : ∀ k, ∀ z ∉ U, ψ k z = 0 := fun k z hz ↦ by
    have : φ z = 0 := by rwa [← hsupp, Function.notMem_support] at hz
    simp [hψ, this]
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k ↦
    HasCompactSupport.intro hUb.isCompact_closure fun z hz ↦
      hψ0 k z fun h ↦ hz (subset_closure h)
  have hlim : ∀ z, Tendsto (fun k ↦ ψ k z) atTop (𝓝 (U.indicator 1 z)) := by
    intro z
    by_cases hz : z ∈ U
    · have hpos : 0 < φ z := (hrange (mem_range_self z)).1.lt_of_ne'
        (by rwa [← hsupp] at hz)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
        with k hk
      rw [indicator_of_mem hz, Pi.one_apply]
      exact (Real.smoothTransition.one_of_one_le hk).symm
    · simp [hψ0 _ z hz, hz]
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun k ω ↦ ENNReal.ofReal (∫ z, ψ k z ∂zeroMeasure (gaf u a ω)))
    (fun k ↦ (aemeasurable_integral_zeroMeasure hu ha (hψd k) (hψc k)).ennreal_ofReal) ?_
  filter_upwards [ae_differentiable_gaf hu ha] with ω hd
  rcases eq_or_ne (gaf u a ω) 0 with h0 | h0
  · simp [h0]
  rw [zeroMeasure_eq_sum hd h0 hUb.isCompact_closure hU.measurableSet subset_closure]
  have h : ∀ k, ENNReal.ofReal (∫ z, ψ k z ∂zeroMeasure (gaf u a ω)) =
      ∑ z ∈ (finite_zeros_inter hd h0 hUb.isCompact_closure).toFinset,
        (analyticOrderNatAt (gaf u a ω) z : ℝ≥0∞) * ENNReal.ofReal (ψ k z) := fun k ↦ by
    rw [integral_zeroMeasure_eq_sum hd h0 hUb.isCompact_closure
      fun z hz ↦ hψ0 k z fun h ↦ hz (subset_closure h),
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _)]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [h]
  refine tendsto_finsetSum _ fun z _ ↦ ENNReal.Tendsto.const_mul ?_
    (Or.inr (ENNReal.natCast_ne_top _))
  have he : U.indicator (1 : ℂ → ℝ≥0∞) z = ENNReal.ofReal (U.indicator 1 z) := by
    by_cases hz : z ∈ U <;> simp [hz]
  rw [he]
  exact ENNReal.tendsto_ofReal (hlim z)

end Random

end AnalysisToolkit
