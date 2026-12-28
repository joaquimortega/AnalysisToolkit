/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import all AnalysisToolkit.Complex.LogModulus
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The zeros of a holomorphic function as a measure

`zeroMeasure f` is the counting measure of the zeros of `f`, with multiplicity.  For an entire `f`
it is a point measure in the sense of Tau Ceti, and `∫ ψ dn = (2π)⁻¹ ∫ Δψ log ‖f‖` (the
Poincaré–Lelong formula in one variable), also for functions holomorphic on an open set.

## Main definitions

* `AnalysisToolkit.zeroMeasure f`, `AnalysisToolkit.zeroPointMeasure hf`.

## Main results

* `AnalysisToolkit.integral_zeroMeasure_of_isOpen`, `AnalysisToolkit.integral_zeroMeasure`: the
  Poincaré–Lelong formula.
* `Differentiable.locallyIntegrable_log_norm`, `Differentiable.countable_setOf_eq_zero`.

## Implementation notes

The formula `Δ log ‖f‖ = 2π ∑ δ_a` is `AnalysisToolkit.isWeakLogModulus_log_norm`, which asks for
smooth test functions.  For test functions of class `C²` it is proved here from the same local
decomposition of `log ‖f‖`, a private lemma of `AnalysisToolkit.Complex.LogModulus` (read with
`import all`).  The zero function has order `⊤` everywhere, hence `zeroMeasure 0 = 0`; statements
that also hold for it do not assume `f ≠ 0`.

**Provenance.** MR3254523, `RandomZeros/GAF/Zeros.lean` and `RandomZeros/Defs.lean` (same author,
Apache-2.0).  The point measure is new; the hypothesis `f ≠ 0` is removed where it is not needed,
and the formula is extended to open sets and to test functions of class `C²`.
-/

open MeasureTheory Metric Set Complex Filter Topology InnerProductSpace
open scoped ENNReal Laplacian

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

/-- The mass of a point for `zeroMeasure f` is the order of `f` there. -/
@[simp]
theorem zeroMeasure_singleton (f : ℂ → ℂ) (z : ℂ) :
    zeroMeasure f {z} = analyticOrderNatAt f z := by
  rw [zeroMeasure, Measure.sum_apply _ (measurableSet_singleton z), tsum_eq_single z]
  · simp
  · intro w hw
    simp [hw]

/-- The zeros of a nonzero entire function in a compact set are finitely many. -/
private theorem finite_zeros_inter (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : (K ∩ {z | f z = 0}).Finite :=
  have ⟨w, hw⟩ := Function.ne_iff.1 hf0
  AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact (fun z _ ↦ hf.analyticAt z)
    isPreconnected_univ (mem_univ w) hw hK (subset_univ K)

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

/-- The integral against the counting measure of a function supported in a set `K`, if the points
of `K` with positive order are contained in a finite subset `Z` of `K`. -/
private theorem integral_zeroMeasure_eq_sum {K : Set ℂ} (hK : MeasurableSet K) {Z : Finset ℂ}
    (hZK : ∀ z ∈ Z, z ∈ K) (hZ : ∀ z ∈ K, z ∉ Z → analyticOrderNatAt f z = 0) {ψ : ℂ → ℝ}
    (hψ : ∀ z ∉ K, ψ z = 0) :
    ∫ z, ψ z ∂zeroMeasure f = ∑ z ∈ Z, (analyticOrderNatAt f z : ℝ) * ψ z := by
  have hrestr : (zeroMeasure f).restrict K =
      ∑ z ∈ Z, (analyticOrderNatAt f z : ℝ≥0∞) • Measure.dirac z := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, zeroMeasure, Measure.sum_apply _ (hS.inter hK), sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ hS,
      Measure.dirac_apply' _ (hS.inter hK), smul_eq_mul]
    rw [tsum_eq_sum (s := Z) fun z hz ↦ ?_]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      by_cases hzS : z ∈ S <;> simp [hzS, hZK z hz]
    · by_cases hzK : z ∈ S ∩ K
      · rw [hZ z hzK.2 hz, Nat.cast_zero, zero_mul]
      · rw [indicator_of_notMem hzK, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ, hrestr, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun z _ ↦ by simp
  · exact fun z _ ↦ (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.natCast_ne_top _)

/-- A nonzero entire function has finitely many zeros in a bounded set, counted with multiplicity.
For `f = 0` the measure `zeroMeasure f` is `0`. -/
theorem zeroMeasure_lt_top (hf : Differentiable ℂ f) {S : Set ℂ}
    (hS : Bornology.IsBounded S) : zeroMeasure f S < ∞ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  refine (measure_mono subset_closure).trans_lt ?_
  rw [zeroMeasure_eq_sum hf hf0 hS.isCompact_closure isClosed_closure.measurableSet Subset.rfl]
  refine ENNReal.sum_lt_top.2 fun z _ ↦ ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_
  exact (indicator_le_self _ _ z).trans_lt ENNReal.one_lt_top

/-- A nonzero entire function has no zeros in a set `U` if and only if its counting measure
vanishes on `U`. -/
theorem zeroMeasure_eq_zero_iff (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {U : Set ℂ} :
    zeroMeasure f U = 0 ↔ ∀ z ∈ U, f z ≠ 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · have h0 := measure_mono_null (singleton_subset_iff.2 hz) h
    rwa [zeroMeasure_singleton, Nat.cast_eq_zero, analyticOrderNatAt_eq_zero_iff_ne hf hf0] at h0
  · refine measure_mono_null (t := {z | f z ≠ 0}) h ?_
    have hm : MeasurableSet {z | f z ≠ 0} :=
      hf.continuous.measurable (measurableSet_singleton 0).compl
    rw [zeroMeasure, Measure.sum_apply _ hm, tsum_eq_zero_iff]
    intro z
    rw [smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
    by_cases hz : f z = 0
    · rw [indicator_of_notMem (by simpa using hz), mul_zero]
    · rw [(analyticOrderNatAt_eq_zero_iff_ne hf hf0 z).2 hz, Nat.cast_zero, zero_mul]

/-- The counting measure of the zeros of an entire function is finite on compact sets (it is `0`
for `f = 0`). -/
theorem isFiniteMeasureOnCompacts_zeroMeasure (hf : Differentiable ℂ f) :
    IsFiniteMeasureOnCompacts (zeroMeasure f) :=
  ⟨fun _ hK ↦ zeroMeasure_lt_top hf hK.isBounded⟩

/-- The counting measure of the zeros is integer-valued. -/
theorem isIntegerValued_zeroMeasure (f : ℂ → ℂ) : (zeroMeasure f).IsIntegerValued :=
  Measure.IsIntegerValued.sum fun z ↦ by
    rw [Nat.cast_smul_eq_nsmul]
    exact (Measure.isIntegerValued_dirac z).nsmul _

/-- The zeros of an entire function, with multiplicity, as a point measure (it is `0` for
`f = 0`). -/
noncomputable def zeroPointMeasure (hf : Differentiable ℂ f) : TauCeti.PointMeasure ℂ :=
  have := isFiniteMeasureOnCompacts_zeroMeasure hf
  TauCeti.PointMeasure.mk (zeroMeasure f) (isIntegerValued_zeroMeasure f)

/-- The measure underlying `zeroPointMeasure` is `zeroMeasure`. -/
@[simp]
theorem toMeasure_zeroPointMeasure (hf : Differentiable ℂ f) :
    (zeroPointMeasure hf : Measure ℂ) = zeroMeasure f := by
  have := isFiniteMeasureOnCompacts_zeroMeasure hf
  exact TauCeti.PointMeasure.toMeasure_mk _ _

end AnalysisToolkit

/-- `log ‖f‖` is locally integrable for a nonzero entire function `f`; for `f = 0` it is the
function `0` in Lean. -/
theorem Differentiable.locallyIntegrable_log_norm {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    LocallyIntegrable (fun z ↦ Real.log ‖f z‖) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have h : LocallyIntegrable (fun _ : ℂ ↦ (0 : ℝ)) := locallyIntegrable_const 0
    simpa using h
  refine locallyIntegrableOn_univ.1 (AnalysisToolkit.isWeakLogModulus_log_norm isOpen_univ
    (n := analyticOrderNatAt f) (fun z _ ↦ hf.analyticAt z) fun z _ ↦
    (Nat.cast_analyticOrderNatAt ?_).symm).locallyIntegrableOn
  exact AnalysisToolkit.analyticOrderAt_ne_top_of_ne_zero hf hf0 z

/-- The zeros of a nonzero entire function form a countable set. -/
theorem Differentiable.countable_setOf_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) : {z | f z = 0}.Countable := by
  have h : {z | f z = 0} = ⋃ n : ℕ, closedBall (0 : ℂ) n ∩ {z | f z = 0} := by
    rw [← iUnion_inter, iUnion_closedBall_nat, univ_inter]
  rw [h]
  exact countable_iUnion fun n ↦
    (AnalysisToolkit.finite_zeros_inter hf hf0 (isCompact_closedBall _ _)).countable

namespace AnalysisToolkit

/-! ### The Poincaré–Lelong formula -/

/-- `Δ log ‖f‖ = 2π ∑ n(a) δ_a` on an open set, tested against `C²` functions. -/
private theorem integral_log_norm_mul_laplacian {Ω : Set ℂ} {n : ℂ → ℕ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω) (hn : ∀ z ∈ Ω, analyticOrderAt f z = n z)
    {χ : ℂ → ℝ} (hχ2 : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ z, Real.log ‖f z‖ * Δ χ z = 2 * Real.pi * ∑ᶠ a, (n a : ℝ) * χ a := by
  obtain ⟨U, F, u, hUo, hKU, -, hu, hF, hae⟩ :=
    exists_log_norm_ae_eq hΩ hf hn hc hs
  have hsΔ : tsupport (Δ χ) ⊆ tsupport χ := TauCeti.tsupport_laplacian_subset χ
  have hzero : ∀ z ∉ U, Δ χ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hKU (hsΔ h))
  have hlog : ∀ a : ℂ, Integrable fun z ↦ (n a : ℝ) * (Real.log ‖z - a‖ * Δ χ z) := fun a ↦ by
    refine (integrable_mul_laplacian (Ω := univ) ?_ hχ2 hc (subset_univ _)).const_mul _
    simp_rw [norm_sub_rev _ a]
    exact (TauCeti.locallyIntegrable_log_norm_sub a).locallyIntegrableOn _
  have huΔ : Integrable fun z ↦ u z * Δ χ z :=
    integrable_mul_laplacian (Ω := U)
      (ContinuousOn.locallyIntegrableOn
        (fun z hz ↦ (hu z hz).1.continuousAt.continuousWithinAt) hUo.measurableSet) hχ2 hc hKU
  have hu0 : ∫ z, u z * Δ χ z = 0 := by
    simpa only [smul_eq_mul, mul_comm] using
      integral_laplacian_smul_eq_zero_of_harmonicOnNhd (μ := volume) hUo hu hχ2 hc hKU
  have hsplit : (fun z ↦ Real.log ‖f z‖ * Δ χ z) =ᵐ[volume] fun z ↦
      (∑ a ∈ F, (n a : ℝ) * (Real.log ‖z - a‖ * Δ χ z)) + u z * Δ χ z := by
    filter_upwards [(ae_restrict_iff' hUo.measurableSet).1 hae] with z hz
    by_cases hzU : z ∈ U
    · simp only [hz hzU, add_mul, Finset.sum_mul, mul_assoc]
    · simp [hzero z hzU]
  have hsupp : Function.support (fun a ↦ (n a : ℝ) * χ a) ⊆ (F : Set ℂ) := fun a ha ↦ by
    have ha' : (n a : ℝ) ≠ 0 ∧ χ a ≠ 0 := mul_ne_zero_iff.1 ha
    exact hF a (hKU (subset_tsupport _ ha'.2)) (by exact_mod_cast ha'.1)
  rw [integral_congr_ae hsplit, integral_add (integrable_finsetSum _ fun a _ ↦ hlog a) huΔ,
    integral_finsetSum _ fun a _ ↦ hlog a, hu0, add_zero,
    finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, integral_log_norm_sub_mul_laplacian hχ2 hc]
  ring

variable {f : ℂ → ℂ}

/-- The Poincaré–Lelong formula on an open set where `f` is not identically zero near any point. -/
private theorem integral_zeroMeasure_of_analyticOrderAt_ne_top {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : AnalyticOnNhd ℂ f Ω)
    (hf0 : ∀ z ∈ Ω, analyticOrderAt f z ≠ ⊤) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    ∫ z, ψ z ∂zeroMeasure f = (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖f z‖ := by
  have hn : ∀ z ∈ Ω, analyticOrderAt f z = analyticOrderNatAt f z := fun z hz ↦
    (Nat.cast_analyticOrderNatAt (hf0 z hz)).symm
  have hfin := (isWeakLogModulus_log_norm hΩ hf hn).finite_inter_support _ hs hc
  simp_rw [mul_comm (Δ ψ _)]
  rw [integral_log_norm_mul_laplacian hΩ hf hn hψ hc hs, inv_mul_cancel_left₀ (by positivity),
    integral_zeroMeasure_eq_sum (isClosed_tsupport ψ).measurableSet (Z := hfin.toFinset)
      (fun z hz ↦ ((Set.Finite.mem_toFinset _).1 hz).1)
      (fun z hzK hz ↦ by
        by_contra h
        exact hz ((Set.Finite.mem_toFinset _).2 ⟨hzK, h⟩))
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz]
  refine (finsum_eq_sum_of_support_subset _ fun z hz ↦ ?_).symm
  have hz' : (analyticOrderNatAt f z : ℝ) ≠ 0 ∧ ψ z ≠ 0 := mul_ne_zero_iff.1 hz
  exact (Set.Finite.coe_toFinset hfin).symm ▸ ⟨subset_tsupport _ hz'.2, by exact_mod_cast hz'.1⟩

/-- If the support of `ψ` is covered by two disjoint open sets `W` and `Z`, then `ψ` cut to `W`
is as smooth as `ψ`, with compact support in `W`, and it agrees near every point with `ψ` or, on
`Z`, with `0`. -/
private theorem contDiff_indicator_of_tsupport_subset_union {W Z : Set ℂ} (hWo : IsOpen W)
    (hZo : IsOpen Z) (hWZ : Disjoint W Z) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W ∪ Z) :
    ContDiff ℝ 2 (W.indicator ψ) ∧ HasCompactSupport (W.indicator ψ) ∧
      tsupport (W.indicator ψ) ⊆ W ∧ (∀ z ∈ W, W.indicator ψ =ᶠ[𝓝 z] ψ) ∧
      (∀ z ∈ Z, W.indicator ψ =ᶠ[𝓝 z] 0) ∧
      ∀ z ∉ W ∪ Z, ψ =ᶠ[𝓝 z] 0 ∧ W.indicator ψ =ᶠ[𝓝 z] 0 := by
  set χ : ℂ → ℝ := W.indicator ψ with hχ
  have hχW : ∀ z ∈ W, χ =ᶠ[𝓝 z] ψ := fun z hz ↦
    (hWo.eventually_mem hz).mono fun w hw ↦ indicator_of_mem hw _
  have hχZ : ∀ z ∈ Z, χ =ᶠ[𝓝 z] 0 := fun z hz ↦
    (hZo.eventually_mem hz).mono fun w hw ↦
      indicator_of_notMem (fun h : w ∈ W ↦ disjoint_left.1 hWZ h hw) _
  have hout : ∀ z ∉ W ∪ Z, ψ =ᶠ[𝓝 z] 0 ∧ χ =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    have h0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hs h)
    refine ⟨h0, h0.mono fun w hw ↦ ?_⟩
    by_cases h : w ∈ W <;> simp [hχ, h, hw]
  have hcases (z : ℂ) : z ∈ W ∨ z ∈ Z ∨ z ∉ W ∪ Z := by
    rw [mem_union]
    tauto
  have hχ2 : ContDiff ℝ 2 χ := contDiff_iff_contDiffAt.2 fun z ↦ by
    rcases hcases z with h | h | h
    · exact hψ.contDiffAt.congr_of_eventuallyEq (hχW z h)
    · exact contDiffAt_const.congr_of_eventuallyEq (hχZ z h)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z h).2
  refine ⟨hχ2, hc.mono (support_indicator.trans_subset inter_subset_right), fun z hz ↦ ?_,
    hχW, hχZ, hout⟩
  rcases hcases z with h | h | h
  · exact h
  · exact (notMem_tsupport_iff_eventuallyEq.2 (hχZ z h) hz).elim
  · exact (notMem_tsupport_iff_eventuallyEq.2 (hout z h).2 hz).elim

/-- **Poincaré–Lelong formula** in one variable, on an open set `Ω`: `Δ log ‖f‖ = 2π n` in the sense
of distributions, tested against `C²` functions with compact support in `Ω`; `n` is the counting
measure of the zeros of `f`, which is holomorphic on `Ω`. In the components of `Ω` where `f` is
identically zero, `n` and `log ‖f‖` are `0` in Lean. -/
theorem integral_zeroMeasure_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    ∫ z, ψ z ∂zeroMeasure f = (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖f z‖ := by
  -- the components where `f` vanishes and the other ones
  set Z : Set ℂ := {z ∈ Ω | analyticOrderAt f z = ⊤} with hZ
  set W : Set ℂ := {z ∈ Ω | analyticOrderAt f z ≠ ⊤} with hW
  have hclopen := hf.isClopen_setOfPred_analyticOrderAt_eq_top
  have hZo : IsOpen Z := by
    convert hΩ.isOpenMap_subtypeVal _ hclopen.isOpen using 1
    ext z
    simp [hZ, and_comm]
  have hWo : IsOpen W := by
    convert hΩ.isOpenMap_subtypeVal _ hclopen.compl.isOpen using 1
    ext z
    simp only [hW, mem_ofPred_eq, mem_image, mem_compl_iff, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right]
    exact and_comm
  -- `ψ` on the second ones
  have hWZ : Disjoint W Z := disjoint_left.2 fun z h h' ↦ h.2 h'.2
  have hΩWZ : Ω ⊆ W ∪ Z := fun z hz ↦ by
    by_cases h : analyticOrderAt f z = ⊤
    · exact .inr ⟨hz, h⟩
    · exact .inl ⟨hz, h⟩
  obtain ⟨hχ2, hχc, hχs, hχW, hχZ, hout⟩ :=
    contDiff_indicator_of_tsupport_subset_union hWo hZo hWZ hψ hc (hs.trans hΩWZ)
  set χ : ℂ → ℝ := W.indicator ψ
  have hcases (z : ℂ) : z ∈ W ∨ z ∈ Z ∨ z ∉ W ∪ Z := by
    rw [mem_union]
    tauto
  have key := integral_zeroMeasure_of_analyticOrderAt_ne_top hWo (hf.mono fun _ h ↦ h.1)
    (fun _ h ↦ h.2) hχ2 hχc hχs
  -- the two integrals do not change
  have hZ0 : zeroMeasure f Z = 0 := by
    rw [zeroMeasure, Measure.sum_apply _ hZo.measurableSet, tsum_eq_zero_iff]
    intro z
    by_cases h : z ∈ Z
    · simp [analyticOrderNatAt, h.2]
    · simp [h]
  have h1 : ∫ z, ψ z ∂zeroMeasure f = ∫ z, χ z ∂zeroMeasure f := by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with z hz
    rcases hcases z with h | h | h
    · exact (hχW z h).self_of_nhds.symm
    · exact (hz h).elim
    · rw [(hout z h).1.self_of_nhds, (hout z h).2.self_of_nhds]
  have h2 (z : ℂ) : Δ ψ z * Real.log ‖f z‖ = Δ χ z * Real.log ‖f z‖ := by
    rcases hcases z with h | h | h
    · rw [(laplacian_congr_nhds (hχW z h)).self_of_nhds]
    · simp [(analyticOrderAt_eq_top.1 h.2).self_of_nhds]
    · rw [(laplacian_congr_nhds (hout z h).1).self_of_nhds,
        (laplacian_congr_nhds (hout z h).2).self_of_nhds]
  rw [h1, key]
  simp_rw [h2]

/-- **Poincaré–Lelong formula** in one variable: `Δ log ‖f‖ = 2π n` in the sense of distributions,
tested against `C²` functions with compact support, where `n` is the counting measure of the zeros
of the entire function `f`.  For `f = 0` both sides are `0` in Lean. -/
theorem integral_zeroMeasure (hf : Differentiable ℂ f) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ z, ψ z ∂zeroMeasure f = (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖f z‖ :=
  integral_zeroMeasure_of_isOpen isOpen_univ (fun w _ ↦ hf.analyticAt w) hψ hψc (subset_univ _)

end AnalysisToolkit
