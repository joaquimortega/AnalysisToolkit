/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakLaplacian
public import AnalysisToolkit.Complex.LogPotential
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Complex.PrescribedZeros
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Holomorphic functions with prescribed modulus and zeros

Given `v` on a simply connected open set `Ω ⊆ ℂ` with `Δv = 2π Σ n(a) δ_a` in the sense of
distributions (`Δ` the standard Laplacian, `n : ℂ → ℕ` locally finite on `Ω`), there is a
holomorphic function `h` on `Ω` with `|h| = e^v` off the zeros and a zero of order `n a` at each
`a ∈ Ω`. This is the usual device to build multipliers.

## Main definitions and results

* `AnalysisToolkit.IsWeakLogModulus Ω v n`: the distributional equation `Δv = 2π Σ n(a) δ_a`.
* `AnalysisToolkit.isWeakLogModulus_log_norm`: it holds for `v = log ‖f‖`, if `f` is holomorphic
  on the open set `Ω` with zeros of order `n`.
* `AnalysisToolkit.IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp`: the converse, on a simply
  connected open set; `..._univ` and `..._ball` are the cases of the plane and of a disc.

**Provenance.** `OrtegaCerdaMultipliers/{LogModulus, LogModulusWeak}.lean` of MR1949832 (same
author, Apache-2.0). The statements are extended from `ℂ` and discs to simply connected open sets.
The proof is new: instead of gluing local solutions over discs, it multiplies the Weierstrass
function of Tau Ceti (`TauCeti.exists_holomorphic_with_zero_orders`) by the exponential of a
harmonic conjugate
(`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_re_eq_of_isSimplyConnected`). Weyl's lemma
and the logarithmic kernel, hypotheses in the source, are the theorems of this library.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex InnerProductSpace Filter
open scoped Laplacian Real Topology

namespace AnalysisToolkit

/-- `Δv = 2π Σ_a n(a) δ_a` on `Ω` in the sense of distributions, `Δ` the standard Laplacian:
`v` is locally integrable on `Ω`, continuous off the support of `n`, the points where `n ≠ 0` are
finitely many in each compact subset of `Ω`, and `∫ v Δχ = 2π Σ_a n(a) χ(a)` for every smooth `χ`
with compact support in `Ω`. Such a `v` is the logarithm of the modulus of a holomorphic function
with zeros of order `n` (if `Ω` is simply connected). The set `Ω` is meant to be open; this is not
part of the definition. -/
structure IsWeakLogModulus (Ω : Set ℂ) (v : ℂ → ℝ) (n : ℂ → ℕ) : Prop where
  finite_inter_support : ∀ K ⊆ Ω, IsCompact K → (K ∩ Function.support n).Finite
  locallyIntegrableOn : LocallyIntegrableOn v Ω
  continuousOn : ContinuousOn v (Ω \ Function.support n)
  integral_mul_laplacian : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    tsupport χ ⊆ Ω → ∫ z, v z * Δ χ z = 2 * π * ∑ᶠ a, (n a : ℝ) * χ a

variable {Ω : Set ℂ} {n : ℂ → ℕ} {v : ℂ → ℝ} {f : ℂ → ℂ}

/-- Near a compact set `K ⊆ Ω`, `log ‖f‖` is a finite sum of logarithmic kernels plus a harmonic
function. -/
private theorem exists_log_norm_ae_eq (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω)
    (hn : ∀ z ∈ Ω, analyticOrderAt f z = n z) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (U : Set ℂ) (F : Finset ℂ) (u : ℂ → ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ HarmonicOnNhd u U ∧
      (∀ a ∈ U, n a ≠ 0 → a ∈ F) ∧
      (fun z ↦ Real.log ‖f z‖) =ᵐ[volume.restrict U]
        fun z ↦ (∑ a ∈ F, (n a : ℝ) * Real.log ‖z - a‖) + u z := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set U := thickening δ K
  have hUo : IsOpen U := isOpen_thickening
  have hUC : U ⊆ cthickening δ K := thickening_subset_cthickening δ K
  have hUΩ : U ⊆ Ω := hUC.trans hδΩ
  have hfU : AnalyticOnNhd ℂ f U := hf.mono hUΩ
  have hD : ∀ a ∈ U, MeromorphicOn.divisor f U a = n a := fun a ha ↦ by
    rw [MeromorphicOn.divisor_apply hfU.meromorphicOn ha, (hfU a ha).meromorphicOrderAt_eq,
      hn a (hUΩ ha)]
    rfl
  have hfin : (MeromorphicOn.divisor f U).support.Finite := by
    have hfC : AnalyticOnNhd ℂ f (cthickening δ K) := hf.mono hδΩ
    refine ((MeromorphicOn.divisor f (cthickening δ K)).finiteSupport hK.cthickening).subset
      fun a ha ↦ ?_
    have haU := (MeromorphicOn.divisor f U).supportWithinDomain ha
    rwa [Function.mem_support, MeromorphicOn.divisor_apply hfC.meromorphicOn (hUC haU),
      ← MeromorphicOn.divisor_apply hfU.meromorphicOn haU]
  obtain ⟨g, hg, hg0, hfg⟩ := hfU.meromorphicOn.extract_zeros_poles
    (fun a ↦ by
      rw [(hfU a a.property).meromorphicOrderAt_eq, hn a (hUΩ a.property)]
      exact WithTop.coe_ne_top) hfin
  refine ⟨U, hfin.toFinset, fun z ↦ Real.log ‖g z‖, hUo, self_subset_thickening hδ K, hUΩ,
    fun z hz ↦ (hg z hz).harmonicAt_log_norm (hg0 ⟨z, hz⟩), fun a ha hna ↦ ?_, ?_⟩
  · simpa [hD a ha] using hna
  · filter_upwards [(MeromorphicOn.extract_zeros_poles_log hg0 hfg).filter_mono
      (ae_restrict_le_codiscreteWithin hUo.measurableSet)] with z hz
    have hsum : (∑ᶠ a : ℂ, fun w : ℂ ↦
          (MeromorphicOn.divisor f U a : ℝ) * Real.log ‖w - a‖) =
        ∑ a ∈ hfin.toFinset, fun w : ℂ ↦
          (MeromorphicOn.divisor f U a : ℝ) * Real.log ‖w - a‖ := by
      refine finsum_eq_sum_of_support_subset _ fun a ha ↦ ?_
      simp only [Set.Finite.coe_toFinset, Function.mem_support]
      intro h0
      exact ha (by funext z; simp [h0])
    rw [hz, Pi.add_apply, hsum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hD a ((MeromorphicOn.divisor f U).supportWithinDomain (by simpa using ha))]
    norm_cast

private theorem integrable_mul_laplacian {w χ : ℂ → ℝ} (hw : LocallyIntegrableOn w Ω)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable fun z ↦ w z * Δ χ z := by
  have hsΔ : tsupport (Δ χ) ⊆ tsupport χ := TauCeti.tsupport_laplacian_subset χ
  have h := (hw.integrableOn_compact_subset (hsΔ.trans hs) hc.laplacian).mul_continuousOn
    hχ.continuous_laplacian.continuousOn hc.laplacian
  exact h.integrable_of_forall_notMem_eq_zero fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- `log ‖f‖` is locally integrable for `f` holomorphic on `Ω` with zeros of order `n`. -/
private theorem locallyIntegrableOn_log_norm (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω)
    (hn : ∀ z ∈ Ω, analyticOrderAt f z = n z) :
    LocallyIntegrableOn (fun z ↦ Real.log ‖f z‖) Ω := by
  refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hKΩ hK ↦ ?_
  obtain ⟨U, F, u, -, hKU, -, hu, -, hae⟩ := exists_log_norm_ae_eq hΩ hf hn hK hKΩ
  have hsum : LocallyIntegrable fun z : ℂ ↦ ∑ a ∈ F, (n a : ℝ) * Real.log ‖z - a‖ :=
    locallyIntegrable_finsetSum F fun a _ ↦ by
      simp_rw [norm_sub_rev _ a]
      exact (TauCeti.locallyIntegrable_log_norm_sub a).smul (n a : ℝ)
  have hu' : ContinuousOn u K := fun z hz ↦
    (hu z (hKU hz)).1.continuousAt.continuousWithinAt
  refine ((hsum.integrableOn_isCompact hK).add (hu'.integrableOn_compact hK)).congr_fun_ae ?_
  exact (ae_restrict_of_ae_restrict_of_subset hKU hae).mono fun _ h ↦ h.symm

/-- For `f` holomorphic on the open set `Ω` with zeros of order `n`, `Δ log ‖f‖ = 2π Σ n(a) δ_a`
in the sense of distributions on `Ω`. -/
theorem isWeakLogModulus_log_norm (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω)
    (hn : ∀ z ∈ Ω, analyticOrderAt f z = n z) :
    IsWeakLogModulus Ω (fun z ↦ Real.log ‖f z‖) n := by
  have hloc := locallyIntegrableOn_log_norm hΩ hf hn
  refine ⟨fun K hKΩ hK ↦ ?_, hloc, fun z hz ↦ ?_, fun χ hχ hc hs ↦ ?_⟩
  · have hfK : AnalyticOnNhd ℂ f K := hf.mono hKΩ
    refine ((MeromorphicOn.divisor f K).finiteSupport hK).subset fun a ha ↦ ?_
    rw [Function.mem_support, MeromorphicOn.divisor_apply hfK.meromorphicOn ha.1,
      (hfK a ha.1).meromorphicOrderAt_eq, hn a (hKΩ ha.1)]
    -- The multiplicity `n a`, cast to the integers of the divisor.
    change ((n a : ℕ) : ℤ) ≠ 0
    exact_mod_cast ha.2
  · have hfz : f z ≠ 0 := by
      rw [← (hf z hz.1).analyticOrderAt_eq_zero, hn z hz.1]
      simpa using hz.2
    exact ((hf z hz.1).continuousAt.norm.log (norm_ne_zero_iff.2 hfz)).continuousWithinAt
  · have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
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

/-- **A holomorphic function with prescribed modulus and zeros.** If `Δv = 2π Σ n(a) δ_a` on the
simply connected open set `Ω`, there is `h` holomorphic on `Ω` with `‖h z‖ = e^(v z)` wherever
`n z = 0` and with a zero of order `n z` at every `z ∈ Ω`. -/
theorem IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp (hv : IsWeakLogModulus Ω v n)
    (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω ∧ (∀ z ∈ Ω, n z = 0 → ‖h z‖ = Real.exp (v z)) ∧
      ∀ z ∈ Ω, analyticOrderAt h z = n z := by
  -- a holomorphic function `f` with the right zeros
  let m : Function.locallyFinsuppWithin Ω ℕ :=
    { toFun := Ω.indicator n
      supportWithinDomain' := Set.support_indicator_subset
      supportLocallyFiniteWithinDomain' := fun z hz ↦ by
        obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz)
        refine ⟨closedBall z r, closedBall_mem_nhds z hr,
          (hv.finite_inter_support _ hrΩ (isCompact_closedBall z r)).subset ?_⟩
        rw [Set.support_indicator]
        exact inter_subset_inter_right _ inter_subset_right }
  obtain ⟨f, hfd, hfm⟩ := TauCeti.exists_holomorphic_with_zero_orders hΩ m
  have hf : AnalyticOnNhd ℂ f Ω := hfd.analyticOnNhd hΩ
  have hn : ∀ z ∈ Ω, analyticOrderAt f z = n z := fun z hz ↦ by
    rw [hfm z hz]
    exact congrArg _ (indicator_of_mem hz n)
  have hlog := isWeakLogModulus_log_norm hΩ hf hn
  -- `v - log ‖f‖` is harmonic
  obtain ⟨u, hu, hae⟩ := exists_harmonicOnNhd_ae_eq_of_integral_laplacian_smul_eq_zero
    (μ := volume) hΩ (f := fun z ↦ v z - Real.log ‖f z‖)
    (hv.locallyIntegrableOn.sub hlog.locallyIntegrableOn) fun χ hχ hc hs ↦ by
      have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
      simp only [smul_eq_mul, mul_comm (Δ χ _), sub_mul]
      rw [integral_sub (integrable_mul_laplacian hv.locallyIntegrableOn hχ2 hc hs)
        (integrable_mul_laplacian hlog.locallyIntegrableOn hχ2 hc hs),
        hv.integral_mul_laplacian χ hχ hc hs, hlog.integral_mul_laplacian χ hχ hc hs, sub_self]
  -- the identity holds everywhere off the zeros
  have hne : ∀ z ∈ Ω, n z = 0 → f z ≠ 0 := fun z hz hnz ↦ by
    rw [← (hf z hz).analyticOrderAt_eq_zero, hn z hz, hnz, Nat.cast_zero]
  set W := Ω ∩ f ⁻¹' {0}ᶜ
  have hWo : IsOpen W := hfd.continuousOn.isOpen_inter_preimage hΩ isOpen_compl_singleton
  have hWn : W ⊆ Ω \ Function.support n := fun z hz ↦ ⟨hz.1, fun h ↦ hz.2 <| by
    refine apply_eq_zero_of_analyticOrderAt_ne_zero ?_
    rw [hn z hz.1]
    exact_mod_cast h⟩
  have heq : EqOn (fun z ↦ v z - Real.log ‖f z‖) u W := by
    refine Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset inter_subset_left hae)
      hWo ((hv.continuousOn.mono hWn).sub ?_) fun z hz ↦
        (hu z hz.1).1.continuousAt.continuousWithinAt
    exact fun z hz ↦
      ((hf z hz.1).continuousAt.norm.log (norm_ne_zero_iff.2 hz.2)).continuousWithinAt
  -- multiply by the exponential of a harmonic conjugate
  obtain ⟨G, hG, hGu⟩ := hu.exists_analyticOnNhd_re_eq_of_isSimplyConnected hΩ hsc
  refine ⟨fun z ↦ f z * Complex.exp (G z), fun z hz ↦ (hf z hz).mul (hG z hz).cexp,
    fun z hz hnz ↦ ?_, fun z hz ↦ ?_⟩
  · have hfz := hne z hz hnz
    have h1 : v z - Real.log ‖f z‖ = u z := heq ⟨hz, hfz⟩
    have h2 : (G z).re = u z := hGu hz
    rw [norm_mul, Complex.norm_exp, h2, ← h1, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 hfz), mul_div_cancel₀ _ (norm_ne_zero_iff.2 hfz)]
  · have hexp : AnalyticAt ℂ (fun w ↦ Complex.exp (G w)) z := (hG z hz).cexp
    change analyticOrderAt (f * fun w ↦ Complex.exp (G w)) z = n z
    rw [analyticOrderAt_mul (hf z hz) hexp,
      hexp.analyticOrderAt_eq_zero.2 (Complex.exp_ne_zero _), add_zero, hn z hz]

/-- **An entire function with prescribed modulus and zeros**: the case `Ω = ℂ` of
`IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp`. -/
theorem IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp_univ (hv : IsWeakLogModulus univ v n) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h univ ∧ (∀ z, n z = 0 → ‖h z‖ = Real.exp (v z)) ∧
      ∀ z, analyticOrderAt h z = n z := by
  have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  obtain ⟨h, h₁, h₂, h₃⟩ := hv.exists_analyticOnNhd_norm_eq_exp isOpen_univ
    (inferInstanceAs (SimplyConnectedSpace (univ : Set ℂ)))
  exact ⟨h, h₁, fun z ↦ h₂ z (mem_univ z), fun z ↦ h₃ z (mem_univ z)⟩

/-- **A holomorphic function on a disc with prescribed modulus and zeros**: the case of a disc of
`IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp`. -/
theorem IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp_ball {c : ℂ} {R : ℝ}
    (hv : IsWeakLogModulus (ball c R) v n) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball c R) ∧
      (∀ z ∈ ball c R, n z = 0 → ‖h z‖ = Real.exp (v z)) ∧
      ∀ z ∈ ball c R, analyticOrderAt h z = n z := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, by simp [ball_eq_empty.2 hR], by simp [ball_eq_empty.2 hR],
      by simp [ball_eq_empty.2 hR]⟩
  have : ContractibleSpace (ball c R) := (convex_ball c R).contractibleSpace (nonempty_ball.2 hR)
  exact hv.exists_analyticOnNhd_norm_eq_exp isOpen_ball
    (inferInstanceAs (SimplyConnectedSpace (ball c R)))

end AnalysisToolkit
