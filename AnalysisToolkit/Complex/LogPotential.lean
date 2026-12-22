/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakLaplacian
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Logarithmic kernels and potentials in the plane

The distributional Laplacian of `log ‖z - ζ‖`, of the logarithmic potential of a finite measure
and of the Green function `log ρ(ζ, z)` of the unit disc, where `ρ` is
`TauCeti.pseudoHyperbolicExpr`. `Δ` is the standard Laplacian, so that `Δ log ‖z - ζ‖ = 2π δ_ζ`.

* `AnalysisToolkit.exists_setIntegral_abs_log_norm_sub_le`: `log ‖z - ζ‖` is integrable on
  compact sets, uniformly for `ζ` in a compact set.
* `AnalysisToolkit.integral_log_norm_sub_mul_laplacian`: `∫ log ‖z - ζ‖ Δχ = 2π χ(ζ)`.
* `AnalysisToolkit.integral_log_norm_sub_sq_mul_ddbar`: `∫ log ‖z - ζ‖² ∂∂̄χ = π χ(ζ)`.
* `AnalysisToolkit.integral_integral_log_norm_sub_mul_laplacian`:
  `∫ (∫ log ‖z - w‖ dν(w)) Δχ = 2π ∫ χ dν` for `ν` finite with bounded support.
* `AnalysisToolkit.integral_log_pseudoHyperbolicExpr_mul_laplacian`:
  `∫ log ρ(ζ, z) Δχ = 2π χ(ζ)` for `χ` supported in the disc.

For local integrability of `log ‖z - ζ‖` itself use `TauCeti.locallyIntegrable_log_norm_sub`.

**Provenance.** `OrtegaCerdaMultipliers/Potential/Fundamental.lean` of MR1949832 (same author,
Apache-2.0). The proofs of the identities are replaced by Tau Ceti's
`integral_laplacian_mul_planarNewtonianKernel_sub` and
`MeasureTheory.Measure.integral_laplacian_mul_logarithmicPotential`.
-/

public section

open MeasureTheory Metric Set InnerProductSpace
open scoped Laplacian Real ComplexConjugate

namespace AnalysisToolkit

/-- `log ‖z - a‖` is integrable on a compact set `K`, with a bound for its `L¹` norm which is
uniform for `a` in a compact set `K'`. -/
theorem exists_setIntegral_abs_log_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K K' : Set E} (hK : IsCompact K) (hK' : IsCompact K') :
    ∃ M : ℝ, ∀ a ∈ K', IntegrableOn (fun z ↦ Real.log ‖z - a‖) K μ ∧
      ∫ z in K, |Real.log ‖z - a‖| ∂μ ≤ M := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR⟩ := (hK.isBounded.sub hK'.isBounded).subset_closedBall 0
  refine ⟨∫ z in closedBall 0 R, |Real.log ‖z‖| ∂μ, fun a ha ↦ ?_⟩
  have hKa : K ⊆ closedBall a R := fun z hz ↦ by
    simpa [dist_eq_norm] using hR (sub_mem_sub hz ha)
  have hint : IntegrableOn (fun z ↦ Real.log ‖z - a‖) (closedBall a R) μ := by
    simp_rw [norm_sub_rev _ a]
    exact (TauCeti.locallyIntegrable_log_norm_sub a).integrableOn_isCompact
      (isCompact_closedBall a R)
  refine ⟨hint.mono_set hKa, ?_⟩
  refine (setIntegral_mono_set hint.abs (.of_forall fun _ ↦ abs_nonneg _)
    (.of_forall hKa)).trans_eq ?_
  have h := (measurePreserving_sub_right μ a).setIntegral_preimage_emb
    (MeasurableEquiv.subRight a).measurableEmbedding (fun z ↦ |Real.log ‖z‖|) (closedBall 0 R)
  rwa [show (· - a) ⁻¹' closedBall (0 : E) R = closedBall a R by
    ext; simp [dist_eq_norm]] at h

variable {χ : ℂ → ℝ}

private theorem integrable_log_norm_sub_mul_laplacian (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (ζ : ℂ) : Integrable fun z ↦ Real.log ‖z - ζ‖ * Δ χ z := by
  have h : LocallyIntegrable fun z : ℂ ↦ Real.log ‖z - ζ‖ := by
    simp_rw [norm_sub_rev _ ζ]
    exact TauCeti.locallyIntegrable_log_norm_sub ζ
  simpa only [smul_eq_mul] using
    h.integrable_smul_right_of_hasCompactSupport hχ.continuous_laplacian hc.laplacian

/-- **Fundamental solution**: `∫ log ‖z - ζ‖ Δχ(z) = 2π χ(ζ)` for `χ` of class `C²` with compact
support. -/
theorem integral_log_norm_sub_mul_laplacian (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (ζ : ℂ) : ∫ z, Real.log ‖z - ζ‖ * Δ χ z = 2 * π * χ ζ := by
  have h (z : ℂ) : Real.log ‖z - ζ‖ * Δ χ z =
      -(2 * π) * (Δ χ z * TauCeti.planarNewtonianKernel (z - ζ)) := by
    rw [TauCeti.planarNewtonianKernel_def]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hχ hc,
    neg_mul_neg]

/-- `∫ log ‖z - ζ‖² Δχ(z) = 4π χ(ζ)` for `χ` of class `C²` with compact support. -/
theorem integral_log_norm_sub_sq_mul_laplacian (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (ζ : ℂ) : ∫ z, Real.log (‖z - ζ‖ ^ 2) * Δ χ z = 4 * π * χ ζ := by
  simp_rw [Real.log_pow, Nat.cast_ofNat, mul_assoc]
  rw [integral_const_mul, integral_log_norm_sub_mul_laplacian hχ hc]
  ring

/-- **Fundamental solution of `∂∂̄`**: `∫ log ‖z - ζ‖² ∂∂̄χ(z) = π χ(ζ)` for `χ` of class `C²` with
compact support. -/
theorem integral_log_norm_sub_sq_mul_ddbar (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (ζ : ℂ) : ∫ z, Real.log (‖z - ζ‖ ^ 2) * ddbar χ z = π * χ ζ := by
  simp_rw [ddbar, mul_left_comm (Real.log _)]
  rw [integral_const_mul, integral_log_norm_sub_sq_mul_laplacian hχ hc]
  ring

/-- The distributional Laplacian of the logarithmic potential of a finite measure `ν` with bounded
support is `2π ν`. This is `MeasureTheory.Measure.integral_laplacian_mul_logarithmicPotential` of
Tau Ceti, which only asks for a finite logarithmic moment. -/
theorem integral_integral_log_norm_sub_mul_laplacian (ν : Measure ℂ) [IsFiniteMeasure ν]
    {L : Set ℂ} (hL : Bornology.IsBounded L) (hν : ∀ᵐ w ∂ν, w ∈ L) (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) :
    ∫ z, (∫ w, Real.log ‖z - w‖ ∂ν) * Δ χ z = 2 * π * ∫ w, χ w ∂ν := by
  obtain ⟨R, hR⟩ := hL.exists_norm_le
  have hmom : Integrable (fun w : ℂ ↦ Real.posLog ‖w‖) ν := by
    refine .of_bound (Real.continuous_posLog.comp continuous_norm).aestronglyMeasurable
      (Real.posLog R) (hν.mono fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    exact Real.posLog_le_posLog ((neg_one_lt_zero.le).trans (norm_nonneg w)) (hR w hw)
  simpa only [Measure.logarithmicPotential_def, mul_comm (Δ χ _)] using
    ν.integral_laplacian_mul_logarithmicPotential hmom hχ hc

/-- `∫ log ρ(ζ, z) Δχ(z) = 2π χ(ζ)` if the support of `χ` avoids the pole `z = 1 / conj ζ` of the
Möbius factor. -/
theorem integral_log_pseudoHyperbolicExpr_mul_laplacian_of_ne (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) {ζ : ℂ} (hs : ∀ z ∈ tsupport χ, 1 - conj ζ * z ≠ 0) :
    ∫ z, Real.log (TauCeti.pseudoHyperbolicExpr ζ z) * Δ χ z = 2 * π * χ ζ := by
  set Ω : Set ℂ := {z | 1 - conj ζ * z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun (by fun_prop) continuous_const
  set h : ℂ → ℝ := fun z ↦ Real.log ‖1 - conj ζ * z‖
  have hharm : HarmonicOnNhd h Ω := fun z hz ↦
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hz
  have hint : Integrable fun z ↦ h z * Δ χ z :=
    (ContinuousOn.continuous_of_tsupport_subset
      (hharm.contDiffOn.continuousOn.mul hχ.continuous_laplacian.continuousOn) hΩ
      ((tsupport_mul_subset_right (f := h)).trans
        ((TauCeti.tsupport_laplacian_subset χ).trans hs))).integrable_of_hasCompactSupport
      (hc.laplacian.mul_left (f := h))
  have h0 : ∫ z, h z * Δ χ z = 0 := by
    simpa only [smul_eq_mul, mul_comm (Δ χ _)] using
      integral_laplacian_smul_eq_zero_of_harmonicOnNhd (μ := volume) hΩ hharm hχ hc hs
  have hae : (fun z ↦ Real.log (TauCeti.pseudoHyperbolicExpr ζ z) * Δ χ z) =ᵐ[volume]
      fun z ↦ Real.log ‖z - ζ‖ * Δ χ z - h z * Δ χ z := by
    filter_upwards [Measure.ae_ne volume ζ] with z hz
    by_cases hzs : z ∈ tsupport χ
    · rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
        Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)) (norm_ne_zero_iff.2 (hs z hzs)),
        sub_mul]
    · simp [TauCeti.laplacian_of_notMem_tsupport hzs]
  rw [integral_congr_ae hae,
    integral_sub (integrable_log_norm_sub_mul_laplacian hχ hc ζ) hint, h0, sub_zero,
    integral_log_norm_sub_mul_laplacian hχ hc]

/-- **Green function of the unit disc**: `∫ log ρ(ζ, z) Δχ(z) = 2π χ(ζ)` for `χ` of class `C²`
with compact support in the disc and `ζ` in the disc. -/
theorem integral_log_pseudoHyperbolicExpr_mul_laplacian (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ∫ z, Real.log (TauCeti.pseudoHyperbolicExpr ζ z) * Δ χ z = 2 * π * χ ζ :=
  integral_log_pseudoHyperbolicExpr_mul_laplacian_of_ne hχ hc fun _ hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hs hz) hζ

end AnalysisToolkit
