/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.LogPotential
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The global potential kernel on the unit disc

A kernel `K(z, ζ)` with `Δ_z K(·, ζ) = δ_ζ` on the disc (standard Laplacian) which decays fast as
`|ζ| → 1`, so that `∫_𝔻 K(z, ζ) dμ(ζ)` converges for measures `μ` of infinite mass. The kernel of
the plane is in `AnalysisToolkit.Weights.GlobalPotential`.

* `AnalysisToolkit.discPotentialKernel`: the Green function of the disc plus a harmonic term; it is
  bounded by `(4/π) ((1 - |ζ|²)/|1 - ζ̄z|)² (1 + log (1/ρ(ζ, z)))`, the Andersson–Pascuas estimate
  (`AnalysisToolkit.abs_discPotentialKernel_le`).
* `AnalysisToolkit.locallyIntegrableOn_discPotential`,
  `AnalysisToolkit.integral_discPotential_mul_laplacian`: **potentials on the disc**: if
  `∫_𝔻 (1 - |ζ|²)² dμ < ∞`, then `z ↦ ∫_𝔻 K(z, ζ) dμ(ζ)` is locally integrable on the disc and its
  Laplacian is `μ`.

A measure which is only locally finite need not satisfy this growth condition; no potential is
constructed here for such measures.

**Provenance.** The kernel and its estimate are those of
`OrtegaCerdaMultipliers/Potential/GlobalKernels.lean` of MR1949832 (`kDisc`); the fundamental
solution and the potential on the disc are from
`BrunaOrtegaCerda/Disc/{Kernel, Decomposition}.lean` of MR1612330 (`discKernel`, `discSolution`)
(same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set InnerProductSpace
open scoped ENNReal Laplacian Real ComplexConjugate
open TauCeti (pseudoHyperbolicExpr)

namespace AnalysisToolkit

@[expose] public section Definitions

/-- The potential kernel of the unit disc:
`(2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 - |ζ|²) Re ((1 + ζ̄z)/(1 - ζ̄z))`, with `ρ` the pseudo-hyperbolic
distance. It satisfies `Δ_z K(·, ζ) = δ_ζ` on the disc for the standard Laplacian. At `z = ζ` the
value is junk (`Real.log 0 = 0`), not `-∞`. -/
noncomputable def discPotentialKernel (z ζ : ℂ) : ℝ :=
  (2 * π)⁻¹ * Real.log (pseudoHyperbolicExpr ζ z) +
    (4 * π)⁻¹ * ((1 - ‖ζ‖ ^ 2) * ((1 + conj ζ * z) / (1 - conj ζ * z)).re)

/-- The potential `∫_𝔻 K(z, ζ) dμ(ζ)` of a measure on the unit disc. It is `0` by convention at the
points `z` where the integral does not converge. -/
noncomputable def discPotential (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ ζ in ball (0 : ℂ) 1, discPotentialKernel z ζ ∂μ

end Definitions

variable {χ : ℂ → ℝ}

/-! ### The disc -/

private theorem re_one_add_div_one_sub (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm, ← add_div]
  congr 1
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, Complex.normSq_apply]
  ring

/-- The potential kernel of the disc in the form which shows its decay: with `ρ = ρ(ζ, z)`,
`4π K(z, ζ) = log ρ² + (1 - ρ²) + |z|² ((1 - |ζ|²)/|1 - ζ̄z|)²`. -/
theorem discPotentialKernel_eq {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    discPotentialKernel z ζ = (4 * π)⁻¹ * (Real.log (pseudoHyperbolicExpr ζ z ^ 2) +
      (1 - pseudoHyperbolicExpr ζ z ^ 2) +
        ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2) := by
  have hD : 1 - conj ζ * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hζ
  have hD' : ‖1 - conj ζ * z‖ ≠ 0 := norm_ne_zero_iff.2 hD
  have hρ : 1 - pseudoHyperbolicExpr ζ z ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 := by
    rw [TauCeti.pseudoHyperbolicExpr_comm,
      TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero hD]
  rw [discPotentialKernel, hρ, re_one_add_div_one_sub, norm_mul, Complex.norm_conj,
    Real.log_pow]
  push_cast
  field_simp
  ring

/-- `|log (1 - u) + u| ≤ u² / (1 - u)` for `0 ≤ u < 1`. -/
private theorem abs_log_one_sub_add_self_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    |Real.log (1 - u) + u| ≤ u ^ 2 / (1 - u) := by
  have h := Real.abs_log_sub_add_sum_range_le (abs_lt.2 ⟨by linarith, h1⟩) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, one_add_one_eq_two, abs_of_nonneg h0] at h
  rwa [add_comm]

/-- The real inequality behind the Andersson–Pascuas estimate: `ρ` is the pseudo-hyperbolic
distance, `A` the decay factor and `R` the harmonic remainder. -/
private theorem abs_log_sq_add_one_sub_sq_add_le {ρ A R : ℝ} (hρ0 : 0 < ρ)
    (hu0 : 0 ≤ 1 - ρ ^ 2) (hu2A : 1 - ρ ^ 2 ≤ 2 * A) (hR0 : 0 ≤ R) (hRle : R ≤ A ^ 2) :
    |Real.log (ρ ^ 2) + (1 - ρ ^ 2) + R| ≤ 16 * A ^ 2 * (1 + Real.log (1 / ρ)) := by
  set L := Real.log (1 / ρ) with hLdef
  have hρ1 : ρ ≤ 1 := (sq_le_one_iff₀ hρ0.le).1 (by linarith)
  have hL : 0 ≤ L := Real.log_nonneg (by rwa [le_div_iff₀ hρ0, one_mul])
  have hlog : Real.log (ρ ^ 2) = -2 * L := by
    rw [hLdef, one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hρsq0 : 0 < ρ ^ 2 := by positivity
  rcases le_or_gt (7 / 25) (ρ ^ 2) with hρ7 | hρ7
  · -- `ρ` not small: `|log(1 - u) + u| ≤ u² / (1 - u)`
    set u := 1 - ρ ^ 2 with hudef
    have hser := abs_log_one_sub_add_self_le hu0 (show u < 1 by linarith)
    rw [show 1 - u = ρ ^ 2 by rw [hudef]; ring] at hser
    have hu2 : u ^ 2 ≤ 4 * A ^ 2 := by
      have := pow_le_pow_left₀ hu0 hu2A 2
      rw [mul_pow] at this
      linarith
    have hdiv : u ^ 2 / ρ ^ 2 ≤ 100 / 7 * A ^ 2 := by
      rw [div_le_iff₀ hρsq0]
      have := mul_le_mul_of_nonneg_left hρ7 (by positivity : (0 : ℝ) ≤ 100 / 7 * A ^ 2)
      linarith
    calc |Real.log (ρ ^ 2) + u + R|
        ≤ |Real.log (ρ ^ 2) + u| + |R| := abs_add_le _ _
      _ ≤ 100 / 7 * A ^ 2 + A ^ 2 := by
          rw [abs_of_nonneg hR0]
          linarith
      _ ≤ 16 * A ^ 2 * (1 + L) := by
          have e : 16 * A ^ 2 * (1 + L) = 16 * A ^ 2 + 16 * (A ^ 2 * L) := by ring
          rw [e]
          linarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hL]
  · -- `ρ` small: then `A` is bounded below
    have hA : 9 / 25 < A := by linarith
    have hA2 : 81 / 625 < A ^ 2 := by
      have := pow_lt_pow_left₀ hA (by norm_num) two_ne_zero
      linarith
    calc |Real.log (ρ ^ 2) + (1 - ρ ^ 2) + R|
        ≤ |Real.log (ρ ^ 2)| + |1 - ρ ^ 2| + |R| := abs_add_three _ _ _
      _ ≤ 2 * L + 1 + A ^ 2 := by
          rw [hlog, abs_of_nonneg hu0, abs_of_nonneg hR0, abs_of_nonpos (by linarith)]
          linarith
      _ ≤ 16 * A ^ 2 * (1 + L) := by
          have h1 : 2 * L ≤ 16 * A ^ 2 * L := mul_le_mul_of_nonneg_right (by linarith) hL
          have e : 16 * A ^ 2 * (1 + L) = 16 * A ^ 2 + 16 * A ^ 2 * L := by ring
          rw [e]
          linarith

/-- The Andersson–Pascuas estimate off the diagonal. -/
private theorem abs_discPotentialKernel_le_of_ne {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hne : z ≠ ζ) :
    |discPotentialKernel z ζ| ≤ 4 / π * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 *
      (1 + Real.log (1 / pseudoHyperbolicExpr ζ z)) := by
  rw [discPotentialKernel_eq hz hζ]
  have hDne : 1 - conj ζ * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hζ
  have hz1 := mem_ball_zero_iff.1 hz
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hz0 := norm_nonneg z
  have hζ0 := norm_nonneg ζ
  set ρ := pseudoHyperbolicExpr ζ z with hρdef
  set D := ‖1 - conj ζ * z‖ with hDdef
  set A := (1 - ‖ζ‖ ^ 2) / D with hAdef
  set L := Real.log (1 / ρ)
  have hD : 0 < D := norm_pos_iff.2 hDne
  have hρ0 : 0 < ρ := by
    refine lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) fun h ↦ hne ?_
    exact ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_den_ne_zero
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ hz)).1 h.symm).symm
  have hu : 1 - ρ ^ 2 = A * ((1 - ‖z‖ ^ 2) / D) := by
    rw [hρdef, TauCeti.pseudoHyperbolicExpr_comm,
      TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero hDne, hAdef, ← hDdef]
    ring
  have hA0 : 0 ≤ A := div_nonneg (by nlinarith) hD.le
  have hB0 : 0 ≤ (1 - ‖z‖ ^ 2) / D := div_nonneg (by nlinarith) hD.le
  have hu0 : 0 ≤ 1 - ρ ^ 2 := hu ▸ mul_nonneg hA0 hB0
  have hB : (1 - ‖z‖ ^ 2) / D ≤ 2 := by
    have h1 : 1 - ‖ζ‖ * ‖z‖ ≤ D := by
      have := norm_sub_norm_le (1 : ℂ) (conj ζ * z)
      rwa [norm_one, norm_mul, Complex.norm_conj] at this
    have h2 : ‖ζ‖ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left hz0 hζ1.le
    rw [div_le_iff₀ hD]
    have : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith
    linarith
  have hu2A : 1 - ρ ^ 2 ≤ 2 * A := by
    rw [hu, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hB hA0
  have hRle : ‖z‖ ^ 2 * A ^ 2 ≤ A ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg A) (pow_le_one₀ hz0 hz1.le)
  have hE : |Real.log (ρ ^ 2) + (1 - ρ ^ 2) + ‖z‖ ^ 2 * A ^ 2| ≤ 16 * A ^ 2 * (1 + L) :=
    abs_log_sq_add_one_sub_sq_add_le hρ0 hu0 hu2A (by positivity) hRle
  rw [abs_mul, abs_of_pos (by positivity)]
  calc (4 * π)⁻¹ * |Real.log (ρ ^ 2) + (1 - ρ ^ 2) + ‖z‖ ^ 2 * A ^ 2|
      ≤ (4 * π)⁻¹ * (16 * A ^ 2 * (1 + L)) := by gcongr
    _ = 4 / π * A ^ 2 * (1 + L) := by
      field_simp
      ring

/-- **Andersson–Pascuas estimate**:
`|K(z, ζ)| ≤ (4/π) ((1 - |ζ|²)/|1 - ζ̄z|)² (1 + log (1/ρ(ζ, z)))` for `z`, `ζ` in the disc. At
`z = ζ` both sides are finite, with the junk value `log (1/0) = 0`. -/
theorem abs_discPotentialKernel_le {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    |discPotentialKernel z ζ| ≤ 4 / π * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 *
      (1 + Real.log (1 / pseudoHyperbolicExpr ζ z)) := by
  rcases eq_or_ne z ζ with rfl | hne
  swap
  · exact abs_discPotentialKernel_le_of_ne hz hζ hne
  have hz1 := mem_ball_zero_iff.1 hz
  have hs : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero
  have hD : ‖1 - conj z * z‖ = 1 - ‖z‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hr : pseudoHyperbolicExpr z z = 0 := by simp
  rw [discPotentialKernel_eq hz hz, hD, hr, div_self (by linarith)]
  norm_num
  rw [abs_of_nonneg (by positivity)]
  have h5 := mul_le_mul_of_nonneg_left (show 1 / 4 * (1 + ‖z‖ ^ 2) ≤ 4 by linarith)
    (inv_pos.2 Real.pi_pos).le
  calc _ = π⁻¹ * (1 / 4 * (1 + ‖z‖ ^ 2)) := by ring
    _ ≤ π⁻¹ * 4 := h5
    _ = 4 / π := by ring

/-- `log ρ(ζ, ·) Δχ` is integrable for a test function `χ` supported in the disc. -/
private theorem integrable_log_pseudoHyperbolicExpr_mul_laplacian (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    Integrable fun z ↦ Real.log (pseudoHyperbolicExpr ζ z) * Δ χ z := by
  have h1 : LocallyIntegrable fun z : ℂ ↦ Real.log ‖ζ - z‖ :=
    TauCeti.locallyIntegrable_log_norm_sub ζ
  have h2 : Integrable fun z ↦ Real.log ‖ζ - z‖ * Δ χ z := by
    simpa only [smul_eq_mul] using
      h1.integrable_smul_right_of_hasCompactSupport hχ.continuous_laplacian hc.laplacian
  have h3 : Integrable fun z ↦ Real.log ‖1 - conj z * ζ‖ * Δ χ z := by
    have hcont : ContinuousOn (fun z ↦ Real.log ‖1 - conj z * ζ‖) (ball 0 1) := by
      refine ContinuousOn.log (by fun_prop) fun z hz ↦ ?_
      exact norm_ne_zero_iff.2 (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ hz)
    exact (ContinuousOn.continuous_of_tsupport_subset
      (hcont.mul hχ.continuous_laplacian.continuousOn) isOpen_ball
      ((tsupport_mul_subset_right (f := fun z ↦ Real.log ‖1 - conj z * ζ‖)).trans
        ((TauCeti.tsupport_laplacian_subset χ).trans hs))).integrable_of_hasCompactSupport
      (hc.laplacian.mul_left (f := fun z ↦ Real.log ‖1 - conj z * ζ‖))
  refine (h2.sub h3).congr ?_
  filter_upwards [Measure.ae_ne volume ζ] with z hz
  by_cases hzs : z ∈ tsupport χ
  · rw [Pi.sub_apply, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hz.symm))
        (norm_ne_zero_iff.2 (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ (hs hzs))),
      sub_mul]
  · simp [TauCeti.laplacian_of_notMem_tsupport hzs]

/-- `Δ_z K(·, ζ) = δ_ζ` on the disc for the potential kernel of the disc. -/
theorem integral_discPotentialKernel_mul_laplacian (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ∫ z, discPotentialKernel z ζ * Δ χ z = χ ζ := by
  set Ω : Set ℂ := {z | 1 - conj ζ * z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun (by fun_prop) continuous_const
  have hdΩ : ball (0 : ℂ) 1 ⊆ Ω := fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hζ
  set H : ℂ → ℝ := fun z ↦ ((1 + conj ζ * z) / (1 - conj ζ * z)).re
  have hharm : HarmonicOnNhd H Ω := fun z hz ↦
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hz).harmonicAt_re
  have hHi : Integrable fun z ↦ H z * Δ χ z :=
    (ContinuousOn.continuous_of_tsupport_subset
      (hharm.contDiffOn.continuousOn.mul hχ.continuous_laplacian.continuousOn) hΩ
      ((tsupport_mul_subset_right (f := H)).trans
        ((TauCeti.tsupport_laplacian_subset χ).trans
          (hs.trans hdΩ)))).integrable_of_hasCompactSupport (hc.laplacian.mul_left (f := H))
  have h0 : ∫ z, H z * Δ χ z = 0 := by
    simpa only [smul_eq_mul, mul_comm (Δ χ _)] using
      integral_laplacian_smul_eq_zero_of_harmonicOnNhd (μ := volume) hΩ hharm hχ hc (hs.trans hdΩ)
  have hρi := integrable_log_pseudoHyperbolicExpr_mul_laplacian hχ hc hs hζ
  have e : (fun z ↦ discPotentialKernel z ζ * Δ χ z) = fun z ↦
      (2 * π)⁻¹ * (Real.log (pseudoHyperbolicExpr ζ z) * Δ χ z) +
        (4 * π)⁻¹ * (1 - ‖ζ‖ ^ 2) * (H z * Δ χ z) := by
    funext z
    simp only [discPotentialKernel, H]
    ring
  rw [e, integral_add (hρi.const_mul _) (hHi.const_mul _), integral_const_mul,
    integral_const_mul, h0, integral_log_pseudoHyperbolicExpr_mul_laplacian hχ hc hs hζ,
    mul_zero, add_zero]
  field_simp

/-- The potential kernel of the disc is measurable. -/
theorem measurable_discPotentialKernel : Measurable (Function.uncurry discPotentialKernel) := by
  unfold Function.uncurry discPotentialKernel
  simp only [TauCeti.pseudoHyperbolicExpr_def]
  fun_prop

/-- `|K(z, ζ)| ≤ (4/π) ((1 - |ζ|²)/(1 - r))² (1 + log 2 + |log |z - ζ||)` for `|z| ≤ r < 1`. -/
private theorem abs_discPotentialKernel_le_log {r : ℝ} (hr : r < 1) {z ζ : ℂ} (hz : ‖z‖ ≤ r)
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hne : z ≠ ζ) :
    |discPotentialKernel z ζ| ≤ 4 / π * ((1 - ‖ζ‖ ^ 2) / (1 - r)) ^ 2 *
      (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
  have hzd : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt hr)
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hz0 := norm_nonneg z
  have hζ0 := norm_nonneg ζ
  have hD : 0 < ‖1 - conj ζ * z‖ :=
    norm_pos_iff.2 (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hzd hζ)
  have hD1 : 1 - r ≤ ‖1 - conj ζ * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (conj ζ * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    have h2 : ‖ζ‖ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left hz0 hζ1.le
    linarith
  have hD2 : ‖1 - conj ζ * z‖ ≤ 2 := by
    have h1 := norm_sub_le (1 : ℂ) (conj ζ * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    nlinarith
  have hn : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hA0 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith
  have hlog : 1 + Real.log (1 / pseudoHyperbolicExpr ζ z) ≤
      1 + Real.log 2 + |Real.log ‖z - ζ‖| := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      one_div_div, Real.log_div hD.ne' hn.ne']
    linarith [Real.log_le_log hD hD2, neg_le_abs (Real.log ‖z - ζ‖)]
  have hL : 0 ≤ Real.log (1 / pseudoHyperbolicExpr ζ z) := by
    have h0 : 0 < pseudoHyperbolicExpr ζ z := by
      rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
      exact div_pos hn hD
    have h1 : pseudoHyperbolicExpr ζ z ≤ 1 := by
      have h := TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ hzd)
      have h' : 0 ≤ (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj z * ζ‖ ^ 2 :=
        div_nonneg (mul_nonneg hA0 (by nlinarith)) (sq_nonneg _)
      exact (sq_le_one_iff₀ h0.le).1 (by linarith)
    exact Real.log_nonneg (by rwa [le_div_iff₀ h0, one_mul])
  refine (abs_discPotentialKernel_le hzd hζ).trans ?_
  have : 0 < 1 - r := by linarith
  gcongr

/-- **Local `L¹` bound**: for `r < 1` there is `C` with
`∫_{|z| ≤ r} |K(z, ζ)| dz ≤ C (1 - |ζ|²)²` for every `ζ` in the disc. -/
theorem exists_setIntegral_abs_discPotentialKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ ball (0 : ℂ) 1,
      IntegrableOn (fun z ↦ discPotentialKernel z ζ) (closedBall 0 r) ∧
        ∫ z in closedBall (0 : ℂ) r, |discPotentialKernel z ζ| ≤ C * (1 - ‖ζ‖ ^ 2) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_setIntegral_abs_log_norm_sub_le (μ := volume)
    (isCompact_closedBall (0 : ℂ) r) (isCompact_closedBall (0 : ℂ) 1)
  set V := volume.real (closedBall (0 : ℂ) r)
  set a : ℝ := 1 + Real.log 2
  have : 0 ≤ a := by
    have := Real.log_pos (one_lt_two (α := ℝ))
    positivity
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (hM 0 (mem_closedBall_self zero_le_one)).2
  have : 0 ≤ V := measureReal_nonneg
  refine ⟨4 / π * (1 - r)⁻¹ ^ 2 * (a * V + M), by positivity, fun ζ hζ ↦ ?_⟩
  set c : ℝ := 4 / π * ((1 - ‖ζ‖ ^ 2) / (1 - r)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hζc : ζ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hζ
  have hlog : IntegrableOn (fun z : ℂ ↦ |Real.log ‖z - ζ‖|) (closedBall 0 r) := (hM ζ hζc).1.abs
  have hconst : IntegrableOn (fun _ : ℂ ↦ a) (closedBall (0 : ℂ) r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hmaj : IntegrableOn (fun z : ℂ ↦ c * (a + |Real.log ‖z - ζ‖|)) (closedBall 0 r) :=
    (hconst.add hlog).const_mul c
  have hpt : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) r)),
      |discPotentialKernel z ζ| ≤ c * (a + |Real.log ‖z - ζ‖|) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (Measure.ae_ne volume ζ)] with z hz hne
    exact abs_discPotentialKernel_le_log hr (mem_closedBall_zero_iff.1 hz) hζ hne
  have hint : IntegrableOn (fun z ↦ discPotentialKernel z ζ) (closedBall 0 r) :=
    hmaj.mono' measurable_discPotentialKernel.of_uncurry_right.aestronglyMeasurable hpt
  refine ⟨hint, (integral_mono_ae hint.abs hmaj hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hconst hlog, setIntegral_const, smul_eq_mul]
  calc c * (V * a + ∫ z in closedBall (0 : ℂ) r, |Real.log ‖z - ζ‖|) ≤ c * (V * a + M) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM ζ hζc).2) hc0
    _ = 4 / π * (1 - r)⁻¹ ^ 2 * (a * V + M) * (1 - ‖ζ‖ ^ 2) ^ 2 := by
        rw [hc]
        ring

/-! ### Potentials on the disc -/

/-- Under the condition `∫_𝔻 (1 - |ζ|²)² dμ < ∞` the compact subsets of the disc have finite
measure. -/
private theorem measure_lt_top_of_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ ball 0 1) : μ K < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hr : ‖x‖ < 1 := mem_ball_zero_iff.1 (hKd hxK)
  have hr2 : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hr two_ne_zero
  have hcpos : 0 < (1 - ‖x‖ ^ 2) ^ 2 := pow_pos (by linarith) 2
  have hle : ∀ ζ ∈ K, ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) := fun ζ hζ ↦ by
    have h : ‖ζ‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx hζ) 2
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have h : ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ 2) * μ K < ∞ := by
    rw [← setLIntegral_const]
    exact ((setLIntegral_mono' hK.measurableSet hle).trans (lintegral_mono_set hKd)).trans_lt hfin
  exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.2 hcpos).ne'

private theorem sigmaFinite_restrict_disc {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    SigmaFinite (μ.restrict (ball 0 1)) := by
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ)
    ⟨fun n ↦ closedBall 0 (1 - 1 / (n + 1)) ∪ (ball 0 1)ᶜ, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩
  · have hsub : closedBall (0 : ℂ) (1 - 1 / (n + 1)) ⊆ ball 0 1 :=
      closedBall_subset_ball (sub_lt_self 1 (by positivity))
    rw [Measure.restrict_apply' measurableSet_ball, union_inter_distrib_right,
      compl_inter_self, union_empty, inter_eq_self_of_subset_left hsub]
    exact measure_lt_top_of_lintegral hfin (isCompact_closedBall _ _) hsub
  · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hz))
      exact ⟨n, .inl (mem_closedBall_zero_iff.2 (by linarith))⟩
    · exact ⟨0, .inr hz⟩

/-- If `∫_𝔻 (1 - |ζ|²)² dμ < ∞`, the potential kernel of the disc is integrable on
`{|z| ≤ r} × 𝔻` for `dz dμ(ζ)`, `r < 1`. -/
theorem integrable_uncurry_discPotentialKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {r : ℝ}
    (hr : r < 1) : Integrable (Function.uncurry discPotentialKernel)
      ((volume.restrict (closedBall (0 : ℂ) r)).prod (μ.restrict (ball 0 1))) := by
  have := sigmaFinite_restrict_disc hfin
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_abs_discPotentialKernel_le hr
  refine ⟨measurable_discPotentialKernel.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_prod_symm _ measurable_discPotentialKernel.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦
    ENNReal.ofReal C * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2)) ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := μ) measurableSet_ball] with ζ hζ
    obtain ⟨hi, hb⟩ := hC ζ hζ
    simp only [Function.uncurry_apply_pair]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hb)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- **Potentials on the disc.** If `∫_𝔻 (1 - |ζ|²)² dμ < ∞`, then `discPotential μ` is integrable
on the discs `|z| ≤ r < 1`. -/
theorem integrableOn_discPotential {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {r : ℝ}
    (hr : r < 1) : IntegrableOn (discPotential μ) (closedBall 0 r) := by
  have := sigmaFinite_restrict_disc hfin
  exact (integrable_uncurry_discPotentialKernel hfin hr).integral_prod_left

/-- If `∫_𝔻 (1 - |ζ|²)² dμ < ∞`, then `discPotential μ` is locally integrable on the disc. -/
theorem locallyIntegrableOn_discPotential {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    LocallyIntegrableOn (discPotential μ) (ball 0 1) := by
  refine (locallyIntegrableOn_iff isOpen_ball.isLocallyClosed).2 fun K hKd hK ↦ ?_
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, r < 1 ∧ K ⊆ closedBall (0 : ℂ) r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, empty_subset _⟩
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, mem_ball_zero_iff.1 (hKd hx), fun y hy ↦ mem_closedBall_zero_iff.2 (hmax hy)⟩
  exact (integrableOn_discPotential hfin hr).mono_set hsub

/-- **`Δ (discPotential μ) = μ`** on the disc, in the sense of distributions, whenever
`∫_𝔻 (1 - |ζ|²)² dμ < ∞`. -/
theorem integral_discPotential_mul_laplacian {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 1) :
    ∫ z, discPotential μ z * Δ χ z = ∫ ζ in ball (0 : ℂ) 1, χ ζ ∂μ := by
  have := sigmaFinite_restrict_disc hfin
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, r < 1 ∧ tsupport χ ⊆ closedBall 0 r := by
    rcases (tsupport χ).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hmax⟩ := hc.isCompact.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖x‖, mem_ball_zero_iff.1 (hs hx), fun y hy ↦ mem_closedBall_zero_iff.2 (hmax hy)⟩
  have hzero : ∀ z, z ∉ closedBall (0 : ℂ) r → Δ χ z = 0 := fun z hz ↦
    TauCeti.laplacian_of_notMem_tsupport fun h ↦ hz (hsub h)
  obtain ⟨B, hB⟩ := hχ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  have hint : Integrable (Function.uncurry fun z ζ ↦ discPotentialKernel z ζ * Δ χ z)
      ((volume.restrict (closedBall (0 : ℂ) r)).prod (μ.restrict (ball 0 1))) :=
    (integrable_uncurry_discPotentialKernel hfin hr).mul_bdd (c := B)
      (hχ.continuous_laplacian.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p ↦ hB p.1)
  have h1 : ∫ z, discPotential μ z * Δ χ z =
      ∫ z in closedBall (0 : ℂ) r, ∫ ζ in ball (0 : ℂ) 1, discPotentialKernel z ζ * Δ χ z ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) r)
      fun z hz ↦ by rw [hzero z hz, mul_zero]]
    simp only [discPotential, integral_mul_const]
  rw [h1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hzero z hz, mul_zero],
    integral_discPotentialKernel_mul_laplacian hχ hc hs hζ]

end AnalysisToolkit
