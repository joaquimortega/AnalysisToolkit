/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# The Cauchy transform and `∂̄`

Results on `TauCeti.cauchyTransform f w = π⁻¹ ∫ z, (w - z)⁻¹ • f z` in terms of `dbar`.

## Main results

* `cauchyTransform_dbar`: Pompeiu's formula `cauchyTransform (dbar α) = α`.
* `cauchyTransform_mul_dbar`: `cauchyTransform (H * dbar α) = H * α` for `H` holomorphic near the
  support of `α`.
* `dbar_cauchyTransform`: `dbar (cauchyTransform β) = β` for compactly supported `C¹` data.
* `integral_smul_cauchyTransform_eq_neg`: `∫ g Cf = -∫ Cg f`.
* `isWeakDbarSol_cauchyTransform`: `∂̄(Cf) = f` distributionally for integrable `f`.
* `norm_cauchyTransform_le_of_support_subset`: `‖Cf w‖ ≤ 2 M (r + R)` (`4 M R` if `r = R`).
* `integrable_div_sub`: integrability of `f z / (w - z)`.

Holomorphy off the support is `TauCeti.differentiableOn_cauchyTransform_compl_tsupport`, smoothness
is `HasCompactSupport.contDiff_cauchyTransform`, and continuity for bounded data is
`TauCeti.continuous_cauchyTransform_of_norm_le`.

**Provenance.** `Foundations/Pompeiu.lean` of MR1949832 and `Foundations/HoloKernel.lean` of
MR1682065 (same author, Apache-2.0). The source's own Cauchy transform and its polar coordinate
proofs are replaced by `TauCeti.cauchyTransform`. The local integrability of the transform of
integrable data is the argument of `TauCeti.locallyIntegrable_cauchyTransform` (module
`TauCeti.Analysis.Complex.Pompeiu.Weak`, Apache-2.0, not compiled here).
-/

public section

open MeasureTheory Set Complex Metric Function TauCeti
open scoped ENNReal Real

namespace AnalysisToolkit

variable {f g α : ℂ → ℂ}

/-- For continuous compactly supported `f`, the Cauchy integrand `z ↦ f z / (w - z)` is
integrable, for every `w`. -/
theorem integrable_div_sub (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ) :
    Integrable (fun z ↦ f z / (w - z)) := by
  simpa only [smul_eq_mul, ← div_eq_inv_mul] using
    (locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport hf hc

/-! ### Pompeiu's formula -/

/-- **Pompeiu's formula** for a compactly supported `C¹` function: it is the Cauchy transform of its
`∂̄`-derivative. -/
theorem cauchyTransform_dbar (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    cauchyTransform (dbar α) w = α w := by
  simp only [funext (dbar_eq_conjWirtingerDeriv α)]
  exact hc.cauchyTransform_conjWirtingerDeriv hα w

/-- Pompeiu's formula with a holomorphic factor: `H(z) / (π (z - w))` is a fundamental solution of
`∂̄` at `w`, up to the value `H w`. -/
theorem cauchyTransform_mul_dbar {H : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hH : DifferentiableOn ℂ H Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (w : ℂ) :
    cauchyTransform (fun z ↦ H z * dbar α z) w = H w * α w := by
  have h := hc.cauchyTransform_conjWirtingerDeriv_smul hα hΩ hs hH w
  simp only [← dbar_eq_conjWirtingerDeriv, smul_eq_mul, mul_comm (dbar α _), mul_comm (α w)] at h
  exact h

/-- The Cauchy transform solves `∂̄u = β` classically when `β` is `C¹` with compact support. -/
theorem dbar_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β)
    (w : ℂ) : dbar (cauchyTransform β) w = β w := by
  rw [dbar_eq_conjWirtingerDeriv]
  exact hc.conjWirtingerDeriv_cauchyTransform hβ w

/-! ### Bounds -/

/-- If `‖f‖ ≤ M` and `f` is supported in the disc `closedBall c r`, then
`‖cauchyTransform f w‖ ≤ 2 M (r + R)` for `w ∈ closedBall c R`; in particular `≤ 4 M R` when
`r = R`. -/
theorem norm_cauchyTransform_le_of_support_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {M r R : ℝ} {c w : ℂ} (hr : 0 ≤ r)
    (hM : ∀ᵐ z, ‖f z‖ ≤ M) (hs : support f ⊆ closedBall c r) (hw : w ∈ closedBall c R) :
    ‖cauchyTransform f w‖ ≤ 2 * M * (r + R) := by
  have hM0 : 0 ≤ M :=
    let ⟨_, hz⟩ := hM.exists
    (norm_nonneg _).trans hz
  have hk : Integrable (fun z : ℂ ↦ ‖z - w‖⁻¹) (volume.restrict (closedBall c r)) := by
    simpa only [norm_inv, norm_sub_rev w] using
      ((locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall c r)).norm
  have h : ‖∫ z, (w - z)⁻¹ • f z‖ ≤ ∫ z in closedBall c r, M * ‖z - w‖⁻¹ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c r) fun z hz ↦ by
      rw [notMem_support.1 fun h ↦ hz (hs h), smul_zero]]
    refine norm_integral_le_of_norm_le (hk.const_mul M) (ae_restrict_of_ae ?_)
    filter_upwards [hM] with z hz
    rw [norm_smul, norm_inv, norm_sub_rev, mul_comm]
    gcongr
  rw [integral_const_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (integral_norm_sub_inv_closedBall_le_add hr hw) hM0)
  rw [cauchyTransform_apply, norm_pi_inv_smul]
  calc π⁻¹ * ‖∫ z, (w - z)⁻¹ • f z‖ ≤ π⁻¹ * (M * (2 * π * (r + R))) := by gcongr
    _ = 2 * M * (r + R) := by field_simp

/-! ### Integrable data: symmetry and the weak equation -/

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

/-- The kernel `(w, z) ↦ (w - z)⁻¹ • f z` is integrable on `s × ℂ` if `f` is integrable and `s`
has finite measure. -/
private theorem integrable_prod_sub_inv_smul (hf : Integrable f) {s : Set ℂ}
    (hs : volume s ≠ ∞) :
    Integrable (fun q : ℂ × ℂ ↦ (q.1 - q.2)⁻¹ • f q.2) ((volume.restrict s).prod volume) := by
  have hm : AEStronglyMeasurable (fun q : ℂ × ℂ ↦ (q.1 - q.2)⁻¹ • f q.2)
      ((volume.restrict s).prod volume) :=
    (measurable_fst.sub measurable_snd).inv.aestronglyMeasurable.smul
      hf.aestronglyMeasurable.comp_snd
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
  have hC : ENNReal.ofReal (2 * π) + volume s ≠ ∞ := by finiteness
  calc ∫⁻ z, ∫⁻ w in s, ‖(w - z)⁻¹ • f z‖ₑ
      ≤ ∫⁻ z, (ENNReal.ofReal (2 * π) + volume s) * ‖f z‖ₑ := by
        refine lintegral_mono fun z ↦ ?_
        simp_rw [eNorm_smul]
        rw [lintegral_mul_const' _ _ eNorm_ne_top]
        gcongr
        exact setLIntegral_enorm_sub_inv_le s z
    _ = (ENNReal.ofReal (2 * π) + volume s) * ∫⁻ z, ‖f z‖ₑ := lintegral_const_mul' _ _ hC
    _ < ∞ := ENNReal.mul_lt_top hC.lt_top hf.2

/-- The Cauchy transform of an integrable function is locally integrable. It will be replaced by
`TauCeti.locallyIntegrable_cauchyTransform` (module `TauCeti.Analysis.Complex.Pompeiu.Weak`). -/
protected theorem locallyIntegrable_cauchyTransform (hf : Integrable f) :
    LocallyIntegrable (cauchyTransform f) := by
  refine locallyIntegrable_iff.2 fun s hs ↦ ?_
  have h : cauchyTransform f = (π : ℂ)⁻¹ • fun w ↦ ∫ z, (w - z)⁻¹ • f z :=
    funext (cauchyTransform_apply f)
  rw [IntegrableOn, h]
  exact (integrable_prod_sub_inv_smul hf hs.measure_lt_top.ne).integral_prod_left.smul _

/-- **Antisymmetry of the Cauchy transform**: `∫ g • Cf = -∫ Cg • f`, for `f` integrable and `g`
bounded with compact support. -/
theorem integral_smul_cauchyTransform_eq_neg [CompleteSpace E] (hf : Integrable f)
    (hg : MemLp g ∞ volume) (hgc : HasCompactSupport g) :
    ∫ w, g w • cauchyTransform f w = -∫ z, cauchyTransform g z • f z := by
  set K := tsupport g
  have hK : volume K ≠ ∞ := hgc.isCompact.measure_lt_top.ne
  have hg0 : ∀ w ∉ K, g w = 0 := fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
  have hbd : ∀ᵐ w, ‖g w‖ ≤ (eLpNorm g ∞ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with w hw
    rw [← toReal_eNorm]
    refine ENNReal.toReal_mono hg.eLpNorm_ne_top ?_
    rwa [eLpNorm_exponent_top hg.aestronglyMeasurable]
  have hint : Integrable (fun q : ℂ × ℂ ↦ g q.1 • (q.1 - q.2)⁻¹ • f q.2)
      ((volume.restrict K).prod volume) :=
    (integrable_prod_sub_inv_smul hf hK).smul_of_top_right
      (memLp_top_of_bound hg.aestronglyMeasurable.restrict.comp_fst _
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hbd)))
  have inner (z : ℂ) : ∫ w in K, g w • (w - z)⁻¹ • f z =
      -((π : ℂ) • cauchyTransform g z • f z) := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by rw [hg0 w hw, zero_smul]]
    simp_rw [smul_smul]
    rw [integral_smul_const, ← neg_smul, cauchyTransform_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hπ, ← integral_neg]
    congr 2 with w
    rw [← neg_sub z w, inv_neg, smul_eq_mul]
    ring
  calc ∫ w, g w • cauchyTransform f w
      = ∫ w in K, g w • cauchyTransform f w :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          rw [hg0 w hw, zero_smul]).symm
    _ = ∫ w in K, (π : ℂ)⁻¹ • ∫ z, g w • (w - z)⁻¹ • f z := by
        congr 1 with w
        rw [cauchyTransform_apply, smul_comm, integral_smul]
    _ = (π : ℂ)⁻¹ • ∫ z, ∫ w in K, g w • (w - z)⁻¹ • f z := by
        rw [integral_smul, integral_integral_swap hint]
    _ = -∫ z, cauchyTransform g z • f z := by
        have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp only [inner, integral_neg, integral_smul, smul_neg, inv_smul_smul₀ hπ]

end Integrable

/-- **The Cauchy transform solves `∂̄u = f`** in the sense of distributions, on every set, for
integrable `f`. -/
theorem isWeakDbarSol_cauchyTransform (hf : Integrable f) (Ω : Set ℂ) :
    IsWeakDbarSol Ω (cauchyTransform f) f := by
  refine ⟨(AnalysisToolkit.locallyIntegrable_cauchyTransform hf).locallyIntegrableOn _,
    hf.locallyIntegrable.locallyIntegrableOn _, fun α hα hc _ ↦ ?_⟩
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
  have hd : Continuous (dbar α) := continuous_dbar hα1
  have hdc := hasCompactSupport_dbar hc
  have h := integral_smul_cauchyTransform_eq_neg hf
    (hd.memLp_top_of_hasCompactSupport hdc volume) hdc
  simp only [smul_eq_mul, cauchyTransform_dbar hα1 hc] at h
  simpa only [mul_comm] using h

end AnalysisToolkit
