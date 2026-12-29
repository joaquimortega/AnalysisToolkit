/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Space
public import AnalysisToolkit.Disc.Hardy.Kernel
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The reproducing kernel of the Bergman spaces of the disc

## Main definitions

* `AnalysisToolkit.bergmanKernel α z w = (1 - z w̄)^{-(α+2)}`.

## Main results

* `norm_bergmanKernel`: `|K(z, w)| = |1 - z w̄|^{-(α+2)}`, and `measurable_bergmanKernel`.

For `α > -1`:

* the mean value property `∫ g dA_α = g 0` for `g` holomorphic and integrable;
* the reproducing formula `f w = ∫ f z conj (K(z, w)) dA_α z` for every `f` holomorphic in the
  disc and integrable, that is, for `f ∈ A^1_α`;
* `‖K(·, w)‖²_{2,α} = K(w, w) = (1-|w|²)^{-(α+2)}`;
* the power series `K(z, w) = ∑ multichoose (α+2) n (z w̄)ⁿ`, for every `α`;
* `A²_α` is the weighted Bergman space `TauCeti.weightedBergmanSpace` of the measure
  `bergmanMeasure α`: the same functions with the same norm, and `K` is its kernel.

Completeness, continuity of the point evaluations and the expansion of the kernel in a Hilbert
basis are those of Tau Ceti. The Bergman projection is `bergmanProjection` of
`AnalysisToolkit.Disc.Bergman.Projection`; for `p = 2` it is the orthogonal projection of Tau Ceti.

**Provenance.** `MZPolynomials/{Defs, BergmanKernels}.lean` of MR4289270 (the case `α = 0`; same
author, Apache-2.0). The proof of the reproducing formula is new: the mean value property and the
Möbius change of variables, for every `α > -1` and every integrable `f`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Complex TopologicalSpace
open scoped ENNReal Real Topology ComplexConjugate InnerProductSpace

namespace AnalysisToolkit

variable {α : ℝ} {z w a : ℂ} {f g : ℂ → ℂ}

/-- The reproducing kernel `(1 - z w̄)^{-(α+2)}` of the Bergman space `A²_α` of the unit disc.
For `|z|, |w| < 1` the base has positive real part and the power is the principal one. -/
def bergmanKernel (α : ℝ) (z w : ℂ) : ℂ :=
  (1 - z * conj w) ^ (-((α : ℂ) + 2))

/-- The kernel of the unweighted Bergman space is `(1 - z w̄)^{-2}`. -/
theorem bergmanKernel_zero (z w : ℂ) : bergmanKernel 0 z w = ((1 - z * conj w) ^ 2)⁻¹ := by
  rw [bergmanKernel, ofReal_zero, zero_add, cpow_neg, cpow_ofNat]

/-- The kernel is measurable in both variables. -/
theorem measurable_bergmanKernel (α : ℝ) : Measurable (Function.uncurry (bergmanKernel α)) := by
  unfold Function.uncurry bergmanKernel
  fun_prop

/-- `|K(z, w)| = |1 - z w̄|^{-(α+2)}` for all `α`, `z`, `w`. -/
theorem norm_bergmanKernel (α : ℝ) (z w : ℂ) :
    ‖bergmanKernel α z w‖ = ‖1 - z * conj w‖ ^ (-(α + 2)) := by
  have e : -((α : ℂ) + 2) = ((-(α + 2) : ℝ) : ℂ) := by push_cast; ring
  rw [bergmanKernel, e, norm_cpow_real]

private theorem one_sub_mul_conj_re_pos (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    0 < (1 - z * conj w).re := by
  have h : ‖z * conj w‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt hw
  exact re_one_sub_pos h.le fun e ↦ by simp [e] at h

private theorem arg_ne_pi_of_re_pos {u : ℂ} (hu : 0 < u.re) : u.arg ≠ π := fun h ↦
  (arg_eq_pi_iff.1 h).1.not_gt hu

/-- For `α = -1` the kernel is the Szegő kernel of the Hardy space `H²`. -/
theorem bergmanKernel_neg_one (z w : ℂ) : bergmanKernel (-1) z w = szegoKernel z w := by
  rw [bergmanKernel, szegoKernel]
  norm_num [cpow_neg_one]

/-- The kernel is hermitian: `conj (K(z, w)) = K(w, z)` in the closed disc. -/
theorem conj_bergmanKernel (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (α : ℝ) :
    conj (bergmanKernel α z w) = bergmanKernel α w z := by
  have h : (1 - z * conj w).arg ≠ π := fun h ↦ by
    have h1 := (arg_eq_pi_iff.1 h).1
    have h2 := re_le_norm (z * conj w)
    rw [norm_mul, norm_conj] at h2
    rw [sub_re, one_re] at h1
    have h3 : ‖z‖ * ‖w‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg w) hz).trans hw
    linarith
  have e : (1 : ℂ) - w * conj z = conj (1 - z * conj w) := by
    simp [mul_comm]
  have e' : conj (-((α : ℂ) + 2)) = -((α : ℂ) + 2) := by simp [map_ofNat]
  rw [bergmanKernel, bergmanKernel, e, conj_cpow _ _ h, e']

/-- On the diagonal the kernel is `K(w, w) = (1-|w|²)^{-(α+2)}`, `|w| ≤ 1`. -/
theorem bergmanKernel_self (hw : ‖w‖ ≤ 1) (α : ℝ) :
    bergmanKernel α w w = (((1 - ‖w‖ ^ 2) ^ (-(α + 2)) : ℝ) : ℂ) := by
  have h : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [bergmanKernel, TauCeti.one_sub_mul_conj_eq_ofReal, ofReal_cpow h]
  push_cast
  ring_nf

/-- For `|w| < 1` the function `z ↦ K(z, w)` is holomorphic in the disc and continuous on its
closure. -/
theorem diffContOnCl_bergmanKernel (hw : ‖w‖ < 1) (α : ℝ) :
    DiffContOnCl ℂ (fun z ↦ bergmanKernel α z w) (ball 0 1) := by
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact DifferentiableOn.cpow_const (by fun_prop) fun z hz ↦
    Or.inl (one_sub_mul_conj_re_pos (mem_closedBall_zero_iff.1 hz) hw)

/-- `z ↦ K(z, w)` is holomorphic in the disc for `|w| < 1`. -/
theorem differentiableOn_bergmanKernel (hw : ‖w‖ < 1) (α : ℝ) :
    DifferentiableOn ℂ (fun z ↦ bergmanKernel α z w) (ball 0 1) :=
  (diffContOnCl_bergmanKernel hw α).differentiableOn

/-- **The power series of the kernel**: `K(z, w) = ∑ multichoose (α+2) n (z w̄)ⁿ` in the disc. -/
theorem hasSum_bergmanKernel (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (α : ℝ) :
    HasSum (fun n : ℕ ↦ (Ring.multichoose (α + 2) n : ℂ) * (z * conj w) ^ n)
      (bergmanKernel α z w) := by
  have h1 : ‖z * conj w‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt hw
  have hmem : z * conj w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact h1
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((α + 2 : ℝ) : ℂ)).hasSum hmem
  rw [zero_add, one_div, ← cpow_neg] at h
  rw [bergmanKernel, show ((α : ℂ) + 2) = ((α + 2 : ℝ) : ℂ) by push_cast; ring]
  refine h.congr_fun fun j ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq]

/-- `|K(z, w)| ≤ (1 - |w|)^{-(α+2)}` for `|z| ≤ 1`, `|w| < 1`, `α ≥ -2`. -/
theorem norm_bergmanKernel_le (hα : -2 ≤ α) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    ‖bergmanKernel α z w‖ ≤ (1 - ‖w‖) ^ (-(α + 2)) := by
  rw [norm_bergmanKernel]
  refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by linarith)
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one, norm_mul, norm_conj]
  exact sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg _) hz) _

/-! ## The mean value property -/

/-- The integral of a holomorphic function is the value at `0` times a radial integral. -/
private theorem integral_bergmanMeasure_eq_radial (hα : -1 ≤ α)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hgi : Integrable g (bergmanMeasure α)) :
    ∫ z, g z ∂bergmanMeasure α =
      (∫ s in (0 : ℝ)..1, 2 * π * s * ((α + 1) / π * (1 - s ^ 2) ^ α)) • g 0 := by
  set d : ℂ → ℝ := fun z ↦ (α + 1) / π * (1 - ‖z‖ ^ 2) ^ α with hd
  have hint : IntegrableOn (fun z ↦ d z • g z) (ball 0 1) := by
    rw [bergmanMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hgi
    refine hgi.congr ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
      (Real.rpow_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (mem_ball_zero_iff.1 hz)).le _))]
  rw [integral_bergmanMeasure hα,
    setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hint,
    ← intervalIntegral.integral_smul_const]
  refine intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (1 : ℝ)).mono
    fun s hs1 hs ↦ ?_)
  rw [uIoc_of_le zero_le_one] at hs
  have hs' : s < 1 := lt_of_le_of_ne hs.2 hs1
  have hav : Real.circleAverage (fun z ↦ d z • g z) 0 s =
      ((α + 1) / π * (1 - s ^ 2) ^ α) • g 0 := by
    have h1 : EqOn (fun z ↦ d z • g z) (fun z ↦ ((α + 1) / π * (1 - s ^ 2) ^ α) • g z)
        (sphere 0 |s|) := fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs.1] at hz
      simp only [hd, hz]
    have h2 : DiffContOnCl ℂ g (ball 0 |s|) :=
      (hg.mono (closedBall_subset_ball (by rwa [abs_of_pos hs.1]))).diffContOnCl_ball le_rfl
    rw [Real.circleAverage_congr_sphere h1, Real.circleAverage_fun_smul, h2.circleAverage]
  rw [hav, smul_smul]

/-- **The mean value property** for `bergmanMeasure α`, `α > -1`: the integral of an integrable
holomorphic function is its value at `0`. -/
theorem integral_bergmanMeasure_eq_apply_zero (hα : -1 < α)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hgi : Integrable g (bergmanMeasure α)) :
    ∫ z, g z ∂bergmanMeasure α = g 0 := by
  have := isProbabilityMeasure_bergmanMeasure hα
  have h1 := integral_bergmanMeasure_eq_radial hα.le (differentiableOn_const (1 : ℂ))
    (integrable_const _)
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [integral_bergmanMeasure_eq_radial hα.le hg hgi, real_smul, ← real_smul,
    real_smul, ← mul_one ((_ : ℝ) : ℂ), ← real_smul, ← h1, one_mul]

/-! ## The reproducing formula -/

private theorem integrable_comp_discInvolution (hα : -1 < α) (ha : ‖a‖ < 1)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfi : Integrable f (bergmanMeasure α)) :
    Integrable (fun z ↦ f (discInvolution a z)) (bergmanMeasure α) := by
  have hfa : DifferentiableOn ℂ (fun z ↦ f (discInvolution a z)) (ball 0 1) :=
    hf.comp (differentiableOn_discInvolution ha) (mapsTo_discInvolution ha)
  refine ⟨aestronglyMeasurable_bergmanMeasure α hfa.continuousOn, ?_⟩
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  set m : ℝ := ((1 - ‖a‖ ^ 2) / 4) ^ (α + 2)
  have hm0 : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  have h : ENNReal.ofReal m * ∫⁻ z, ‖f (discInvolution a z)‖ₑ ∂bergmanMeasure α ≤
      ∫⁻ z, ‖f z‖ₑ ∂bergmanMeasure α := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_bergmanMeasure_comp_discInvolution ha α fun z ↦ ‖f z‖ₑ]
    refine lintegral_mono_ae ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ?_)
    have hz1 := (mem_ball_zero_iff.1 hz).le
    have hD : 0 < ‖1 - conj a * z‖ := norm_pos_iff.2 <|
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 ha
    have hD2 : ‖1 - conj a * z‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_conj]
      linarith [(mul_le_of_le_one_left (norm_nonneg z) ha.le).trans hz1]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    exact div_le_div_of_nonneg_left hA.le (pow_pos hD 2) (by nlinarith)
  exact lt_top_iff_ne_top.2 fun htop ↦ by
    rw [htop, ENNReal.mul_top (by simpa using hm0)] at h
    exact hfi.2.ne (top_unique h)

/-- The kernel transforms under `discInvolution a`. -/
private theorem jacobian_smul_bergmanKernel (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (α : ℝ) :
    ((((1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ (α + 2) : ℝ) : ℂ) *
        bergmanKernel α a (discInvolution a z) = (1 - conj a * z) ^ (-((α : ℂ) + 2)) := by
  set s : ℂ := (α : ℂ) + 2 with hs
  set u : ℂ := 1 - conj a * z with hu
  set v : ℂ := 1 - a * conj z with hv
  have hA := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hure : 0 < u.re := by
    rw [hu, mul_comm]
    exact one_sub_mul_conj_re_pos hz.le ha
  have hvu : conj u = v := by simp [hu, hv]
  have hvre : 0 < v.re := by rwa [← hvu, conj_re]
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hvre
  have hK : 1 - a * conj (discInvolution a z) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * v⁻¹ := by
    have h1 : conj (discInvolution a z) = (conj a - conj z) / v := by
      simp [discInvolution, hv, mul_comm]
    rw [h1, ← TauCeti.one_sub_mul_conj_eq_ofReal, ← div_eq_mul_inv, eq_div_iff hv0, sub_mul,
      mul_assoc, div_mul_cancel₀ _ hv0, hv]
    ring
  have hsplit : (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * v⁻¹) ^ (-s) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ (-s) * v ^ s := by
    rw [mul_cpow (by rw [arg_ofReal_of_nonneg hA.le, zero_add]; exact
      ⟨neg_pi_lt_arg _, arg_le_pi _⟩), inv_cpow _ _ (arg_ne_pi_of_re_pos hvre), cpow_neg v,
      inv_inv]
  have huv : (((‖u‖ ^ 2) ^ (α + 2) : ℝ) : ℂ) = u ^ s * v ^ s := by
    have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * v := by
      rw [← hvu, mul_conj']
      push_cast
      rfl
    have harg : u.arg + v.arg = 0 := by
      rw [← hvu, arg_conj, ite_eq_right (arg_ne_pi_of_re_pos hure), add_neg_cancel]
    rw [ofReal_cpow (sq_nonneg _), h1, show ((α + 2 : ℝ) : ℂ) = s by simp [hs],
      mul_cpow (by rw [harg]; exact ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩)]
  have hAs : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ hA.ne' (ofReal_eq_zero.1 h.1)
  have hvs : v ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ hv0 h.1
  rw [bergmanKernel, ← hs, hK, hsplit, Real.div_rpow hA.le (sq_nonneg _), ofReal_div, huv,
    ofReal_cpow hA.le, show ((α + 2 : ℝ) : ℂ) = s by simp [hs], cpow_neg, cpow_neg]
  field_simp

/-- **The reproducing formula** of the Bergman spaces of the disc: for `α > -1`, `f` holomorphic
in the disc and integrable for `bergmanMeasure α`, and `|w| < 1`,
`∫ f z conj (K(z, w)) dA_α z = f w`. -/
theorem integral_mul_conj_bergmanKernel (hα : -1 < α) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hfi : Integrable f (bergmanMeasure α)) (hw : ‖w‖ < 1) :
    ∫ z, f z * conj (bergmanKernel α z w) ∂bergmanMeasure α = f w := by
  set g : ℂ → ℂ := fun z ↦
    f (discInvolution w z) * (1 - conj w * z) ^ (-((α : ℂ) + 2)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine (hf.comp (differentiableOn_discInvolution hw) (mapsTo_discInvolution hw)).mul
      (DifferentiableOn.cpow_const (by fun_prop) fun z hz ↦ Or.inl ?_)
    rw [mul_comm]
    exact one_sub_mul_conj_re_pos (mem_ball_zero_iff.1 hz).le hw
  have hgi : Integrable g (bergmanMeasure α) := by
    refine ((integrable_comp_discInvolution hα hw hf hfi).norm.mul_const
      ((1 - ‖w‖) ^ (-(α + 2)))).mono'
        (aestronglyMeasurable_bergmanMeasure α hgd.continuousOn)
        ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ?_)
    rw [hg, norm_mul, mul_comm (conj w)]
    exact mul_le_mul_of_nonneg_left (norm_bergmanKernel_le (by linarith)
      (mem_ball_zero_iff.1 hz).le hw) (norm_nonneg _)
  have h := integral_bergmanMeasure_eq_apply_zero hα hgd hgi
  have h0 : g 0 = f w := by simp [hg]
  rw [← h0, ← h, ← integral_bergmanMeasure_comp_discInvolution hw α
    fun z ↦ f z * conj (bergmanKernel α z w)]
  refine integral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ?_)
  have hz1 := mem_ball_zero_iff.1 hz
  dsimp only
  rw [conj_bergmanKernel (mem_ball_zero_iff.1 (mapsTo_discInvolution hw hz)).le hw.le, real_smul,
    mul_left_comm, jacobian_smul_bergmanKernel hw hz1]

/-- The reproducing formula for `f ∈ A^1_α`: `∫ f z conj (K(z, w)) dA_α z = f w`, `α > -1`,
`|w| < 1`. -/
theorem MemBergman.integral_mul_conj_bergmanKernel (hf : MemBergman 1 α f) (hα : -1 < α)
    (hw : ‖w‖ < 1) : ∫ z, f z * conj (bergmanKernel α z w) ∂bergmanMeasure α = f w :=
  _root_.AnalysisToolkit.integral_mul_conj_bergmanKernel hα hf.differentiableOn
    (hf.integrable le_rfl) hw

/-- The kernel `K(·, w)` is bounded in the disc, hence in every `A^p_β`, for every `α`. -/
theorem memBergman_bergmanKernel (hw : ‖w‖ < 1) (α : ℝ) (p : ℝ≥0∞) (β : ℝ) :
    MemBergman p β fun z ↦ bergmanKernel α z w := by
  have hc : ContinuousOn (fun z ↦ bergmanKernel α z w) (closedBall 0 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using (diffContOnCl_bergmanKernel hw α).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  exact memBergman_of_norm_le (differentiableOn_bergmanKernel hw α)
    (fun z hz ↦ hM z (ball_subset_closedBall hz)) p β

/-- `‖K(·, w)‖²_{2,α} = (1-|w|²)^{-(α+2)}`, `α > -1`. This is `K(w, w)`, see
`bergmanKernel_self`. -/
theorem bergmanNorm_two_sq_bergmanKernel (hα : -1 < α) (hw : ‖w‖ < 1) :
    bergmanNorm 2 α (fun z ↦ bergmanKernel α z w) ^ 2 =
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(α + 2))) := by
  have h2 := (memBergman_bergmanKernel hw α 2 α).memLp
  have h := integral_mul_conj_bergmanKernel hα (differentiableOn_bergmanKernel hw α)
    (h2.integrable one_le_two) hw
  simp only [mul_conj'] at h
  rw [bergmanKernel_self hw.le] at h
  have h' : ∫ z, ‖bergmanKernel α z w‖ ^ 2 ∂bergmanMeasure α = (1 - ‖w‖ ^ 2) ^ (-(α + 2)) := by
    apply ofReal_injective
    rw [← h, ← integral_complex_ofReal]
    simp [ofReal_pow]
  rw [bergmanNorm, h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hI : 0 ≤ ∫ z, ‖bergmanKernel α z w‖ ^ 2 ∂bergmanMeasure α :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hI _), ← Real.rpow_two, ← Real.rpow_mul hI,
    inv_mul_cancel₀ (two_ne_zero' ℝ), Real.rpow_one, h']

/-! ## The bridge to the weighted Bergman spaces of Tau Ceti -/

/-- `bergmanMeasure α`, `α > -1`, is a Bergman measure of the unit disc in the sense of Tau Ceti:
`A²_α` is `TauCeti.weightedBergmanSpace ℂ 𝔻 (bergmanMeasure α)`. -/
theorem isBergmanMeasure_bergmanMeasure (hα : -1 < α) :
    TauCeti.IsBergmanMeasure ⟨ball 0 1, isOpen_ball⟩ (bergmanMeasure α) := by
  have hpos (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)
  refine TauCeti.isBergmanMeasure_weightedAreaMeasure (U := ⟨ball 0 1, isOpen_ball⟩)
    (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop)
      fun z hz ↦ Or.inl (hpos z hz).ne')) fun z hz ↦ ?_
  exact mul_pos (div_pos (by linarith) Real.pi_pos) (Real.rpow_pos_of_pos (hpos z hz) _)

/-- `A²_α`, `α > -1`, consists of the representatives of the elements of the weighted Bergman space
of Tau Ceti for `bergmanMeasure α`. -/
theorem memBergman_two_iff_exists_representative (hα : -1 < α) :
    MemBergman 2 α f ↔ ∃ u : TauCeti.weightedBergmanSpace ℂ ⟨ball 0 1, isOpen_ball⟩
      (bergmanMeasure α), EqOn f (TauCeti.WeightedBergmanSpace.representative u) (ball 0 1) := by
  have := isBergmanMeasure_bergmanMeasure hα
  constructor
  · intro hf
    exact ⟨TauCeti.WeightedBergmanSpace.of f hf.differentiableOn hf.memLp,
      fun z hz ↦ (TauCeti.WeightedBergmanSpace.representative_of (U := ⟨ball 0 1, isOpen_ball⟩)
        f hf.differentiableOn hf.memLp hz).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨(TauCeti.WeightedBergmanSpace.differentiableOn_representative u).congr
      fun z hz ↦ hu hz, ?_⟩
    rw [bergmanNorm_congr hu, bergmanNorm, TauCeti.WeightedBergmanSpace.eLpNorm_representative]
    exact ENNReal.ofReal_lt_top

/-- The norm of `A²_α` of the representative of an element of the weighted Bergman space of Tau Ceti
for `bergmanMeasure α` is the norm of the element. -/
theorem bergmanNorm_two_representative (u : TauCeti.weightedBergmanSpace ℂ
    ⟨ball 0 1, isOpen_ball⟩ (bergmanMeasure α)) :
    bergmanNorm 2 α (TauCeti.WeightedBergmanSpace.representative u) = ‖u‖ₑ := by
  rw [bergmanNorm, TauCeti.WeightedBergmanSpace.eLpNorm_representative, ofReal_norm]

/-- A Bergman measure of the disc in the sense of Tau Ceti is not zero. -/
private theorem neg_one_lt_of_isBergmanMeasure
    (h : TauCeti.IsBergmanMeasure ⟨ball 0 1, isOpen_ball⟩ (bergmanMeasure α)) : -1 < α := by
  by_contra! hα
  obtain ⟨c, -, hc⟩ := h.exists_restrict_le_smul (closedBall 0 (1 / 2)) (isCompact_closedBall _ _)
    (closedBall_subset_ball (by norm_num))
  rw [bergmanMeasure_of_le_neg_one hα, smul_zero] at hc
  have h1 := hc univ
  have h2 : 0 < volume (closedBall (0 : ℂ) (1 / 2)) := measure_closedBall_pos _ _ (by norm_num)
  simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h1
  exact h2.not_ge h1

open TauCeti.WeightedBergmanSpace in
/-- **The reproducing kernel** of the weighted Bergman space of Tau Ceti for `bergmanMeasure α`,
`α > -1`, is `bergmanKernel α`. -/
theorem kernel_weightedBergmanSpace_bergmanMeasure
    [h : TauCeti.IsBergmanMeasure ⟨ball 0 1, isOpen_ball⟩ (bergmanMeasure α)]
    (z w : (⟨ball 0 1, isOpen_ball⟩ : Opens ℂ)) :
    RKHS.kernel (TauCeti.weightedBergmanSpace ℂ ⟨ball 0 1, isOpen_ball⟩ (bergmanMeasure α))
      z w 1 = bergmanKernel α z w := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.property
  have hα := neg_one_lt_of_isBergmanMeasure h
  have hd := differentiableOn_bergmanKernel hw α
  have h2 := (memBergman_bergmanKernel hw α 2 α).memLp
  set k := TauCeti.WeightedBergmanSpace.of (U := ⟨ball 0 1, isOpen_ball⟩) _ hd h2 with hk
  have hkk : k = RKHS.kerFun _ w 1 := by
    refine ext_inner_right ℂ fun u ↦ ?_
    have hu : MemLp (representative u) 2 (bergmanMeasure α) :=
      (Lp.memLp (u : Lp ℂ 2 (bergmanMeasure α))).ae_eq (coeFn_ae_eq_representative u)
    rw [kerFun_one_inner, ← integral_mul_conj_bergmanKernel hα
      (differentiableOn_representative u) (hu.integrable one_le_two) hw,
      Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_of (U := ⟨ball 0 1, isOpen_ball⟩) _ hd h2,
      coeFn_ae_eq_representative u] with x h1 h3
    rw [hk, h1, h3, RCLike.inner_apply]
  rw [← representative_kerFun, ← hkk]
  exact representative_of (U := ⟨ball 0 1, isOpen_ball⟩) _ hd h2
    z.property

end AnalysisToolkit
