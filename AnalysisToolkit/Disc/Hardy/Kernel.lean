/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.Hardy.Poisson
public import AnalysisToolkit.Disc.Hardy.RadialLimit
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Szegő and Poisson kernels and the functions of `H^p` of the disc

The reproducing kernel `k(z, w) = (1 - z w̄)⁻¹` of `H²`, `|w| < 1`, linear in the first variable:
its norm and the reproducing formula, on circles and with the radial limits. The functions of
`H^1` are the Poisson integrals of their radial limits.

## Main definitions

* `AnalysisToolkit.szegoKernel z w = (1 - z * conj w)⁻¹`.

## Main results

* `AnalysisToolkit.eqOn_diskFunction_reproducingKernel`: in the disc, `k(·, w)` is the function of
  `TauCeti.HardySpace.reproducingKernel w`.
* `AnalysisToolkit.hardyNorm_two_szegoKernel`: `‖k(·, w)‖_{H²} = (1 - |w|²)^{-1/2}`.
* `AnalysisToolkit.integral_radialLimit_mul_conj_szegoKernel`: `f(w) = ∫ f^* conj k(·, w)` for
  `f ∈ H^1`.
* `AnalysisToolkit.circleAverage_mul_conj_szegoKernel`: the same on the circles of radius `r < 1`.
* `AnalysisToolkit.MemHardy.circlePoissonIntegral_radialLimit`: `f` is the Poisson integral of
  `f^*`;
* `AnalysisToolkit.szegoKernel_self`, `conj_szegoKernel`, `hardyNorm_two_sq_szegoKernel`.

For `H²` seen on the circle, the Cauchy and Poisson formulas are
`TauCeti.HardySpace.diskFunction_eq_integral` and
`TauCeti.HardySpace.diskFunction_eq_integral_poissonKernel`.

**Provenance.** `MZPolynomials/{Defs,HardyKernels}.lean` of MR4289270 and
`ReverseCarleson/Hardy/Norm.lean` of MR3240999 (same author, Apache-2.0). Changed: the norm comes
from `TauCeti.HardySpace.norm_reproducingKernel`; the reproducing formula with the radial limits,
for `H^1`, is added. The two-sided estimates of the norm of `k_w` in `H^p` are not here.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real ComplexConjugate

open TauCeti (HardySpace)

namespace AnalysisToolkit

variable {f : ℂ → ℂ} {w : ℂ}

/-- The Szegő kernel `(1 - z * conj w)⁻¹`, linear in `z`, the reproducing kernel of the Hardy
space `H²` of the unit disc, for the norm with the normalized measure `dθ / 2π` of the circle. -/
def szegoKernel (z w : ℂ) : ℂ := (1 - z * conj w)⁻¹

/-- For `|w| < 1` the kernel `z ↦ k(z, w)` is holomorphic in the disc and continuous on its
closure. -/
theorem diffContOnCl_szegoKernel (hw : ‖w‖ < 1) :
    DiffContOnCl ℂ (fun z ↦ szegoKernel z w) (ball 0 1) := by
  refine DifferentiableOn.diffContOnCl (DifferentiableOn.inv (by fun_prop) fun z hz h ↦ ?_)
  rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff] at hz
  have h1 : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg w) hz).trans_lt hw
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

/-- `z ↦ k(z, w)` belongs to all the Hardy spaces, `|w| < 1`. -/
theorem memHardy_szegoKernel (hw : ‖w‖ < 1) (p : ℝ≥0∞) :
    MemHardy p (fun z ↦ szegoKernel z w) :=
  memHardy_of_diffContOnCl (diffContOnCl_szegoKernel hw) p

/-- In the disc, `z ↦ k(z, w)` is the holomorphic function given by Tau Ceti's reproducing kernel
of the Hardy space of the circle. -/
theorem eqOn_diskFunction_reproducingKernel (w : ball (0 : ℂ) 1) :
    EqOn (HardySpace.reproducingKernel w).diskFunction (fun z ↦ szegoKernel z w)
      (ball 0 1) := fun z hz ↦ by
  dsimp only
  rw [HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.1 hz), szegoKernel,
    mul_comm]

/-- The norm of the reproducing kernel: `‖k(·, w)‖_{H²} = (1 - |w|²)^{-1/2}`. -/
theorem hardyNorm_two_szegoKernel (hw : ‖w‖ < 1) :
    hardyNorm 2 (fun z ↦ szegoKernel z w) = ENNReal.ofReal (√(1 - ‖w‖ ^ 2))⁻¹ := by
  let a : ball (0 : ℂ) 1 := ⟨w, mem_ball_zero_iff.2 hw⟩
  rw [← hardyNorm_congr (eqOn_diskFunction_reproducingKernel a), hardyNorm_two_diskFunction,
    ← ofReal_norm, HardySpace.norm_reproducingKernel]

/-- On the diagonal the kernel is `k(w, w) = (1 - |w|²)⁻¹`. -/
theorem szegoKernel_self (w : ℂ) : szegoKernel w w = (((1 - ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [szegoKernel, TauCeti.one_sub_mul_conj_eq_ofReal, Complex.ofReal_inv]

/-- The kernel is hermitian: `conj (k(z, w)) = k(w, z)`. -/
theorem conj_szegoKernel (z w : ℂ) : conj (szegoKernel z w) = szegoKernel w z := by
  simp [szegoKernel, mul_comm]

/-- `‖k(·, w)‖²_{H²} = (1 - |w|²)⁻¹`, `|w| < 1`. This is `k(w, w)`, see `szegoKernel_self`. -/
theorem hardyNorm_two_sq_szegoKernel (hw : ‖w‖ < 1) :
    hardyNorm 2 (fun z ↦ szegoKernel z w) ^ 2 = ENNReal.ofReal (1 - ‖w‖ ^ 2)⁻¹ := by
  have hA : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  rw [hardyNorm_two_szegoKernel hw, ← ENNReal.ofReal_pow (by positivity), inv_pow,
    Real.sq_sqrt hA.le]

/-- Cauchy's formula as a pairing with `k(·, w)` on the unit circle: `g(w) = ∫ g conj k(·, w)`
for `g` holomorphic in the disc and continuous on its closure. -/
theorem integral_mul_conj_szegoKernel_of_diffContOnCl {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hw : ‖w‖ < 1) :
    ∫ t : UnitAddCircle, g (toCircle t) * conj (szegoKernel (toCircle t) w) ∂haarAddCircle =
      g w := by
  have h := integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z ↦ g z * conj (szegoKernel z w)) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  have hg' : DiffContOnCl ℂ g (ball 0 |(1 : ℝ)|) := by rwa [abs_one]
  have hw' : w ∈ ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one, mem_ball_zero_iff]
  rw [h, ← hg'.circleAverage_smul_div hw']
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ one_pos)
  have hc : conj z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hk : conj (szegoKernel z w) = z / (z - w) := by
    rw [szegoKernel, map_inv₀, map_sub, map_one, map_mul, Complex.conj_conj, hc, mul_comm,
      ← div_eq_mul_inv, one_sub_div hz0, inv_div]
  simp only [hk, sub_zero, smul_eq_mul, mul_comm]

/-- The reproducing formula on the circle of radius `r < 1`: for `f` holomorphic in the disc,
`∫₀^{2π} f(re^{iθ}) conj (k(re^{iθ}, w)) dθ / 2π = f(r² w)`. -/
theorem circleAverage_mul_conj_szegoKernel (hf : DifferentiableOn ℂ f (ball 0 1)) (hw : ‖w‖ < 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ f z * conj (szegoKernel z w)) 0 r = f (r ^ 2 * w) := by
  have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr.1]; exact hr.2
  have hg := diffContOnCl_comp_mul hf hr1
  have hrw : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hr1
  have h := integral_mul_conj_szegoKernel_of_diffContOnCl hg hrw
  have h' := integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z ↦ f z * conj (szegoKernel z w)) 0 r
  simp only [add_zero] at h'
  rw [← h', show (r : ℂ) ^ 2 * w = r * (r * w) by ring, ← h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [szegoKernel, map_mul, Complex.conj_ofReal]
  ring_nf

/-! ### Representation of `H^1` by the radial limits -/

/-- For `f ∈ H^1` and a continuous `k`, the integrals of `k t • f(r e^{2πit})` tend to the
integral of `k t • f^*(t)`. -/
private lemma tendsto_integral_smul_radialLimit (hf : MemHardy 1 f) {k : UnitAddCircle → ℂ}
    (hk : Continuous k) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle, k t • f (r * toCircle t) ∂haarAddCircle) (𝓝[<] 1)
      (𝓝 (∫ t, k t • radialLimit f t ∂haarAddCircle)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hi : Integrable (radialLimit f) haarAddCircle :=
    memLp_one_iff_integrable.1 (memLp_radialLimit hf)
  have hc (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : Continuous fun t ↦ k t • f (r * toCircle t) :=
    hk.smul (continuous_comp_mul_toCircle hf.differentiableOn.continuousOn hr)
  refine tendsto_integral_of_L1' _ ?_ ?_
  · filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
    exact (hc r hr).integrable_of_compactSpace
  · have h := ENNReal.Tendsto.const_mul
      (tendsto_eLpNorm_sub_radialLimit ENNReal.one_ne_top hf)
      (a := ENNReal.ofReal M) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := fun t ↦ f (r * toCircle t) - radialLimit f t)
      ((hc r hr).aestronglyMeasurable.sub
        (hk.aestronglyMeasurable.smul hi.aestronglyMeasurable)) (.of_forall fun t ↦ ?_) 1
    rw [Pi.sub_apply, Pi.smul_apply', ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM t (mem_univ t)) (norm_nonneg _)

/-- A function holomorphic in the disc is the radial limit of its dilations at each point. -/
private lemma tendsto_apply_mul (hf : DifferentiableOn ℂ f (ball 0 1)) (hw : ‖w‖ < 1) :
    Tendsto (fun r : ℝ ↦ f (r * w)) (𝓝[<] 1) (𝓝 (f w)) := by
  have hcont : ContinuousAt f w := (hf.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).continuousAt
  have h : Continuous fun r : ℝ ↦ (r : ℂ) * w := by fun_prop
  exact hcont.tendsto.comp (by
    simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))

/-- **The reproducing formula** of `H^p`, `p ≥ 1`: `f(w) = ∫ f^*(t) conj (k(e^{2πit}, w)) dt`,
where `f^*` are the radial limits of `f ∈ H^1`. -/
theorem integral_radialLimit_mul_conj_szegoKernel (hf : MemHardy 1 f) (hw : ‖w‖ < 1) :
    ∫ t : UnitAddCircle, radialLimit f t * conj (szegoKernel (toCircle t) w) ∂haarAddCircle =
      f w := by
  set k := fun t : UnitAddCircle ↦ conj (szegoKernel (toCircle t) w)
  have hk : Continuous k := Complex.continuous_conj.comp
    ((diffContOnCl_szegoKernel hw).continuousOn.comp_continuous
      (continuous_subtypeVal.comp continuous_toCircle) fun t ↦ by
        simp [closure_ball (0 : ℂ) one_ne_zero])
  have hlim := tendsto_integral_smul_radialLimit hf hk
  simp only [smul_eq_mul, mul_comm (k _)] at hlim
  refine tendsto_nhds_unique hlim ((tendsto_apply_mul hf.differentiableOn hw).congr' ?_)
  filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
  refine (integral_mul_conj_szegoKernel_of_diffContOnCl (g := fun z ↦ f (r * z))
    (diffContOnCl_comp_mul hf.differentiableOn ?_) hw).symm
  rw [Complex.norm_of_nonneg hr.1]
  exact hr.2

/-- **The Poisson representation** of `H^1`: a function `f ∈ H^1` is the Poisson integral of its
radial limits, `f(w) = ∫ P(w, e^{2πit}) f^*(t) dt` for `|w| < 1`. -/
theorem MemHardy.circlePoissonIntegral_radialLimit (hf : MemHardy 1 f) (hw : ‖w‖ < 1) :
    circlePoissonIntegral (radialLimit f) w = f w := by
  have hk : Continuous fun t : UnitAddCircle ↦ (poissonKernel 0 w (toCircle t) : ℂ) :=
    Complex.continuous_ofReal.comp (TauCeti.continuous_poissonKernel_toCircle hw)
  have hlim := tendsto_integral_smul_radialLimit hf hk
  simp only [Complex.coe_smul] at hlim
  refine tendsto_nhds_unique hlim ((tendsto_apply_mul hf.differentiableOn hw).congr' ?_)
  filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
  have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr.1]; exact hr.2
  have h := (diffContOnCl_comp_mul hf.differentiableOn hr1).circleAverage_poissonKernel_smul
    (mem_ball_zero_iff.2 hw)
  rw [← h, ← integral_haarAddCircle_comp_toCircle (T := 1)]
  simp

end AnalysisToolkit
