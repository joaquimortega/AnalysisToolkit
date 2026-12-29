/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.Hardy.Basic
public import AnalysisToolkit.Disc.TaylorCoeff
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Taylor coefficients and the Hardy space `H²` of the disc

Parseval's identity `‖f‖_{H²}² = ∑ |a_n|²`, the relation with `TauCeti.HardySpace`, the point
evaluations and the approximation in `H²` by the Taylor polynomials. The Taylor coefficients
themselves are in `AnalysisToolkit.Disc.TaylorCoeff`.

## Main results

* `AnalysisToolkit.hasSum_norm_sq_taylorCoeff_circleAverage`, `hardyNorm_two_sq_eq_tsum`.
* `AnalysisToolkit.hardyNorm_two_diskFunction`, `MemHardy.exists_eqOn_diskFunction`: the functions
  of `H²` of the disc are the functions `TauCeti.HardySpace.diskFunction x`, with
  `‖f‖_{H²} = ‖x‖`.
* `AnalysisToolkit.MemHardy.norm_sq_mul_le`: `|f(z)|² (1 - |z|²) ≤ ‖f‖_{H²}²`.
* `AnalysisToolkit.tendsto_hardyNorm_sub_taylorPoly`.

**Provenance.** `ContractiveHardy/{Coefficients,Hardy/Basic}.lean` of MR3858278 (same author,
Apache-2.0); the statements with a given power series correspond to
`MZPolynomials/HardyKernels.lean` of MR4289270. Changed: the estimate of the point evaluations is
now deduced from `TauCeti.HardySpace.norm_diskFunction_le`.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

open TauCeti (HardySpace hardyBasis hardyBasis_repr)

public section

namespace AnalysisToolkit

variable {f g : ℂ → ℂ}

/-- Parseval's identity for an absolutely convergent Fourier series with frequencies in `ℕ`. -/
private lemma eLpNorm_two_sq_of_hasSum_fourier {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖)
    {g : C(UnitAddCircle, ℂ)} (hg : ∀ t, HasSum (fun n : ℕ ↦ c n * AddCircle.fourier n t) (g t)) :
    eLpNorm g 2 haarAddCircle ^ (2 : ℝ) = ∑' n, ENNReal.ofReal (‖c n‖ ^ 2) := by
  have hs : Summable fun n : ℕ ↦ c n • (AddCircle.fourier n : C(UnitAddCircle, ℂ)) :=
    Summable.of_norm (by simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using hc)
  have hsum : HasSum (fun n : ℕ ↦ c n • (AddCircle.fourier n : C(UnitAddCircle, ℂ))) g := by
    convert hs.hasSum
    ext t
    have h := hs.hasSum.map (ContinuousMap.evalCLM ℂ t) (ContinuousMap.evalCLM ℂ t).continuous
    exact (hg t).unique (by simpa [Function.comp_def] using h)
  set T := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := (1 : ℝ))) ℂ
  set e : ℕ → Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))) := fun n ↦ AddCircle.fourierLp 2 n
  have hon : Orthonormal ℂ e := (AddCircle.orthonormal_fourier (T := 1)).comp _ Nat.cast_injective
  have hL : HasSum (fun n ↦ c n • e n) (T g) := by
    simpa only [Function.comp_def, map_smul] using hsum.map T T.continuous
  have hsq : HasSum (fun n ↦ ‖c n‖ ^ 2) (‖T g‖ ^ 2) := by
    simpa only [norm_smul, hon.1, mul_one] using
      TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ)
        (fun m n hmn ↦ by simp [inner_smul_left, inner_smul_right, hon.2 hmn]) hL
  have hnorm : eLpNorm g 2 haarAddCircle = ENNReal.ofReal ‖T g‖ := by
    rw [ofReal_norm, Lp.eNorm_def]
    exact (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle g)).symm
  rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
    ← hsq.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg _) hsq.summable]

/-- `M_2(r, f)² = ∑ |a_n|² r^{2n}` for the norm `M_2(r, f)` on the circle of radius `r < 1`. -/
private lemma eLpNorm_two_circle_sq (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) 2 haarAddCircle ^ (2 : ℝ) =
      ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * (r ^ n) ^ 2) := by
  have hr' := hr
  have hnorm : ∀ n, ‖taylorCoeff f n * (r : ℂ) ^ n‖ = ‖taylorCoeff f n‖ * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr.1]
  have hc : Summable fun n ↦ ‖taylorCoeff f n * (r : ℂ) ^ n‖ :=
    (hasSum_taylorCoeff hf (by simpa using mul_toCircle_mem_ball hr' 0)).summable.norm
  have h := eLpNorm_two_sq_of_hasSum_fourier hc
    (g := ⟨_, continuous_comp_mul_toCircle hf.continuousOn hr'⟩) fun t ↦ by
      refine (hasSum_taylorCoeff hf (mul_toCircle_mem_ball hr' t)).congr_fun fun n ↦ ?_
      rw [AddCircle.fourier_apply, natCast_zsmul, toCircle_nsmul, Circle.coe_pow, mul_pow,
        mul_assoc]
  simpa only [ContinuousMap.coe_mk, hnorm, mul_pow] using h

/-- **Parseval's identity** on the circle of radius `r < 1`:
`∫₀^{2π} |f(re^{iθ})|² dθ / 2π = ∑ |a_n|² r^{2n}`. -/
theorem hasSum_norm_sq_taylorCoeff_circleAverage (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n ↦ ‖taylorCoeff f n‖ ^ 2 * (r ^ n) ^ 2)
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  have h := eLpNorm_two_circle_sq hf hr
  have h2 := eLpNorm_circle_rpow_eq_circleAverage two_pos
    (continuous_comp_mul_toCircle hf.continuousOn hr)
  simp only [ENNReal.ofReal_ofNat, Real.rpow_two] at h2
  rw [h2] at h
  have h0 (n : ℕ) : 0 ≤ ‖taylorCoeff f n‖ ^ 2 * (r ^ n) ^ 2 := by positivity
  have hA : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
  have hs := ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_ofReal (h0 _)] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs,
    ENNReal.ofReal_eq_ofReal_iff hA (tsum_nonneg h0)] at h
  exact h ▸ hs.hasSum

/-- Monotone convergence in the radius for a series with nonnegative terms. -/
private lemma iSup_tsum_mul_pow (a : ℕ → ℝ) :
    ⨆ r ∈ Ioo (0 : ℝ) 1, ∑' n, ENNReal.ofReal (a n * (r ^ n) ^ 2) =
      ∑' n, ENNReal.ofReal (a n) := by
  refine le_antisymm (iSup₂_le fun r hr ↦ tsum_le_tsum fun n ↦ ?_) ?_
  · have h1 : (r ^ n) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hr.1.le _) (pow_le_one₀ hr.1.le hr.2.le)
    obtain ha | ha := le_total 0 (a n)
    · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ha h1)
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))]
      exact zero_le
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h : Tendsto (fun r : ℝ ↦ ∑ n ∈ s, ENNReal.ofReal (a n * (r ^ n) ^ 2)) (𝓝[<] 1)
        (𝓝 (∑ n ∈ s, ENNReal.ofReal (a n))) := by
      refine tendsto_finsetSum _ fun n _ ↦ ENNReal.tendsto_ofReal ?_
      have hcont : Continuous fun r : ℝ ↦ a n * (r ^ n) ^ 2 := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact (sum_le_tsum s).trans (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      ∑' n, ENNReal.ofReal (a n * (r ^ n) ^ 2)) r hr)

/-- **Parseval's identity** for `H²`: `‖f‖_{H²}² = ∑ |a_n|²`. -/
theorem hardyNorm_two_sq_eq_tsum (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f ^ 2 = ∑' n, ‖taylorCoeff f n‖ₑ ^ 2 := by
  have h : hardyNorm 2 f ^ (2 : ℝ) = ⨆ r ∈ Ioo (0 : ℝ) 1,
      eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) 2 haarAddCircle ^ (2 : ℝ) := by
    simp only [hardyNorm, ← ENNReal.orderIsoRpow_apply 2 two_pos, OrderIso.map_iSup]
  have e (n : ℕ) : ‖taylorCoeff f n‖ₑ ^ 2 = ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← ENNReal.rpow_two, h, tsum_congr e, ← iSup_tsum_mul_pow]
  exact iSup_congr fun r ↦ iSup_congr fun hr ↦
    eLpNorm_two_circle_sq hf (Ioo_subset_Ico_self hr)

/-- `‖f‖_{H²} = (∑ |a_n|²)^{1/2}`. -/
theorem hardyNorm_two_eq_tsum (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f = (∑' n, ‖taylorCoeff f n‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← hardyNorm_two_sq_eq_tsum hf, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The `H²` norm of the sum of a power series: `‖∑ a_n z^n‖_{H²}² = ∑ |a_n|²`. -/
theorem hardyNorm_two_sq_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    hardyNorm 2 f ^ 2 = ∑' n, ‖a n‖ₑ ^ 2 := by
  simp only [hardyNorm_two_sq_eq_tsum (differentiableOn_of_hasSum h), taylorCoeff_eq_of_hasSum h]

/-! ### The relation with the Hardy space of the circle -/

/-- The Taylor coefficients of the holomorphic function given by `x ∈ H²` of the circle are the
Fourier coefficients of `x`. -/
theorem taylorCoeff_diskFunction (x : HardySpace) (n : ℕ) :
    taylorCoeff x.diskFunction n =
      AddCircle.fourierCoeff (x : Lp ℂ 2 (haarAddCircle (T := 1))) n :=
  taylorCoeff_eq_of_hasSum (fun _ hz ↦ x.hasSum_diskFunction (mem_ball_zero_iff.1 hz)) n

/-- The norm of the holomorphic function given by `x ∈ H²` of the circle is `‖x‖`. -/
theorem hardyNorm_two_diskFunction (x : HardySpace) : hardyNorm 2 x.diskFunction = ‖x‖ₑ := by
  have hd := x.differentiableOn_diskFunction
  have h := (tendsto_eLpNorm_circle hd 2).ennrpow_const 2
  have h' := ENNReal.tendsto_ofReal x.tendsto_circleAverage_norm_sq_diskFunction
  have e : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e] at h'
  refine ENNReal.rpow_left_injective two_ne_zero (tendsto_nhds_unique h (h'.congr' ?_))
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have h2 := eLpNorm_circle_rpow_eq_circleAverage two_pos
    (continuous_comp_mul_toCircle hd.continuousOn hr)
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using h2.symm

/-- The holomorphic function given by `x ∈ H²` of the circle belongs to `H²` of the disc. -/
theorem memHardy_diskFunction (x : HardySpace) : MemHardy 2 x.diskFunction :=
  ⟨x.differentiableOn_diskFunction, hardyNorm_two_diskFunction x ▸ eNorm_lt_top⟩

/-- The series `∑ |a_n|²` of a function of `H²` is finite. -/
private lemma tsum_eNorm_sq_taylorCoeff_ne_top (hf : MemHardy 2 f) :
    ∑' n, ‖taylorCoeff f n‖ₑ ^ 2 ≠ ∞ :=
  hardyNorm_two_sq_eq_tsum hf.differentiableOn ▸ ENNReal.pow_ne_top hf.hardyNorm_lt_top.ne

/-- The Taylor coefficients of a function of `H²` are square summable. -/
theorem MemHardy.summable_norm_sq_taylorCoeff (hf : MemHardy 2 f) :
    Summable fun n ↦ ‖taylorCoeff f n‖ ^ 2 :=
  (ENNReal.summable_toReal (tsum_eNorm_sq_taylorCoeff_ne_top hf)).congr fun n ↦ by
    rw [ENNReal.toReal_pow, toReal_eNorm]

/-- Every function of `H²` of the disc is the holomorphic function given by some `x ∈ H²` of the
circle. -/
theorem MemHardy.exists_eqOn_diskFunction (hf : MemHardy 2 f) :
    ∃ x : HardySpace, EqOn f x.diskFunction (ball 0 1) := by
  have ha : Memℓp (fun n ↦ taylorCoeff f n) 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf.summable_norm_sq_taylorCoeff
  refine ⟨hardyBasis.repr.symm ⟨_, ha⟩, fun z hz ↦ ?_⟩
  rw [HardySpace.diskFunction_hardyBasis_repr_symm]
  exact ((hasSum_taylorCoeff hf.differentiableOn hz).tsum_eq).symm

/-- The point evaluations of `H²`: `|f(z)|² (1 - |z|²) ≤ ‖f‖_{H²}²` for `|z| < 1`. -/
theorem MemHardy.norm_sq_mul_le (hf : MemHardy 2 f) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ (hardyNorm 2 f).toReal ^ 2 := by
  obtain ⟨x, hx⟩ := hf.exists_eqOn_diskFunction
  have h1 : 0 < 1 - ‖z‖ ^ 2 := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
  rw [hardyNorm_congr hx, hardyNorm_two_diskFunction, toReal_eNorm,
    hx (mem_ball_zero_iff.2 hz)]
  have h := pow_le_pow_left₀ (norm_nonneg _) (x.norm_diskFunction_le hz) 2
  rwa [div_pow, Real.sq_sqrt h1.le, le_div_iff₀ h1] at h

/-! ### The Taylor polynomials -/

/-- The Taylor polynomials do not increase the `H²` norm. -/
theorem hardyNorm_taylorPoly_le (hf : DifferentiableOn ℂ f (ball 0 1)) (N : ℕ) :
    hardyNorm 2 (fun z ↦ (taylorPoly f N).eval z) ≤ hardyNorm 2 f := by
  rw [hardyNorm_two_eq_tsum hf, hardyNorm_two_eq_tsum (taylorPoly f N).differentiableOn]
  refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun n ↦ ?_) (by norm_num)
  rw [taylorCoeff_eval, coeff_taylorPoly]
  split_ifs <;> simp

/-- The norm of the difference of `f` and its Taylor polynomial is a tail of the series. -/
private lemma hardyNorm_sub_taylorPoly (hf : DifferentiableOn ℂ f (ball 0 1)) (N : ℕ) :
    hardyNorm 2 (fun z ↦ f z - (taylorPoly f N).eval z) =
      (∑' k, ‖taylorCoeff f (k + N)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hc : ∀ n, taylorCoeff (fun z ↦ f z - (taylorPoly f N).eval z) n =
      if n < N then 0 else taylorCoeff f n := by
    refine taylorCoeff_eq_of_hasSum fun z hz ↦
      ((hasSum_taylorCoeff hf hz).sub (hasSum_coeff_mul_pow _ z)).congr_fun fun m ↦ ?_
    rw [coeff_taylorPoly]
    split_ifs <;> ring
  have hd : DifferentiableOn ℂ (fun z ↦ f z - (taylorPoly f N).eval z) (ball 0 1) :=
    hf.sub (taylorPoly f N).differentiableOn
  rw [hardyNorm_two_eq_tsum hd,
    ← Summable.sum_add_tsum_nat_add' (k := N) CompleteLattice.summable, Finset.sum_eq_zero,
    zero_add]
  · simp only [hc, ite_eq_right (not_lt.2 (Nat.le_add_left N _))]
  · intro n hn
    simp [hc, Finset.mem_range.1 hn]

/-- The difference of `f ∈ H²` and its Taylor polynomial is in `H²`. -/
theorem memHardy_sub_taylorPoly (hf : MemHardy 2 f) (N : ℕ) :
    MemHardy 2 (fun z ↦ f z - (taylorPoly f N).eval z) := by
  refine ⟨hf.differentiableOn.sub (taylorPoly f N).differentiableOn,
    lt_of_le_of_lt ?_ hf.hardyNorm_lt_top⟩
  rw [hardyNorm_sub_taylorPoly hf.differentiableOn, hardyNorm_two_eq_tsum hf.differentiableOn]
  exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective (add_left_injective N)
    fun n ↦ ‖taylorCoeff f n‖ₑ ^ 2) (by norm_num)

/-- The Taylor polynomials of `f ∈ H²` converge to `f` in `H²`. -/
theorem tendsto_hardyNorm_sub_taylorPoly (hf : MemHardy 2 f) :
    Tendsto (fun N ↦ hardyNorm 2 (fun z ↦ f z - (taylorPoly f N).eval z)) atTop (𝓝 0) := by
  have hfin := tsum_eNorm_sq_taylorCoeff_ne_top hf
  simp only [hardyNorm_sub_taylorPoly hf.differentiableOn]
  have h := (ENNReal.tendsto_sum_nat_add _ hfin).ennrpow_const (1 / 2 : ℝ)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

end AnalysisToolkit
