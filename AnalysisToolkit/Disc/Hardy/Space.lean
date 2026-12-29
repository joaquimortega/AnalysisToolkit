/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.Hardy.RadialLimit
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# The Hardy spaces of the unit disc as spaces of functions

## Main results

* sums and products: `AnalysisToolkit.hardyNorm_add_le` (`1 ≤ p`), `MemHardy.add`, `MemHardy.sub`,
  `MemHardy.neg`, `MemHardy.congr`, `memHardy_const`, `memHardy_polynomial`, `MemHardy.mul`
  (by a function of `H^∞`) and `memHardy_top_iff`;
* `AnalysisToolkit.MemHardy.norm_rpow_mul_le`: `|f(z)|^p (1 - |z|²) ≤ ‖f‖_p^p`, and
  `eNorm_apply_le_mul_hardyNorm`: `|f(a)| ≤ (1 - |a|²)^{-1/p} ‖f‖_p`, `p ≠ 0`;
* `AnalysisToolkit.exists_memHardy_tendsto_hardyNorm_sub`: `H^p` is complete, every `p`;
* `AnalysisToolkit.tendsto_hardyNorm_sub_dilate`: the dilations converge in `H^p`, `p < ∞`;
* `AnalysisToolkit.exists_polynomial_hardyNorm_sub_lt`: the polynomials are dense in `H^p`,
  `p < ∞`;
* `AnalysisToolkit.MemHardy.ae_radialLimit_ne_zero`: the radial limits of `f ≠ 0` vanish only on a
  null set, `0 < p ≤ ∞` (from the theorem of the brothers Riesz of Tau Ceti);
* `AnalysisToolkit.MemHardy.eqOn_of_radialLimit_ae_eq`: uniqueness from the radial limits,
  `0 < p ≤ ∞`.

**Provenance.** Written for this library; the proof of completeness follows the one for the
Bergman spaces in `ContractiveHardy/Bergman/Basic.lean` of MR3858278 (same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

open TauCeti (HardySpace)

namespace AnalysisToolkit

variable {f g : ℂ → ℂ} {p : ℝ≥0∞}

/-! ### Sums and products -/

/-- `‖-f‖_p = ‖f‖_p`. -/
@[simp]
theorem hardyNorm_neg (f : ℂ → ℂ) (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ -f z) = hardyNorm p f := by
  simpa using hardyNorm_const_mul (-1) f p

/-- The triangle inequality for the Hardy norm, `1 ≤ p ≤ ∞`. -/
theorem hardyNorm_add_le (hp : 1 ≤ p) (f g : ℂ → ℂ) :
    hardyNorm p (fun z ↦ f z + g z) ≤ hardyNorm p f + hardyNorm p g :=
  iSup₂_le fun _ hr ↦ (eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_circle_le_hardyNorm p f hr) (eLpNorm_circle_le_hardyNorm p g hr))

/-- The quasi-triangle inequality for the Hardy norm, for every `p`. -/
theorem hardyNorm_add_le_LpAddConst (p : ℝ≥0∞) (f g : ℂ → ℂ) :
    hardyNorm p (fun z ↦ f z + g z) ≤
      ENNReal.LpAddConst p * (hardyNorm p f + hardyNorm p g) :=
  iSup₂_le fun _ hr ↦ (eLpNorm_add_le' p).trans (mul_le_mul_right
    (add_le_add (eLpNorm_circle_le_hardyNorm p f hr) (eLpNorm_circle_le_hardyNorm p g hr)) _)

/-- Membership in `H^p` depends only on the values in the disc. -/
theorem MemHardy.congr (hf : MemHardy p f) (h : EqOn f g (ball 0 1)) : MemHardy p g :=
  ⟨hf.differentiableOn.congr h.symm, hardyNorm_congr h p ▸ hf.hardyNorm_lt_top⟩

/-- `H^p` is closed under negation. -/
theorem MemHardy.neg (hf : MemHardy p f) : MemHardy p (fun z ↦ -f z) :=
  ⟨hf.differentiableOn.neg, hardyNorm_neg f p ▸ hf.hardyNorm_lt_top⟩

/-- `H^p` is closed under sums. -/
theorem MemHardy.add (hf : MemHardy p f) (hg : MemHardy p g) :
    MemHardy p (fun z ↦ f z + g z) :=
  ⟨hf.differentiableOn.add hg.differentiableOn, (hardyNorm_add_le_LpAddConst p f g).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.2 ⟨hf.hardyNorm_lt_top, hg.hardyNorm_lt_top⟩))⟩

/-- `H^p` is closed under differences. -/
theorem MemHardy.sub (hf : MemHardy p f) (hg : MemHardy p g) :
    MemHardy p (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The constants belong to all the Hardy spaces. -/
theorem memHardy_const (c : ℂ) (p : ℝ≥0∞) : MemHardy p (fun _ ↦ c) :=
  memHardy_of_diffContOnCl diffContOnCl_const p

/-- The polynomials belong to all the Hardy spaces. -/
theorem memHardy_polynomial (P : Polynomial ℂ) (p : ℝ≥0∞) : MemHardy p (fun z ↦ P.eval z) :=
  memHardy_of_diffContOnCl P.differentiable.diffContOnCl p

/-- `‖f g‖_p ≤ ‖g‖_∞ ‖f‖_p` for `g` continuous in the disc. -/
theorem hardyNorm_mul_le (hg : ContinuousOn g (ball 0 1)) (f : ℂ → ℂ) (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ f z * g z) ≤ hardyNorm ∞ g * hardyNorm p f := by
  refine iSup₂_le fun r hr ↦ ?_
  have h := (continuous_comp_mul_toCircle hg (Ioo_subset_Ico_self hr)).aestronglyMeasurable
    (μ := haarAddCircle)
  refine le_trans (le_of_eq ?_) ((eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (p := p)
    (f := fun t : UnitAddCircle ↦ f (r * toCircle t)) h).trans (mul_le_mul'
      (eLpNorm_circle_le_hardyNorm ∞ g hr) (eLpNorm_circle_le_hardyNorm p f hr)))
  congr 1
  funext t
  simp [mul_comm]

/-- The product of a function of `H^p` and a function of `H^∞` belongs to `H^p`. -/
theorem MemHardy.mul (hf : MemHardy p f) (hg : MemHardy ∞ g) :
    MemHardy p (fun z ↦ f z * g z) :=
  ⟨hf.differentiableOn.mul hg.differentiableOn,
    (hardyNorm_mul_le hg.differentiableOn.continuousOn f p).trans_lt
      (ENNReal.mul_lt_top hg.hardyNorm_lt_top hf.hardyNorm_lt_top)⟩

/-- `H^∞` consists of the bounded holomorphic functions of the disc. -/
theorem memHardy_top_iff : MemHardy ∞ f ↔ DifferentiableOn ℂ f (ball 0 1) ∧
    ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M := by
  refine ⟨fun h ↦ ⟨h.differentiableOn, (hardyNorm ∞ f).toReal, fun z hz ↦ ?_⟩,
    fun ⟨h, M, hM⟩ ↦ ⟨h, (hardyNorm_le_of_norm_le h.continuousOn hM ∞).trans_lt
      ENNReal.ofReal_lt_top⟩⟩
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h.hardyNorm_lt_top.ne ((le_biSup (fun z ↦ ‖f z‖ₑ) hz).trans_eq
    (hardyNorm_top h.differentiableOn.continuousOn).symm)

/-! ### Point evaluations -/

/-- **The point evaluations** of `H^p`, `0 < p < ∞`: `|f(z)|^p (1 - |z|²) ≤ ‖f‖_p^p` for
`|z| < 1`. For `p = 0` and `p = ∞` the exponent `p.toReal` is `0` and the statement is trivial; the
form with `p = ∞` is `eNorm_apply_le_mul_hardyNorm`. -/
theorem MemHardy.norm_rpow_mul_le (hf : MemHardy p f) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ ^ p.toReal * (1 - ‖z‖ ^ 2) ≤ (hardyNorm p f).toReal ^ p.toReal := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  replace hz := mem_ball_zero_iff.2 hz
  have hq := ENNReal.toReal_pos hp0 hp
  have hfq : MemHardy (ENNReal.ofReal p.toReal) f := by rwa [ENNReal.ofReal_toReal hp]
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · rw [hf0 hz, Pi.zero_apply, norm_zero, Real.zero_rpow hq.ne', zero_mul]
    positivity
  obtain ⟨B, g, G, -, hB, -, -, hfg, -, hG, -, hg, hGf⟩ := exists_riesz_factorization hq hfq hf0
  rw [ENNReal.ofReal_toReal hp] at hGf
  have e : (hardyNorm 2 G).toReal ^ 2 = (hardyNorm p f).toReal ^ p.toReal := by
    rw [← ENNReal.toReal_pow, hGf, ENNReal.toReal_rpow]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_)
    (e ▸ hG.norm_sq_mul_le (mem_ball_zero_iff.1 hz))
  · have h1 : ‖f z‖ ≤ ‖G z‖ ^ (2 / p.toReal) := by
      rw [hfg z hz, norm_mul, ← hg z hz]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB z hz)
    refine (Real.rpow_le_rpow (norm_nonneg _) h1 hq.le).trans_eq ?_
    rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hq.ne', Real.rpow_two]
  · rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z]

/-- **The pointwise estimate** `|f(a)| ≤ (1-|a|²)^{-1/p} ‖f‖_p`, for `0 < p ≤ ∞`, `f` holomorphic in
the disc and `|a| < 1`. It fails for `p = 0`. -/
theorem eNorm_apply_le_mul_hardyNorm (hp0 : p ≠ 0) (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ}
    (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ≤ ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (-(1 / p.toReal))) * hardyNorm p f := by
  have hA : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [hardyNorm_top hf.continuousOn]
    simpa using le_biSup (fun z ↦ ‖f z‖ₑ) (mem_ball_zero_iff.2 ha)
  have hq := ENNReal.toReal_pos hp0 hp
  have hc := Real.rpow_pos_of_pos hA (-(1 / p.toReal))
  rcases eq_or_ne (hardyNorm p f) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (by simpa using hc)]
    exact le_top
  have h := (MemHardy.mk hf hfin.lt_top).norm_rpow_mul_le ha
  rw [← le_div_iff₀ hA] at h
  have h2 := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 hq.le)
  rw [Real.rpow_rpow_inv (norm_nonneg _) hq.ne', Real.div_rpow (by positivity) hA.le,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne', div_eq_mul_inv, ← Real.rpow_neg hA.le,
    mul_comm, ← one_div] at h2
  refine (ofReal_norm (f a)).symm.le.trans ((ENNReal.ofReal_le_ofReal h2).trans_eq ?_)
  rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hfin]

/-! ### Completeness -/

/-- On a smaller disc the values of a function of `H^p`, `p ≠ 0`, are bounded by a multiple of
its norm. -/
private lemma exists_eNorm_le_mul_hardyNorm (hp : p ≠ 0) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℂ → ℂ, MemHardy p f → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖f z‖ₑ ≤ C * hardyNorm p f := by
  have hR2 : 0 < 1 - R ^ 2 := sub_pos.2 (pow_lt_one₀ hR0 hR two_ne_zero)
  refine ⟨ENNReal.ofReal ((1 - R ^ 2) ^ (-(1 / p.toReal))), ENNReal.ofReal_ne_top,
    fun f hf z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
  refine (eNorm_apply_le_mul_hardyNorm hp hf.differentiableOn (hzR.trans_lt hR)).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR2 ?_ ?_)) _)
  · nlinarith [norm_nonneg z]
  · exact neg_nonpos.2 (one_div_nonneg.2 ENNReal.toReal_nonneg)

/-- A sequence of `H^p` which is Cauchy for the norm converges at every point of the disc, and
the limit is holomorphic. -/
private lemma exists_differentiableOn_tendsto_of_hardyNorm (hp : p ≠ 0) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MemHardy p (F n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      hardyNorm p (fun z ↦ F m z - F n z) < ε) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
  have huc (R : ℝ) (hR0 : 0 ≤ R) (hR : R < 1) : UniformCauchySeqOn F atTop (closedBall 0 R) := by
    obtain ⟨C, hC, h⟩ := exists_eNorm_le_mul_hardyNorm hp hR0 hR
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨d, hd0, hd⟩ := ENNReal.exists_pos_mul_lt hC (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨N, hN⟩ := hc d hd0
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have h' := ((h _ ((hF m).sub (hF n)) z hz).trans
      (mul_le_mul_right (hN m hm n hn).le C)).trans_lt (by rwa [mul_comm])
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε, ← dist_eq_norm] at h'
  set f : ℂ → ℂ := fun z ↦ limUnder atTop fun n ↦ F n z
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((huc ‖z‖ (norm_nonneg z) hz).cauchySeq (mem_closedBall_zero_iff.2 le_rfl)))
  refine ⟨f, TendstoLocallyUniformlyOn.differentiableOn (F := F) (φ := atTop) ?_
    (.of_forall fun n ↦ (hF n).differentiableOn) isOpen_ball, hlim⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK hKc
  obtain ⟨R, hR, hKR⟩ := exists_lt_subset_ball hKc.isClosed hK
  have hR' : max R 0 < 1 := max_lt hR one_pos
  have hsub : K ⊆ closedBall (0 : ℂ) (max R 0) :=
    hKR.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))
  refine ((huc _ (le_max_right _ _) hR').tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_).mono hsub
  exact hlim z (closedBall_subset_ball hR' hz)

/-- **The Hardy spaces are complete**: a sequence of `H^p` which is Cauchy for the
norm converges in the norm to a function of `H^p`. (For `p = 0` the norm is `0`.) -/
theorem exists_memHardy_tendsto_hardyNorm_sub {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MemHardy p (F n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      hardyNorm p (fun z ↦ F m z - F n z) < ε) :
    ∃ f : ℂ → ℂ, MemHardy p f ∧
      Tendsto (fun n ↦ hardyNorm p (fun z ↦ F n z - f z)) atTop (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨fun _ ↦ 0, memHardy_const 0 0, ?_⟩
    simp only [sub_zero, hardyNorm_exponent_zero (hF _).differentiableOn.continuousOn,
      tendsto_const_nhds]
  obtain ⟨f, hfd, hlim⟩ := exists_differentiableOn_tendsto_of_hardyNorm hp hF hc
  have hfatou (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, hardyNorm p (fun z ↦ F n z - f z) ≤ ε := by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn ↦ iSup₂_le fun r hr ↦ ?_⟩
    have hr' := Ioo_subset_Ico_self hr
    have hm (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) :
        AEStronglyMeasurable (fun t : UnitAddCircle ↦ g (r * toCircle t)) haarAddCircle :=
      (continuous_comp_mul_toCircle hg.continuousOn hr').aestronglyMeasurable
    have hFd (m : ℕ) := (hF m).differentiableOn
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun m (t : UnitAddCircle) ↦ F n (r * toCircle t) - F m (r * toCircle t))
      (fun m ↦ hm _ ((hFd n).sub (hFd m))) _ (hm _ ((hFd n).sub hfd))
      (.of_forall fun t ↦ (hlim _ (mul_toCircle_mem_ball hr' t)).const_sub _)).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    exact (eventually_ge_atTop N).mono fun m hm ↦
      (eLpNorm_circle_le_hardyNorm p (fun z ↦ F n z - F m z) hr).trans (hN n hn m hm).le
  refine ⟨f, ?_, ENNReal.tendsto_atTop_zero.2 hfatou⟩
  obtain ⟨N, hN⟩ := hfatou 1 one_pos
  have h : MemHardy p (fun z ↦ F N z - f z) :=
    ⟨(hF N).differentiableOn.sub hfd, (hN N le_rfl).trans_lt ENNReal.one_lt_top⟩
  exact ((hF N).sub h).congr fun z _ ↦ sub_sub_cancel _ _

/-! ### Dilations and density of the polynomials -/

/-- **The dilations converge in `H^p`**: `‖f - f(r ·)‖_p → 0` as `r → 1⁻`, `p < ∞`. -/
theorem tendsto_hardyNorm_sub_dilate (hp : p ≠ ∞) (hf : MemHardy p f) :
    Tendsto (fun r : ℝ ↦ hardyNorm p (fun z ↦ f z - f (r * z))) (𝓝[<] 1) (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
    have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr.1]; exact hr.2
    exact (hardyNorm_exponent_zero (hf.differentiableOn.sub
      (diffContOnCl_comp_mul hf.differentiableOn hr1).differentiableOn).continuousOn).symm
  refine (tendsto_eLpNorm_sub_radialLimit hp hf).congr' ?_
  filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
  have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr.1]; exact hr.2
  have h : MemHardy p (fun z ↦ f z - f (r * z)) :=
    hf.sub (memHardy_of_diffContOnCl (diffContOnCl_comp_mul hf.differentiableOn hr1) p)
  rw [← eLpNorm_radialLimit h]
  refine (eLpNorm_sub_comm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (radialLimit f) p
    haarAddCircle).trans (eLpNorm_congr_ae ?_)
  filter_upwards [ae_tendsto_radialLimit hp0 hf] with t ht
  refine (Tendsto.limUnder_eq (ht.sub ?_)).symm
  have hcont : ContinuousAt f (r * toCircle t) :=
    (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mul_toCircle_mem_ball hr t))).continuousAt
  have h1 : Continuous fun s : ℝ ↦ (r : ℂ) * (s * toCircle t) := by fun_prop
  exact hcont.tendsto.comp (by
    simpa using (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))

/-- **The polynomials are dense in `H^p`**, `p < ∞`. -/
theorem exists_polynomial_hardyNorm_sub_lt (hp : p ≠ ∞) (hf : MemHardy p f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, hardyNorm p (fun z ↦ f z - P.eval z) < ε := by
  have hfd := hf.differentiableOn
  obtain ⟨ρ, -, hρ, hρ1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hρ1' : Tendsto ρ atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ1, .of_forall fun n ↦ (hρ n).2⟩
  choose P hP using fun n : ℕ ↦ exists_polynomial_norm_dilate_sub_le hfd
    (Ioo_subset_Ico_self (hρ n)) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  set A := fun n ↦ hardyNorm p (fun z ↦ f z - f (ρ n * z))
  set B := fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))
  have hle (n : ℕ) : hardyNorm p (fun z ↦ f z - (P n).eval z) ≤
      ENNReal.LpAddConst p * (A n + B n) := by
    have hd : DifferentiableOn ℂ (fun z ↦ f (ρ n * z)) (ball 0 1) :=
      (diffContOnCl_comp_mul hfd (by
        rw [Complex.norm_of_nonneg (hρ n).1.le]; exact (hρ n).2)).differentiableOn
    have h := hardyNorm_le_of_norm_le (f := fun z ↦ f (ρ n * z) - (P n).eval z)
      (hd.sub (P n).differentiable.differentiableOn).continuousOn (hP n) p
    refine le_trans (le_of_eq_of_le (congrArg (hardyNorm p) ?_) (hardyNorm_add_le_LpAddConst p _ _))
      (mul_le_mul_right (add_le_add le_rfl h) _)
    funext z
    exact (sub_add_sub_cancel _ _ _).symm
  have hlim : Tendsto (fun n ↦ ENNReal.LpAddConst p * (A n + B n)) atTop (𝓝 0) := by
    have hB : Tendsto B atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at h
    have h := ENNReal.Tendsto.const_mul (((tendsto_hardyNorm_sub_dilate hp hf).comp hρ1').add
      hB) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    rwa [add_zero, mul_zero] at h
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨P n, (hle n).trans_lt hn⟩

/-! ### The zeros of the radial limits -/

/-- The radial limits of a function of `H²` that does not vanish identically are different from
zero almost everywhere. -/
private lemma ae_radialLimit_ne_zero_two (hf : MemHardy 2 f) (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∀ᵐ t : UnitAddCircle ∂haarAddCircle, radialLimit f t ≠ 0 := by
  obtain ⟨x, hx⟩ := hf.exists_eqOn_diskFunction
  have hx0 : x ≠ 0 := by
    intro h
    refine hf0 ((hardyNorm_eq_zero_iff two_ne_zero hf.differentiableOn).1 ?_)
    rw [hardyNorm_congr hx, hardyNorm_two_diskFunction]
    rw [h, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  filter_upwards [radialLimit_diskFunction_ae_eq x, HardySpace.ae_ne_zero hx0] with t h1 h2
  rwa [radialLimit_congr hx, h1]

/-- The radial limits of a function `f ∈ H^p`, `0 < p ≤ ∞`, that does not vanish identically are
different from zero almost everywhere. -/
theorem MemHardy.ae_radialLimit_ne_zero (hf : MemHardy p f) (hp : p ≠ 0)
    (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∀ᵐ t : UnitAddCircle ∂haarAddCircle, radialLimit f t ≠ 0 := by
  set s := min p 1
  have hs0 : s ≠ 0 := (lt_min (pos_iff_ne_zero.2 hp) one_pos).ne'
  have hs : s ≠ ∞ := ((min_le_right p 1).trans_lt ENNReal.one_lt_top).ne
  have hq := ENNReal.toReal_pos hs0 hs
  have hfq : MemHardy (ENNReal.ofReal s.toReal) f := by
    rw [ENNReal.ofReal_toReal hs]
    exact hf.mono_exponent (min_le_left p 1)
  obtain ⟨B, g, G, hBd, hB, hg, -, hfg, -, hG, hG0, hgG, -⟩ :=
    exists_riesz_factorization hq hfq hf0
  have hBm : MemHardy 2 B :=
    ⟨hBd, (hardyNorm_le_of_norm_le hBd.continuousOn hB 2).trans_lt ENNReal.ofReal_lt_top⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hB0 : ¬ EqOn B 0 (ball 0 1) := fun h ↦ hf0 fun z hz ↦ by
    rw [hfg z hz, h hz, Pi.zero_apply, zero_mul]
  have hG0' : ¬ EqOn G 0 (ball 0 1) := fun h ↦ hG0 0 h0 (h h0)
  have hq0 : ENNReal.ofReal s.toReal ≠ 0 := by simpa using hq
  filter_upwards [ae_radialLimit_ne_zero_two hBm hB0, ae_radialLimit_ne_zero_two hG hG0',
    ae_tendsto_radialLimit two_ne_zero hBm, ae_tendsto_radialLimit two_ne_zero hG,
    ae_tendsto_radialLimit hq0 hg] with t hB1 hG1 htB htG htg
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 :=
    Filter.Eventually.mono (Ico_mem_nhdsLT one_pos) fun r hr ↦ mul_toCircle_mem_ball hr t
  have hf1 : radialLimit f t = radialLimit B t * radialLimit g t :=
    Tendsto.limUnder_eq ((htB.mul htg).congr' (hmem.mono fun r hr ↦ (hfg _ hr).symm))
  have hg1 : ‖radialLimit g t‖ = ‖radialLimit G t‖ ^ (2 / s.toReal) :=
    tendsto_nhds_unique htg.norm ((htG.norm.rpow_const (Or.inr (by positivity))).congr'
      (hmem.mono fun r hr ↦ (hgG _ hr).symm))
  rw [hf1]
  refine mul_ne_zero hB1 (norm_pos_iff.1 ?_)
  rw [hg1]
  exact Real.rpow_pos_of_pos (norm_pos_iff.2 hG1) _

/-- **Uniqueness from the radial limits**: two functions of `H^p`, `0 < p ≤ ∞`, with the same radial
limits almost everywhere are equal in the disc. -/
theorem MemHardy.eqOn_of_radialLimit_ae_eq (hf : MemHardy p f) (hg : MemHardy p g) (hp : p ≠ 0)
    (h : radialLimit f =ᵐ[haarAddCircle] radialLimit g) : EqOn f g (ball 0 1) := by
  by_contra hne
  have h0 : ¬ EqOn (fun z ↦ f z - g z) 0 (ball 0 1) := fun e ↦
    hne fun z hz ↦ sub_eq_zero.1 (e hz)
  have hF : ∀ᵐ _ : UnitAddCircle ∂haarAddCircle, False := by
    filter_upwards [(hf.sub hg).ae_radialLimit_ne_zero hp h0, h, ae_tendsto_radialLimit hp hf,
      ae_tendsto_radialLimit hp hg] with t h1 h ha hb
    exact h1 (((ha.sub hb).limUnder_eq).trans (sub_eq_zero.2 h))
  exact hF.exists.elim fun _ h ↦ h

end AnalysisToolkit
