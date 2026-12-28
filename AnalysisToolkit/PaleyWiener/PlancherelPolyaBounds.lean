/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.ExpType
public import AnalysisToolkit.Sequences.Separated
import AnalysisToolkit.Complex.LocalEstimates
import AnalysisToolkit.PaleyWiener.PlancherelPolya

/-!
# Consequences of the Plancherel–Pólya inequality

For entire functions of exponential type at most `t` and every exponent `0 < p`.

## Main results

* `AnalysisToolkit.IsExpTypeLE.lintegral_enorm_rpow_strip_le`: the integral of `‖f‖ ^ p` over a
  horizontal strip.
* `AnalysisToolkit.IsExpTypeLE.enorm_rpow_le_lintegral`: the pointwise bound
  `‖f z‖ ^ p ≤ (2 e^{p |t| r} / (π r)) e^{p t |Im z|} ∫ ‖f x‖ ^ p dx`, for every `r > 0`.
* `AnalysisToolkit.eLpNorm_line_le_of_mem_paleyWienerLp`: the inequality on horizontal lines for
  the norms, `p = ∞` included.
* `AnalysisToolkit.eLpNorm_le_of_mem_paleyWienerLp`, `AnalysisToolkit.paleyWienerLp_mono_exponent`:
  `PW_t^p ⊆ PW_t^q` for `p ≤ q ≤ ∞`, with the norm inequality.
* `AnalysisToolkit.IsExpTypeLE.tsum_enorm_rpow_le_lintegral`,
  `AnalysisToolkit.IsExpTypeLE.tsum_enorm_deriv_rpow_le_lintegral`: the sums over a separated set of
  real points of `‖f‖ ^ p` and `‖f'‖ ^ p`; with `comp` in the name, for a separated family.
* `AnalysisToolkit.IsExpTypeLE.lintegral_enorm_deriv_rpow_le`,
  `AnalysisToolkit.deriv_mem_paleyWienerLp`: Bernstein's inequality (with a constant that is not
  sharp) in `PW_t^p`, `0 < p ≤ ∞`.

**Provenance.** New proofs of classical facts (R. P. Boas, *Entire functions*, Chapters 6 and 11).
They are needed for MR4802989 and MR5028029. The argument with disjoint discs for
separated sets is that of `DensitiesHarmonicMeasure/PaleyWiener.lean` (MR2277823, `p = 2`).
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Real

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {t p : ℝ}

omit [NormedSpace ℂ E] in
private theorem enorm_rpow_eq_ofReal (x : E) (hp : 0 ≤ p) :
    ‖x‖ₑ ^ p = ENNReal.ofReal (‖x‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-! ## Strips and the pointwise bound -/

/-- The integral of `‖f‖ ^ p` over the strip `{z | Im z ∈ (y - r, y + r)}` is at most
`2 r e^{p t |y|} e^{p |t| r} ∫ ‖f x‖ ^ p dx`. -/
theorem IsExpTypeLE.lintegral_enorm_rpow_strip_le (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) (y r : ℝ) :
    ∫⁻ z in im ⁻¹' Ioo (y - r) (y + r), ‖f z‖ₑ ^ p ≤
      ENNReal.ofReal (2 * r * Real.exp (p * |t| * r) * Real.exp (p * t * |y|)) *
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  rcases le_or_gt r 0 with hr | _
  · rw [Ioo_eq_empty (by linarith), preimage_empty, setLIntegral_empty]
    exact zero_le
  set I' := Ioo (y - r) (y + r)
  set N := ∫⁻ x : ℝ, ‖f x‖ₑ ^ p
  have hm : Measurable fun z : ℂ ↦ ‖f z‖ₑ ^ p := hd.continuous.eNorm.measurable.pow_const p
  have hF : ∫⁻ z in im ⁻¹' I', ‖f z‖ₑ ^ p = ∫⁻ v in I', ∫⁻ x : ℝ, ‖f (x + v * I)‖ₑ ^ p := by
    have hI' : MeasurableSet (im ⁻¹' I') := measurableSet_Ioo.preimage measurable_im
    rw [← lintegral_indicator hI',
      ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp
        (hm.indicator hI'), Measure.volume_eq_prod,
      ← lintegral_indicator measurableSet_Ioo]
    refine (lintegral_prod_symm' _ ((hm.indicator hI').comp
      Complex.measurableEquivRealProd.symm.measurable)).trans ?_
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ I'
    · rw [indicator_of_mem hv]
      refine lintegral_congr fun x ↦ ?_
      have : Complex.measurableEquivRealProd.symm (x, v) = x + v * I := by
        apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
      change (im ⁻¹' I').indicator _ (Complex.measurableEquivRealProd.symm (x, v)) = _
      rw [this, indicator_of_mem]
      simpa using hv
    · rw [indicator_of_notMem hv]
      refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ indicator_of_notMem ?_ _)
      simpa [Complex.measurableEquivRealProd] using hv
  have hline : ∀ v ∈ I', ∫⁻ x : ℝ, ‖f (x + v * I)‖ₑ ^ p ≤
      ENNReal.ofReal (Real.exp (p * |t| * r) * Real.exp (p * t * |y|)) * N := by
    intro v hv
    refine (hf.lintegral_enorm_rpow_line_le hd hp v).trans ?_
    gcongr
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : |(|v| - |y|)| ≤ r :=
      (abs_abs_sub_abs_le_abs_sub v y).trans
        (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    have h2 : t * (|v| - |y|) ≤ |t| * r :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have := mul_le_mul_of_nonneg_left h2 hp.le
    linarith
  rw [hF]
  refine (setLIntegral_mono measurable_const hline).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioo, show y + r - (y - r) = 2 * r by ring, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (_ * _) (2 * r), ← mul_assoc (2 * r)]

/-- **Pointwise bound** in terms of the `L^p` norm on the real line: for every `r > 0`,
`‖f z‖ ^ p ≤ (2 e^{p |t| r} / (π r)) e^{p t |Im z|} ∫ ‖f x‖ ^ p dx`. -/
theorem IsExpTypeLE.enorm_rpow_le_lintegral (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖f z‖ₑ ^ p ≤
      ENNReal.ofReal (2 * Real.exp (p * |t| * r) / (π * r) * Real.exp (p * t * |z.im|)) *
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  have hsub : ball z r ⊆ im ⁻¹' Ioo (z.im - r) (z.im + r) := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have h := (abs_im_le_norm (w - z)).trans_lt hw
    rw [sub_im, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 := ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball (a := z) hr
    hd.differentiableOn hp.le
  simp only [← enorm_rpow_eq_ofReal _ hp.le,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ π * r ^ 2)] at h1
  have h2 := h1.trans ((lintegral_mono_set hsub).trans
    (hf.lintegral_enorm_rpow_strip_le hd hp z.im r))
  have hπ : 0 < π * r ^ 2 := by positivity
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hπ).ne'
    ENNReal.ofReal_ne_top).1 (h2.trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hπ.le]
  congr 2
  field_simp

/-! ## Inclusions between the spaces -/

/-- Interpolation between `L^r` and `L^∞`: if `‖g‖ ≤ K^{1/r} N` everywhere and
`∫ ‖g‖^r = N^r`, then `‖g‖_s ≤ K^{1/r - 1/s} N` for `s ≥ r`. -/
private theorem lintegral_rpow_rpow_inv_le {g : ℝ → ℂ} (hgm : AEStronglyMeasurable g volume)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (K : ℝ≥0∞) {N : ℝ≥0∞}
    (hpt : ∀ x, ‖g x‖ₑ ≤ K ^ r⁻¹ * N) (hN : ∫⁻ x, ‖g x‖ₑ ^ r = N ^ r) :
    (∫⁻ x, ‖g x‖ₑ ^ s) ^ s⁻¹ ≤ K ^ (r⁻¹ - s⁻¹) * N := by
  have hs : 0 < s := hr.trans_le hrs
  set S := K ^ r⁻¹ * N with hS
  have hmain : ∫⁻ x, ‖g x‖ₑ ^ s ≤ S ^ (s - r) * N ^ r := by
    rw [← hN, ← lintegral_const_mul'' _ (hgm.eNorm.pow_const _)]
    refine lintegral_mono fun x ↦ ?_
    calc ‖g x‖ₑ ^ s = ‖g x‖ₑ ^ (s - r) * ‖g x‖ₑ ^ r := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hrs) hr.le, sub_add_cancel]
      _ ≤ S ^ (s - r) * ‖g x‖ₑ ^ r :=
          mul_le_mul_left (ENNReal.rpow_le_rpow (hpt x) (sub_nonneg.2 hrs)) _
  refine (ENNReal.rpow_le_rpow hmain (inv_nonneg.2 hs.le)).trans_eq ?_
  have h1 : r⁻¹ * (s - r) * s⁻¹ = r⁻¹ - s⁻¹ := by field_simp
  have h2 : (s - r) * s⁻¹ + r * s⁻¹ = 1 := by field_simp; ring
  rw [hS, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hs.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg (sub_nonneg.2 hrs) (inv_nonneg.2 hs.le)),
    ← ENNReal.rpow_mul, ← mul_assoc r⁻¹, h1, mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (sub_nonneg.2 hrs) (inv_nonneg.2 hs.le))
      (mul_nonneg hr.le (inv_nonneg.2 hs.le)), h2, ENNReal.rpow_one]

/-- **The spaces `PW_t^p` increase with `p`**, with the norm inequality
`‖f‖_q ≤ (2 e^{p |t| ρ} / (π ρ)) ^ (1/p - 1/q) ‖f‖_p` on the real line, `0 < p ≤ q ≤ ∞`, for every
`ρ > 0`; a good choice is `ρ = 1 / (p |t|)`. The constant is written with `p.toReal` and
`(p⁻¹ - q⁻¹).toReal`. -/
theorem eLpNorm_le_of_mem_paleyWienerLp {f : ℂ → ℂ} {p q : ℝ≥0∞} (hf : f ∈ paleyWienerLp t p)
    (hpq : p ≤ q) {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (fun x : ℝ ↦ f x) q ≤
      ENNReal.ofReal (2 * Real.exp (p.toReal * |t| * ρ) / (π * ρ)) ^ (p⁻¹ - q⁻¹).toReal *
        eLpNorm (fun x : ℝ ↦ f x) p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [paleyWienerLp_exponent_zero, Submodule.mem_bot] at hf
    subst hf
    simp
  rcases eq_or_ne p ∞ with rfl | hp'
  · obtain rfl := top_le_iff.1 hpq
    simp
  obtain ⟨hd, ht, hmem⟩ := hf
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  set r := p.toReal
  set K := ENNReal.ofReal (2 * Real.exp (r * |t| * ρ) / (π * ρ))
  set g : ℝ → ℂ := fun x ↦ f x
  have hgm : AEStronglyMeasurable g volume :=
    (hd.continuous.comp continuous_ofReal).aestronglyMeasurable
  set N := eLpNorm g p
  have hN : ∫⁻ x, ‖g x‖ₑ ^ r = N ^ r := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := g) (p := p.toNNReal) (μ := volume)
      (ENNReal.toNNReal_pos hp hp').ne' hgm
    rw [ENNReal.coe_toNNReal hp'] at h
    exact h.symm
  -- The case `q = ∞`.
  set S := K ^ r⁻¹ * N
  have hpt (x : ℝ) : ‖g x‖ₑ ≤ S := by
    have h := ht.enorm_rpow_le_lintegral hd hr hρ (x : ℂ)
    simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h
    rw [hN] at h
    have h' := ENNReal.rpow_le_rpow h (inv_nonneg.2 hr.le)
    rwa [ENNReal.rpow_rpow_inv hr.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
      ENNReal.rpow_rpow_inv hr.ne'] at h'
  have hrinv : (p⁻¹).toReal = r⁻¹ := ENNReal.toReal_inv p
  rcases eq_or_ne q ∞ with rfl | hq'
  · rw [ENNReal.inv_top, tsub_zero, hrinv, eLpNorm_exponent_top hgm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall hpt)
  -- The case `q < ∞`.
  have hq : q ≠ 0 := (pos_iff_ne_zero.2 hp |>.trans_le hpq).ne'
  have hs : 0 < q.toReal := ENNReal.toReal_pos hq hq'
  set s := q.toReal
  have hrs : r ≤ s := ENNReal.toReal_mono hq' hpq
  have hexp : (p⁻¹ - q⁻¹).toReal = r⁻¹ - s⁻¹ := by
    rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_inv.2 hpq) (ENNReal.inv_ne_top.2 hp), hrinv,
      ENNReal.toReal_inv]
  have hq_eq : eLpNorm g q = (∫⁻ x, ‖g x‖ₑ ^ s) ^ s⁻¹ := by
    rw [eLpNorm_eq_eLpNorm' hq hq' hgm, eLpNorm'_eq_lintegral_eNorm, one_div]
  rw [hq_eq, hexp]
  exact lintegral_rpow_rpow_inv_le hgm hr hrs K hpt hN

/-- `PW_t^p ⊆ PW_t^q` for `p ≤ q ≤ ∞`. -/
theorem paleyWienerLp_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) :
    paleyWienerLp t p ≤ paleyWienerLp t q := fun f hf ↦ by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [paleyWienerLp_exponent_zero, Submodule.mem_bot] at hf
    exact hf ▸ zero_mem _
  refine ⟨hf.1, hf.2.1, (memLp_iff_eLpNorm_of_ne_zero (hp.bot_lt.trans_le hpq).ne').2 ?_⟩
  refine (eLpNorm_le_of_mem_paleyWienerLp hf hpq one_pos).trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  · exact hf.2.2.eLpNorm_lt_top

/-- The functions of `PW_t^p` are bounded on the real line: `PW_t^p` is contained in
Bernstein's space `PW_t^∞`. -/
theorem paleyWienerLp_le_top (t : ℝ) (p : ℝ≥0∞) : paleyWienerLp t p ≤ paleyWienerLp t ∞ :=
  paleyWienerLp_mono_exponent le_top

/-- The other usual definition of `PW_t^p`, with the growth condition
`‖f z‖ ≤ C e^{t |Im z|}`. -/
theorem mem_paleyWienerLp_iff_exists_norm_le_im {f : ℂ → ℂ} {p : ℝ≥0∞} :
    f ∈ paleyWienerLp t p ↔ Differentiable ℂ f ∧
      (∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (t * |z.im|)) ∧ MemLp (fun x : ℝ ↦ f x) p := by
  rcases lt_or_ge t 0 with ht | ht
  · constructor
    · intro h
      rw [h.2.1.eq_zero_of_neg h.1 ht]
      exact ⟨differentiable_const 0, ⟨0, by simp⟩, MemLp.zero⟩
    · rintro ⟨hd, ⟨C, hC⟩, -⟩
      have h0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
      have hb : Bornology.IsBounded (range f) := isBounded_iff_forall_norm_le.2
        ⟨C, by
          rintro _ ⟨z, rfl⟩
          refine (hC z).trans (mul_le_of_le_one_right h0 (Real.exp_le_one_iff.2 ?_))
          exact mul_nonpos_of_nonpos_of_nonneg ht.le (abs_nonneg _)⟩
      have hlim : Tendsto (fun y : ℝ ↦ C * Real.exp (t * |y|)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦ t * |y|) atTop atBot :=
          tendsto_abs_atTop_atTop.const_mul_atTop_of_neg ht
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
      have hz : f = 0 := funext fun z ↦ by
        refine norm_le_zero_iff.1 (ge_of_tendsto' hlim fun y ↦ ?_)
        rw [hd.apply_eq_apply_of_bounded hb z (y * I)]
        simpa using hC (y * I)
      rw [hz]; exact zero_mem _
  refine ⟨fun hf ↦ ⟨hf.1, ?_, hf.2.2⟩, fun ⟨hd, ⟨_, hC⟩, hL⟩ ↦
    mem_paleyWienerLp_of_norm_le_im ht hd hC hL⟩
  exact (isExpTypeLE_iff_exists_norm_le_im ht hf.1
    (mem_paleyWienerLp_top_iff.1 (paleyWienerLp_le_top t p hf)).2.2).1 hf.2.1

/-! ## Horizontal lines -/

/-- The Plancherel–Pólya inequality for the functions of `PW_t^p`, `p ≤ ∞`, as an inequality of
norms: `‖f (· + i y)‖_p ≤ e^{t |y|} ‖f‖_p`. -/
theorem eLpNorm_line_le_of_mem_paleyWienerLp {f : ℂ → ℂ} {p : ℝ≥0∞} (hf : f ∈ paleyWienerLp t p)
    (y : ℝ) :
    eLpNorm (fun x : ℝ ↦ f (x + y * I)) p ≤
      ENNReal.ofReal (Real.exp (t * |y|)) * eLpNorm (fun x : ℝ ↦ f x) p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [paleyWienerLp_exponent_zero, Submodule.mem_bot] at hf
    subst hf
    simp
  obtain ⟨hd, ht, hmem⟩ := hf
  set g : ℝ → ℂ := fun x ↦ f x
  set gy : ℝ → ℂ := fun x ↦ f (x + y * I)
  have hgm : AEStronglyMeasurable g volume :=
    (hd.continuous.comp continuous_ofReal).aestronglyMeasurable
  have hgym : AEStronglyMeasurable gy volume :=
    (hd.continuous.comp (continuous_ofReal.add continuous_const)).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp'
  · set M := (eLpNorm g ∞).toReal
    have hM : ∀ x : ℝ, ‖f x‖ ≤ M := by
      have hs : IsClosed {x : ℝ | ‖f x‖ ≤ M} :=
        isClosed_le (hd.continuous.comp continuous_ofReal).norm continuous_const
      refine fun x ↦ hs.closure_subset (Measure.dense_of_ae (μ := volume) ?_ x)
      filter_upwards [ae_le_eLpNormEssSup (f := g)] with u hu
      rw [← eLpNorm_exponent_top hgm] at hu
      simpa [g, M] using ENNReal.toReal_mono hmem.eLpNorm_ne_top hu
    have hbd (x : ℝ) : ‖gy x‖ ≤ Real.exp (t * |y|) * M := by
      simpa [gy, mul_comm] using ht.norm_le_mul_exp_abs_im hd hM (x + y * I)
    rw [eLpNorm_exponent_top hgym]
    refine (eLpNormEssSup_le_of_ae_bound (.of_forall hbd)).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  set r := p.toReal
  have he (h : ℝ → ℂ) (hh : AEStronglyMeasurable h volume) :
      eLpNorm h p = (∫⁻ x, ‖h x‖ₑ ^ r) ^ r⁻¹ := by
    rw [eLpNorm_eq_eLpNorm' hp hp' hh, eLpNorm'_eq_lintegral_eNorm, one_div]
  rw [he g hgm, he gy hgym]
  refine (ENNReal.rpow_le_rpow (ht.lintegral_enorm_rpow_line_le hd hr y)
    (inv_nonneg.2 hr.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    show r * t * |y| * r⁻¹ = t * |y| by field_simp]

/-! ## Sums over separated sets -/

/-- The sum over disjoint discs of radius `R` centred on the real line. -/
private theorem tsum_setLIntegral_ball_le (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) {Λ : Set ℝ} {R : ℝ} (hsep : Λ.Pairwise fun a b ↦ 2 * R ≤ |a - b|) :
    ∑' a : Λ, ∫⁻ z in ball ((a : ℝ) : ℂ) R, ‖f z‖ₑ ^ p ≤
      ENNReal.ofReal (2 * R * Real.exp (p * |t| * R)) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hdisj : (F : Set Λ).PairwiseDisjoint fun a : Λ ↦ ball ((a : ℝ) : ℂ) R := by
    intro a _ b _ hab
    refine ball_disjoint_ball ?_
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
    linarith [hsep a.property b.property (Subtype.coe_injective.ne hab)]
  rw [← lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
  have hsub : (⋃ a ∈ F, ball ((a : ℝ) : ℂ) R) ⊆ im ⁻¹' Ioo (0 - R) (0 + R) := by
    refine iUnion₂_subset fun a _ w hw ↦ ?_
    rw [mem_ball, dist_eq_norm] at hw
    have h := (abs_im_le_norm (w - (a : ℝ))).trans_lt hw
    rw [sub_im, ofReal_im, sub_zero, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine (lintegral_mono_set hsub).trans ?_
  simpa using hf.lintegral_enorm_rpow_strip_le hd hp 0 R

/-- **Plancherel–Pólya inequality for separated sets.** For a `δ`-separated set `Λ ⊆ ℝ`,
`∑_{a ∈ Λ} ‖f a‖ ^ p ≤ (4 e^{p |t| δ / 2} / (π δ)) ∫ ‖f x‖ ^ p dx`. -/
theorem IsExpTypeLE.tsum_enorm_rpow_le_lintegral (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) {Λ : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hsep : Λ.Pairwise fun a b ↦ δ ≤ |a - b|) :
    ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ p ≤
      ENNReal.ofReal (4 * Real.exp (p * |t| * (δ / 2)) / (π * δ)) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  set R := δ / 2 with hR
  have hR0 : 0 < R := half_pos hδ
  have hπ : 0 < π * R ^ 2 := by positivity
  have h1 (a : Λ) : ENNReal.ofReal (π * R ^ 2) * ‖f (a : ℝ)‖ₑ ^ p ≤
      ∫⁻ z in ball ((a : ℝ) : ℂ) R, ‖f z‖ₑ ^ p := by
    have h := ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball (a := ((a : ℝ) : ℂ)) hR0
      hd.differentiableOn hp.le
    simpa only [← enorm_rpow_eq_ofReal _ hp.le, ENNReal.ofReal_mul hπ.le] using h
  have h2 := (tsum_le_tsum h1).trans (tsum_setLIntegral_ball_le hf hd hp (R := R)
    (hsep.imp fun a b h ↦ by rwa [hR, mul_div_cancel₀ δ two_ne_zero]))
  rw [ENNReal.tsum_mul_left] at h2
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hπ).ne'
    ENNReal.ofReal_ne_top).1 (h2.trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hπ.le]
  congr 2
  rw [hR]
  field_simp
  ring

/-- **Plancherel–Pólya inequality for the derivative** on a `δ`-separated set `Λ ⊆ ℝ`. -/
theorem IsExpTypeLE.tsum_enorm_deriv_rpow_le_lintegral (hf : IsExpTypeLE t f)
    (hd : Differentiable ℂ f) (hp : 0 < p) {Λ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : Λ.Pairwise fun a b ↦ δ ≤ |a - b|) :
    ∑' a : Λ, ‖_root_.deriv f (a : ℝ)‖ₑ ^ p ≤
      ENNReal.ofReal ((8 / δ) ^ p * (64 * Real.exp (p * |t| * (δ / 2)) / (π * δ))) *
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  set R := δ / 2 with hR
  have hR0 : 0 < R := half_pos hδ
  set c := (4 / R) ^ p * (16 / (π * R ^ 2))
  have h1 (a : Λ) : ‖_root_.deriv f (a : ℝ)‖ₑ ^ p ≤
      ENNReal.ofReal c * ∫⁻ z in ball ((a : ℝ) : ℂ) R, ‖f z‖ₑ ^ p := by
    have h := ofReal_norm_deriv_rpow_le_setLIntegral_ball (a := ((a : ℝ) : ℂ))
      (z := ((a : ℝ) : ℂ)) hR0 hd.differentiableOn hp (mem_ball_self (half_pos hR0))
    simpa only [← enorm_rpow_eq_ofReal _ hp.le] using h
  have h2 := (tsum_le_tsum h1).trans_eq ENNReal.tsum_mul_left
  refine (h2.trans (mul_le_mul_right (tsum_setLIntegral_ball_le hf hd hp (R := R)
    (hsep.imp fun a b h ↦ by rwa [hR, mul_div_cancel₀ δ two_ne_zero])) _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [c, hR]
  rw [show 4 / (δ / 2) = 8 / δ by ring]
  field_simp
  ring

/-- A sum over a separated family is the sum over its range. -/
private theorem exists_pairwise_range_and_tsum_eq {ι : Type*} {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun i j ↦ δ ≤ |x i - x j|) :
    (range x).Pairwise (fun a b ↦ δ ≤ |a - b|) ∧
      ∀ g : ℝ → ℝ≥0∞, ∑' i, g (x i) = ∑' a : range x, g a := by
  have hinj : Function.Injective x := fun i j h ↦ by
    by_contra hij
    have := hsep hij
    simp only [h, sub_self, abs_zero] at this
    linarith
  refine ⟨?_, fun g ↦ (Equiv.ofInjective x hinj).tsum_eq fun a : range x ↦ g a⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact hsep fun h ↦ hij (h ▸ rfl)

/-- **Plancherel–Pólya inequality** for a family of real points `x i` with `|x i - x j| ≥ δ`,
`i ≠ j`: the form of `IsExpTypeLE.tsum_enorm_rpow_le_lintegral` for sequences. -/
theorem IsExpTypeLE.tsum_enorm_rpow_comp_le_lintegral (hf : IsExpTypeLE t f)
    (hd : Differentiable ℂ f) (hp : 0 < p) {ι : Type*} {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun i j ↦ δ ≤ |x i - x j|) :
    ∑' i, ‖f (x i)‖ₑ ^ p ≤
      ENNReal.ofReal (4 * Real.exp (p * |t| * (δ / 2)) / (π * δ)) * ∫⁻ y : ℝ, ‖f y‖ₑ ^ p := by
  obtain ⟨h1, h2⟩ := exists_pairwise_range_and_tsum_eq hδ hsep
  exact (h2 fun a ↦ ‖f a‖ₑ ^ p).trans_le (hf.tsum_enorm_rpow_le_lintegral hd hp hδ h1)

/-- **Plancherel–Pólya inequality for the derivative** for a family of real points `x i`
with `|x i - x j| ≥ δ`, `i ≠ j`. -/
theorem IsExpTypeLE.tsum_enorm_deriv_rpow_comp_le_lintegral (hf : IsExpTypeLE t f)
    (hd : Differentiable ℂ f) (hp : 0 < p) {ι : Type*} {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun i j ↦ δ ≤ |x i - x j|) :
    ∑' i, ‖_root_.deriv f (x i)‖ₑ ^ p ≤
      ENNReal.ofReal ((8 / δ) ^ p * (64 * Real.exp (p * |t| * (δ / 2)) / (π * δ))) *
        ∫⁻ y : ℝ, ‖f y‖ₑ ^ p := by
  obtain ⟨h1, h2⟩ := exists_pairwise_range_and_tsum_eq hδ hsep
  exact (h2 fun a ↦ ‖_root_.deriv f a‖ₑ ^ p).trans_le
    (hf.tsum_enorm_deriv_rpow_le_lintegral hd hp hδ h1)

/-- The Plancherel–Pólya inequality for a set of real points that is uniformly separated for the
distance of `ℝ`: the constant depends only on `t`, `p` and the set. -/
theorem exists_tsum_enorm_rpow_le_of_isSeparatedFor {Λ : Set ℝ} (hΛ : IsSeparatedFor dist Λ)
    (t : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → E, Differentiable ℂ f → IsExpTypeLE t f →
      ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ p ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p ∧
      ∑' a : Λ, ‖deriv f (a : ℝ)‖ₑ ^ p ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  have hsep' : Λ.Pairwise fun a b ↦ δ ≤ |a - b| := fun a ha b hb hab ↦ by
    simpa only [Real.dist_eq] using hsep a ha b hb hab
  refine ⟨max (4 * Real.exp (p * |t| * (δ / 2)) / (π * δ)).toNNReal
    ((8 / δ) ^ p * (64 * Real.exp (p * |t| * (δ / 2)) / (π * δ))).toNNReal,
    fun f hd hf ↦ ⟨?_, ?_⟩⟩
  · exact (hf.tsum_enorm_rpow_le_lintegral hd hp hδ hsep').trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _)
  · exact (hf.tsum_enorm_deriv_rpow_le_lintegral hd hp hδ hsep').trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _)

/-! ## The derivative -/

/-- **Bernstein's inequality in `L^p`**, `0 < p < ∞`, with a constant that is not sharp:
`∫ ‖f' x‖ ^ p dx ≤ 16 (4 / r) ^ p e^{p |t| r} ∫ ‖f x‖ ^ p dx` for every `r > 0`. With
`r = 1 / |t|` the constant is `16 (4 e |t|) ^ p`, of the right order in `t`. -/
theorem IsExpTypeLE.lintegral_enorm_deriv_rpow_le (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ‖_root_.deriv f x‖ₑ ^ p ≤
      ENNReal.ofReal (16 * (4 / r) ^ p * Real.exp (p * |t| * r)) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  set N := ∫⁻ x : ℝ, ‖f x‖ₑ ^ p
  set c : ℝ := (4 / r) ^ p * (16 / (π * r ^ 2))
  have hm : Measurable fun z : ℂ ↦ ‖f z‖ₑ ^ p := hd.continuous.eNorm.measurable.pow_const p
  have hm2 : Measurable fun q : ℝ × ℂ ↦ ‖f (q.1 + q.2)‖ₑ ^ p :=
    hm.comp (by fun_prop : Continuous fun q : ℝ × ℂ ↦ (q.1 : ℂ) + q.2).measurable
  -- The local estimate, with the disc centred at the origin.
  have h1 (x : ℝ) : ‖_root_.deriv f x‖ₑ ^ p ≤
      ENNReal.ofReal c * ∫⁻ w in ball (0 : ℂ) r, ‖f (x + w)‖ₑ ^ p := by
    have hg : Differentiable ℂ fun w ↦ f (x + w) := hd.comp (differentiable_id.const_add _)
    have h := ofReal_norm_deriv_rpow_le_setLIntegral_ball (a := 0) (z := 0) hr
      (hg.differentiableOn (s := ball 0 r)) hp (mem_ball_self (half_pos hr))
    rw [deriv_comp_const_add, add_zero] at h
    simpa only [← enorm_rpow_eq_ofReal _ hp.le] using h
  -- The integral of a translate.
  have h2 : ∀ w ∈ ball (0 : ℂ) r, ∫⁻ x : ℝ, ‖f (x + w)‖ₑ ^ p ≤
      ENNReal.ofReal (Real.exp (p * |t| * r)) * N := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have e : ∫⁻ x : ℝ, ‖f (x + w)‖ₑ ^ p = ∫⁻ x : ℝ, ‖f (x + w.im * I)‖ₑ ^ p := by
      rw [← lintegral_add_right_eq_self (fun x : ℝ ↦ ‖f (x + w.im * I)‖ₑ ^ p) w.re]
      refine lintegral_congr fun x ↦ ?_
      rw [ofReal_add, add_assoc, re_add_im]
    rw [e]
    refine (hf.lintegral_enorm_rpow_line_le hd hp w.im).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
    have hw1 : |w.im| ≤ r := (abs_im_le_norm w).trans hw.le
    have h : t * |w.im| ≤ |t| * r := mul_le_mul (le_abs_self t) hw1 (abs_nonneg _) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left h hp.le
    linarith
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ hm2.lintegral_prod_right', lintegral_lintegral_swap hm2.aemeasurable]
  refine (mul_le_mul_right (setLIntegral_mono measurable_const h2) _).trans_eq ?_
  have hvol : volume (ball (0 : ℂ) r) = ENNReal.ofReal (π * r ^ 2) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr.le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]
  rw [setLIntegral_const, hvol, mul_right_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [c]
  field_simp

/-- The bound for the derivative in `L^∞`: Cauchy's estimate on the circle of radius `ρ`. -/
private theorem eLpNorm_top_deriv_le {f : ℂ → ℂ} (hd : Differentiable ℂ f) (ht : IsExpTypeLE t f)
    (hmem : MemLp (fun x : ℝ ↦ f x) ∞) {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (fun x : ℝ ↦ deriv f x) ∞ ≤
      ENNReal.ofReal (4 / ρ * Real.exp (|t| * ρ)) * eLpNorm (fun x : ℝ ↦ f x) ∞ := by
  set g : ℝ → ℂ := fun x ↦ f x
  set g' : ℝ → ℂ := fun x ↦ deriv f x
  have hgm : AEStronglyMeasurable g volume := hmem.aestronglyMeasurable
  have hg'm : AEStronglyMeasurable g' volume :=
    ((hd.contDiff.continuous_deriv le_top).comp continuous_ofReal).aestronglyMeasurable
  set M := (eLpNorm g ∞).toReal
  have hM : ∀ x : ℝ, ‖f x‖ ≤ M := by
    have hs : IsClosed {x : ℝ | ‖f x‖ ≤ M} :=
      isClosed_le (hd.continuous.comp continuous_ofReal).norm continuous_const
    refine fun x ↦ hs.closure_subset (Measure.dense_of_ae (μ := volume) ?_ x)
    filter_upwards [ae_le_eLpNormEssSup (f := g)] with y hy
    rw [← eLpNorm_exponent_top hgm] at hy
    simpa [g, M] using ENNReal.toReal_mono hmem.eLpNorm_ne_top hy
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hbd (x : ℝ) : ‖g' x‖ ≤ 4 / ρ * Real.exp (|t| * ρ) * M := by
    have h : ‖deriv f x‖ ≤ M * Real.exp (|t| * ρ) / ρ := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd.diffContOnCl
        fun w hw ↦ (ht.norm_le_mul_exp_abs_im hd hM w).trans ?_
      have hw' : |w.im| ≤ ρ := by
        rw [mem_sphere, dist_eq_norm] at hw
        simpa [hw] using abs_im_le_norm (w - x)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
      exact (mul_le_mul (le_abs_self t) hw' (abs_nonneg _) (abs_nonneg _))
    refine h.trans ?_
    rw [show 4 / ρ * Real.exp (|t| * ρ) * M = 4 * (M * Real.exp (|t| * ρ) / ρ) by ring]
    linarith [show 0 ≤ M * Real.exp (|t| * ρ) / ρ by positivity]
  rw [eLpNorm_exponent_top hg'm]
  refine (eLpNormEssSup_le_of_ae_bound (.of_forall hbd)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]

/-- The bound for the derivative of a function of `PW_t^p`, `0 < p ≤ ∞`, on the real line:
`‖f'‖_p ≤ (16 ^ (1/p) (4 / ρ) e^{|t| ρ}) ‖f‖_p` for every `ρ > 0`. The constant is
written with `(p⁻¹).toReal`, which is `0` for `p = ∞`. -/
theorem eLpNorm_deriv_le_of_mem_paleyWienerLp {f : ℂ → ℂ} {p : ℝ≥0∞} (hf : f ∈ paleyWienerLp t p)
    {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (fun x : ℝ ↦ deriv f x) p ≤
      ENNReal.ofReal (16 ^ (p⁻¹).toReal * (4 / ρ * Real.exp (|t| * ρ))) *
        eLpNorm (fun x : ℝ ↦ f x) p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [paleyWienerLp_exponent_zero, Submodule.mem_bot] at hf
    subst hf
    have : deriv (0 : ℂ → ℂ) = 0 := by ext; simp
    simp [this]
  obtain ⟨hd, ht, hmem⟩ := hf
  set g : ℝ → ℂ := fun x ↦ f x
  set g' : ℝ → ℂ := fun x ↦ deriv f x
  have hgm : AEStronglyMeasurable g volume :=
    (hd.continuous.comp continuous_ofReal).aestronglyMeasurable
  have hg'm : AEStronglyMeasurable g' volume :=
    ((hd.contDiff.continuous_deriv le_top).comp continuous_ofReal).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul]
    exact eLpNorm_top_deriv_le hd ht hmem hρ
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  set r := p.toReal
  have hrinv : (p⁻¹).toReal = r⁻¹ := ENNReal.toReal_inv p
  have he (h : ℝ → ℂ) (hh : AEStronglyMeasurable h volume) :
      eLpNorm h p = (∫⁻ x, ‖h x‖ₑ ^ r) ^ r⁻¹ := by
    rw [eLpNorm_eq_eLpNorm' hp hp' hh, eLpNorm'_eq_lintegral_eNorm, one_div]
  rw [he g hgm, he g' hg'm, hrinv]
  refine (ENNReal.rpow_le_rpow (ht.lintegral_enorm_deriv_rpow_le hd hr hρ)
    (inv_nonneg.2 hr.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
    ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 2
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (by norm_num)
    (by positivity), Real.rpow_rpow_inv (by positivity) hr.ne', ← Real.exp_mul,
    show r * |t| * ρ * r⁻¹ = |t| * ρ by field_simp, mul_assoc]

/-- **The spaces `PW_t^p` are stable under differentiation**. -/
theorem deriv_mem_paleyWienerLp {f : ℂ → ℂ} {p : ℝ≥0∞} (hf : f ∈ paleyWienerLp t p) :
    deriv f ∈ paleyWienerLp t p := by
  have hd' : Differentiable ℂ (deriv f) := by
    refine differentiableOn_univ.1 ?_
    exact hf.1.differentiableOn.deriv isOpen_univ
  rcases eq_or_ne p 0 with rfl | hp
  · rw [paleyWienerLp_exponent_zero, Submodule.mem_bot] at hf
    rw [hf, show deriv (0 : ℂ → ℂ) = 0 by ext; simp]
    exact zero_mem _
  exact ⟨hd', hf.2.1.deriv hf.1, (memLp_iff_eLpNorm_of_ne_zero hp).2
    ((eLpNorm_deriv_le_of_mem_paleyWienerLp hf one_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2.eLpNorm_lt_top))⟩

end AnalysisToolkit
