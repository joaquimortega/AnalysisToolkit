/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Fejer

/-!
# Fourier multipliers: from polynomials to `L^p`

A Fourier multiplier on the torus that is bounded in the `L^p` norm, `1 ≤ p ≤ ∞`, on the
trigonometric polynomials with frequencies in a set `S` extends to the functions of `L^p` with
spectrum in `S`, with the same bound.

## Main results

* `AnalysisToolkit.Torus.exists_multiplier_of_trigPoly`.
* `AnalysisToolkit.Torus.eLpNorm_two_trigPoly`: Parseval's formula for the `L^2` norm.

**Provenance.** Formalization of MR4608510, `HilbertPoints/Torus/Average.lean`, copied there from
MR4386412, `IdempotentHardy/Average.lean`, same author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public section

namespace AnalysisToolkit.Torus

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞}

omit [Countable ι] in
/-- The coefficients of `multiplier w c` are those of `c` multiplied by `w`. -/
theorem multiplier_apply (w : (ι →₀ ℤ) → ℂ) (c : (ι →₀ ℤ) →₀ ℂ) (α : ι →₀ ℤ) :
    multiplier w c α = w α * c α := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, mul_add, hf, hg]
  | single β a =>
    classical
    simp only [multiplier, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
      Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

omit [Countable ι] in
/-- A multiplier does not enlarge the support. -/
private theorem support_multiplier_subset (w : (ι →₀ ℤ) → ℂ) (c : (ι →₀ ℤ) →₀ ℂ) :
    (multiplier w c).support ⊆ c.support := fun α hα ↦ by
  rw [Finsupp.mem_support_iff, multiplier_apply] at hα
  exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hα)

/-- **Parseval's formula**: the `L^2` norm of `∑ c_α z^α` is the square root of `∑ ‖c_α‖ ^ 2`. -/
theorem eLpNorm_two_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) :
    eLpNorm (trigPoly c) 2 (haarT ι) = ENNReal.ofReal √(∑ α ∈ c.support, ‖c α‖ ^ 2) := by
  rw [(memLp_of_continuous_haarT (continuous_trigPoly c) 2).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top, ← integral_norm_sq_trigPoly, Real.sqrt_eq_rpow]
  simp

/-- A multiplier bounded by `K` on `S` is bounded by `K` on the polynomials with frequencies in
`S`, in `L^2`. -/
private theorem eLpNorm_two_multiplier_le {S : Set (ι →₀ ℤ)} {w : (ι →₀ ℤ) → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ α ∈ S, ‖w α‖ ≤ K) (c : (ι →₀ ℤ) →₀ ℂ)
    (hc : (c.support : Set (ι →₀ ℤ)) ⊆ S) :
    eLpNorm (trigPoly (multiplier w c)) 2 (haarT ι) ≤
      ENNReal.ofReal K * eLpNorm (trigPoly c) 2 (haarT ι) := by
  rw [eLpNorm_two_trigPoly, eLpNorm_two_trigPoly, ← ENNReal.ofReal_mul hK, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, one_div]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK2 : K = (K ^ 2) ^ (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK]
    norm_num
  conv_rhs => rw [hK2]
  rw [← Real.mul_rpow (sq_nonneg K) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [Finset.sum_subset (support_multiplier_subset w c) fun α _ hα ↦ by
    rw [Finsupp.notMem_support_iff.1 hα, norm_zero, zero_pow two_ne_zero], Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rw [multiplier_apply, norm_mul, mul_pow]
  gcongr
  exact hw α (hc hα)

/-- Convergence in `L^p`, `p ≥ 1`, implies convergence of the Fourier coefficients. -/
private theorem tendsto_coeff {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → (ι → Circle) → ℂ}
    {g : (ι → Circle) → ℂ} (hF : ∀ N, MemLp (F N) p (haarT ι)) (hg : MemLp g p (haarT ι))
    (h : Tendsto (fun N ↦ eLpNorm (F N - g) p (haarT ι)) atTop (𝓝 0)) (α : ι →₀ ℤ) :
    Tendsto (fun N ↦ coeff (F N) α) atTop (𝓝 (coeff g α)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  have hi : Integrable (F N - g) (haarT ι) := ((hF N).sub hg).integrable hp
  rw [← Pi.sub_apply, ← coeff_sub ((hF N).integrable hp) (hg.integrable hp)]
  refine (norm_coeff_le _ α).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono ((hF N).sub hg).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le hp)

/-- The multiplier in `L^q`, `q < ∞`: the images of polynomials `trigPoly (c N) → f` converge in
`L^q`, to a function with the right Fourier coefficients. -/
private theorem exists_multiplier_limit {q : ℝ≥0∞} (hq : 1 ≤ q) {S : Set (ι →₀ ℤ)}
    {w : (ι →₀ ℤ) → ℂ} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) q (haarT ι) ≤ K * eLpNorm (trigPoly c) q (haarT ι))
    {f : (ι → Circle) → ℂ} {c : ℕ → (ι →₀ ℤ) →₀ ℂ}
    (hcS : ∀ N, ((c N).support : Set (ι →₀ ℤ)) ⊆ S)
    (hlim : ∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α)))
    (hconv : Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) q (haarT ι)) atTop (𝓝 0)) :
    ∃ g, MemLp g q (haarT ι) ∧ (∀ α, coeff g α = w α * coeff f α) ∧
      Tendsto (fun N ↦ eLpNorm (trigPoly (multiplier w (c N)) - g) q (haarT ι)) atTop (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hF (N : ℕ) : MemLp (trigPoly (multiplier w (c N))) q (haarT ι) :=
    memLp_of_continuous_haarT (continuous_trigPoly _) q
  have hdiff (M N : ℕ) : eLpNorm (trigPoly (multiplier w (c M)) - trigPoly (multiplier w (c N)))
      q (haarT ι) ≤ K * (eLpNorm (f - trigPoly (c M)) q (haarT ι) +
        eLpNorm (f - trigPoly (c N)) q (haarT ι)) := by
    have hsub (a b : (ι →₀ ℤ) →₀ ℂ) : trigPoly a - trigPoly b = trigPoly (a - b) :=
      funext fun z ↦ (trigPoly_sub a b z).symm
    have hsupp : ((c M - c N).support : Set (ι →₀ ℤ)) ⊆ S := by
      classical
      refine (Finset.coe_subset.2 Finsupp.support_sub).trans ?_
      rw [Finset.coe_union]
      exact union_subset (hcS M) (hcS N)
    rw [hsub, ← map_sub]
    refine (h _ hsupp).trans ?_
    gcongr
    rw [← hsub, ← sub_sub_sub_cancel_left (trigPoly (c N)) (trigPoly (c M)) f,
      add_comm (eLpNorm _ _ _)]
    exact eLpNorm_sub_le hq
  have hcauchy : CauchySeq fun N ↦ (hF N).toLp _ := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have h0 := ENNReal.Tendsto.const_mul hconv (.inr hK)
    rw [mul_zero] at h0
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (h0.eventually_lt_const (ENNReal.half_pos hε.ne'))
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    rw [Lp.edist_toLp_toLp]
    refine (hdiff M N).trans_lt ?_
    rw [mul_add, ← ENNReal.add_halves ε]
    exact ENNReal.add_lt_add (hN₀ M hM) (hN₀ N hN)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg : MemLp G q (haarT ι) := Lp.memLp G
  have htend : Tendsto (fun N ↦ eLpNorm (trigPoly (multiplier w (c N)) - ⇑G) q (haarT ι))
      atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG
    exact hG.congr fun N ↦ eLpNorm_congr_ae ((hF N).coeFn_toLp.sub .rfl)
  refine ⟨⇑G, hg, fun α ↦ ?_, htend⟩
  refine tendsto_nhds_unique (tendsto_coeff hq hF hg htend α) ?_
  simp only [coeff_trigPoly, multiplier_apply]
  exact (hlim α).const_mul (w α)

/-- A bound of a multiplier in `L^∞` on the polynomials with frequencies in `S` bounds its values
on `S`, by testing with monomials. -/
private theorem norm_le_of_trigPoly_multiplier {S : Set (ι →₀ ℤ)} {w : (ι →₀ ℤ) → ℂ} {K : ℝ≥0∞}
    (hK : K ≠ ∞)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) ∞ (haarT ι) ≤ K * eLpNorm (trigPoly c) ∞ (haarT ι))
    {α : ι →₀ ℤ} (hα : α ∈ S) : ‖w α‖ ≤ K.toReal := by
  have h1 := h (Finsupp.single α 1) (by
    refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
    simpa using hα)
  have hm : multiplier w (Finsupp.single α 1) = Finsupp.single α (w α) := by simp [multiplier]
  have hmono : eLpNorm (mono α) ∞ (haarT ι) = 1 := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ (1 : ℂ)) (continuous_mono α).aestronglyMeasurable
      aestronglyMeasurable_const (.of_forall fun z ↦ by simp [norm_mono]),
      eLpNorm_const _ ENNReal.top_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  have hs (a : ℂ) : trigPoly (Finsupp.single α a) = a • mono α :=
    funext fun z ↦ trigPoly_single α a z
  rw [hm, hs, hs, eLpNorm_const_smul, eLpNorm_const_smul, hmono, eNorm_one, mul_one,
    mul_one, mul_one] at h1
  simpa using ENNReal.toReal_mono hK h1

/-- If the multiplier `w` is bounded by `C` in `L^p`, `1 ≤ p ≤ ∞`, on the polynomials with
frequencies in `S`, then for every `f ∈ L^p` with spectrum in `S` there is `g ∈ L^p` with Fourier
coefficients `w α · f̂(α)` and `‖g‖_p ≤ C ‖f‖_p`. By `ae_eq_of_coeff_eq`, `g` is unique almost
everywhere. A constant `C < 0` means `C = 0`. -/
theorem exists_multiplier_of_trigPoly (hp : 1 ≤ p) (S : Set (ι →₀ ℤ)) (w : (ι →₀ ℤ) → ℂ) (C : ℝ)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) p (haarT ι) ≤
        ENNReal.ofReal C * eLpNorm (trigPoly c) p (haarT ι))
    {f : (ι → Circle) → ℂ} (hf : MemLp f p (haarT ι)) (hS : ∀ α ∉ S, coeff f α = 0) :
    ∃ g, MemLp g p (haarT ι) ∧ (∀ α, coeff g α = w α * coeff f α) ∧
      eLpNorm g p (haarT ι) ≤ ENNReal.ofReal C * eLpNorm f p (haarT ι) := by
  obtain ⟨c, hc0, hlim, hnorm⟩ := exists_trigPoly_tendsto (hf.integrable hp)
  obtain ⟨hle, hconv⟩ := hnorm p hp hf
  have hcS (N : ℕ) : ((c N).support : Set (ι →₀ ℤ)) ⊆ S := fun α hα ↦ by
    by_contra h
    exact Finsupp.mem_support_iff.1 hα (hc0 N α (hS α h))
  set K := ENNReal.ofReal C
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  rcases ne_or_eq p ∞ with hp_top | rfl
  · obtain ⟨g, hg, hcoeff, htend⟩ :=
      exists_multiplier_limit hp hK h hcS hlim (hconv hp_top)
    refine ⟨g, hg, hcoeff, ?_⟩
    have h0 := htend.add_const (K * eLpNorm f p (haarT ι))
    rw [zero_add] at h0
    refine ge_of_tendsto' h0 fun N ↦ ?_
    have hsplit : g = (g - trigPoly (multiplier w (c N))) + trigPoly (multiplier w (c N)) :=
      (sub_add_cancel _ _).symm
    conv_lhs => rw [hsplit]
    refine (eLpNorm_add_le hp).trans (add_le_add (eLpNorm_sub_comm _ _ _ _).le ?_)
    exact (h _ (hcS N)).trans (mul_le_mul_right (hle N) K)
  -- `p = ∞`: the same polynomials in `L^2`, with Parseval's formula
  have hw : ∀ α ∈ S, ‖w α‖ ≤ K.toReal := fun α ↦ norm_le_of_trigPoly_multiplier hK h
  have hf2 : MemLp f 2 (haarT ι) := hf.mono_exponent le_top
  obtain ⟨g, hg, hcoeff, htend⟩ := exists_multiplier_limit (q := 2) one_le_two hK
    (fun d hd ↦ by
      simpa only [ENNReal.ofReal_toReal hK] using
        eLpNorm_two_multiplier_le ENNReal.toReal_nonneg hw d hd)
    hcS hlim ((hnorm 2 one_le_two hf2).2 ENNReal.ofNat_ne_top)
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend).exists_seq_tendsto_ae
  have hb : ∀ᵐ z ∂haarT ι, ∀ k, ‖trigPoly (multiplier w (c (ns k))) z‖ₑ ≤
      K * eLpNorm f ∞ (haarT ι) := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h1 := (h _ (hcS (ns k))).trans (mul_le_mul_right (hle (ns k)) K)
    rw [eLpNorm_exponent_top (continuous_trigPoly _).aestronglyMeasurable] at h1
    exact ae_le_eLpNormEssSup.mono fun z hz ↦ hz.trans h1
  have hgle : eLpNorm g ∞ (haarT ι) ≤ K * eLpNorm f ∞ (haarT ι) := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hae, hb] with z hz hz'
    exact le_of_tendsto' hz.eNorm hz'
  refine ⟨g, ?_, hcoeff, hgle⟩
  exact (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
    (hgle.trans_lt (ENNReal.mul_lt_top hK.lt_top hf.eLpNorm_lt_top))

end AnalysisToolkit.Torus
