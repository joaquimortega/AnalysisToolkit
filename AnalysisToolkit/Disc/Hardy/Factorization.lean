/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.Hardy.Coefficients
import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Riesz's factorization in `H^p` of the disc

A function of `H^p`, `0 < p < ∞`, that does not vanish identically is `f = B g` with `|B| ≤ 1`,
`g` without zeros and `‖g‖_p = ‖f‖_p`, and `|g| = |G|^{2/p}` with `G ∈ H²`,
`‖G‖_2^2 = ‖f‖_p^p`.

## Main results

* `AnalysisToolkit.exists_riesz_factorization`.
* `AnalysisToolkit.exists_blaschkeProduct_dilate`: the factorization of `f(ρ ·)`, `ρ < 1`, by a
  finite Blaschke product.
* `AnalysisToolkit.exists_seq_radius_forall_ne_zero`, `exists_norm_eq_rpow`,
  `exists_norm_eq_rpow_of_isSimplyConnected`.

## Implementation notes

The finite Blaschke products are those of Tau Ceti on the discs of radius `ρ < 1`, and the limit
is taken with Montel's and Hurwitz's theorems. The bound `‖G‖₂² ≤ ‖f‖_p^p` for the limit function
is obtained from Fatou's lemma on each circle.

**Provenance.** `ContractiveHardy/Hardy/Factorization.lean` of MR3858278 (same author,
Apache-2.0). Changed: the factorization also states `‖g‖_p = ‖f‖_p` and the equality
`‖G‖_2^2 = ‖f‖_p^p`.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace AnalysisToolkit

variable {f g : ℂ → ℂ}

/-- The dilations of a function holomorphic in the unit disc are holomorphic there. -/
private lemma differentiableOn_comp_mul (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : DifferentiableOn ℂ (fun z ↦ f (ρ * z)) (ball 0 1) := by
  refine hf.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_of_nonneg hρ.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hρ.2).trans_lt hz

/-- **Removing the zeros on a smaller disc**: if `f` has no zeros on the circle of radius `ρ < 1`,
then `f(ρz) = B(z) g(z)` for `|z| ≤ 1`, where `B` is a finite Blaschke product and `g` is analytic
and without zeros near the closed disc. Hence `|f(ρz)| ≤ |g(z)|` for `|z| ≤ 1`, with equality for
`|z| = 1`. -/
theorem exists_blaschkeProduct_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (n : ι → ℕ) (g : ℂ → ℂ), (∀ i, ‖a i‖ < 1) ∧
      AnalyticOnNhd ℂ g (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (ρ * z) = TauCeti.blaschkeProduct a n z * g z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f (ρ * z)‖ ≤ ‖g z‖) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ‖f (ρ * z)‖ = ‖g z‖ := by
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 ρ) :=
    (hf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hρ.2)
  obtain ⟨ι, _, a, n, G, ha, hG, hG0, heq⟩ := hfa.exists_blaschkeProduct_div_mul_eq h0
  have hmaps : ∀ z ∈ closedBall (0 : ℂ) 1, (ρ : ℂ) * z ∈ closedBall (0 : ℂ) ρ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
    exact mul_le_of_le_one_right hρ.1.le hz
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hfac : ∀ z ∈ closedBall (0 : ℂ) 1,
      f (ρ * z) = TauCeti.blaschkeProduct a n z * G (ρ * z) := fun z hz ↦ by
    rw [heq _ (hmaps z hz), mul_div_cancel_left₀ z hρ']
  refine ⟨ι, inferInstance, a, n, fun z ↦ G (ρ * z), ha, fun z hz ↦ ?_,
    fun z hz ↦ hG0 _ (hmaps z hz), hfac, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hG _ (hmaps z hz)).comp (f := fun w : ℂ ↦ (ρ : ℂ) * w)
      (analyticAt_const.mul analyticAt_id)
  · rw [hfac z hz, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (TauCeti.norm_blaschkeProduct_le_one
      (fun i ↦ (ha i).le) (mem_closedBall_zero_iff.1 hz))
  · rw [hfac z (sphere_subset_closedBall hz), norm_mul, TauCeti.norm_blaschkeProduct_eq_one
      (fun i ↦ (ha i).le) (mem_sphere_zero_iff_norm.1 hz), one_mul]

/-- The zeros of a function analytic in the disc that does not vanish identically are countable. -/
private lemma countable_zeros (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : ¬ EqOn f 0 (ball 0 1)) : {z ∈ ball (0 : ℂ) 1 | f z = 0}.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_iff_nhdsNE.2 fun x hx ↦ ?_)
  by_contra h
  refine hf0 ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 1).isPreconnected hx.1 ?_)
  exact (accPt_iff_frequently_nhdsNE.1 ⟨h⟩).mono fun z hz ↦ hz.2

/-- If `f` is holomorphic in the disc and does not vanish identically, there are radii tending to
`1` such that `f` has no zeros on the circles of these radii. -/
theorem exists_seq_radius_forall_ne_zero (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ ρ : ℕ → ℝ, (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto ρ atTop (𝓝 1) ∧
      ∀ n, ∀ z ∈ sphere (0 : ℂ) (ρ n), f z ≠ 0 := by
  have hc : (norm '' {z ∈ ball (0 : ℂ) 1 | f z = 0}).Countable := (countable_zeros hf hf0).image _
  obtain ⟨u, -, hu, hu1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  choose ρ hρ hI using fun n ↦ (hc.dense_compl ℝ).exists_between (hu n).2
  refine ⟨ρ, fun n ↦ ⟨(hu n).1.trans (hI n).1, (hI n).2⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le
    hu1 tendsto_const_nhds (fun n ↦ (hI n).1.le) fun n ↦ (hI n).2.le, fun n z hz hfz ↦ ?_⟩
  have hz' : ‖z‖ = ρ n := mem_sphere_zero_iff_norm.1 hz
  exact hρ n ⟨z, ⟨mem_ball_zero_iff.2 (hz' ▸ (hI n).2), hfz⟩, hz'⟩

/-- Real powers of a holomorphic function without zeros in a simply connected open set: there is a
holomorphic `G` without zeros with `|G| = |g|^s`. -/
theorem exists_norm_eq_rpow_of_isSimplyConnected {U : Set ℂ} (hU : IsSimplyConnected U)
    (hUo : IsOpen U) (hg : DifferentiableOn ℂ g U) (h0 : ∀ z ∈ U, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  obtain ⟨L, hL, hLg⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hU hUo hg
    fun ⟨z, hz, hgz⟩ ↦ h0 z hz hgz
  refine ⟨fun z ↦ Complex.exp (s * L z), (hL.const_mul _).cexp, fun z hz ↦
    ⟨Complex.exp_ne_zero _, ?_⟩⟩
  have h : Complex.exp (L z) = g z := hLg hz
  rw [← h, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, mul_comm, Real.exp_mul]

/-- Real powers of a holomorphic function without zeros in a disc: there is a holomorphic `G`
without zeros with `|G| = |g|^s`. -/
theorem exists_norm_eq_rpow {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (h0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  have : ContractibleSpace (ball (0 : ℂ) R) := Metric.contractibleSpace_ball hR
  exact exists_norm_eq_rpow_of_isSimplyConnected
    (SimplyConnectedSpace.ofContractible (ball (0 : ℂ) R)) isOpen_ball hg h0 s

/-- Real powers of a function analytic and without zeros near the closed disc. -/
private lemma exists_norm_eq_rpow_closedBall (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  have hopen : IsOpen ({z | AnalyticAt ℂ g z} ∩ g ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z (hz : AnalyticAt ℂ g z) ↦ hz.continuousAt.continuousWithinAt)
      (isOpen_analyticAt ℂ g) isOpen_compl_singleton
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen
    fun z hz ↦ ⟨hg z hz, h0 z hz⟩
  rw [thickening_closedBall hδ zero_le_one] at h
  obtain ⟨G, hG, hGn⟩ := exists_norm_eq_rpow (g := g) (R := δ + 1) (by linarith)
    (fun z hz ↦ (h hz).1.differentiableAt.differentiableWithinAt) (fun z hz ↦ (h hz).2) s
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 (δ + 1) := closedBall_subset_ball (by linarith)
  exact ⟨G, (hG.analyticOnNhd isOpen_ball).mono hsub, fun z hz ↦ hGn z (hsub hz)⟩

/-- If `|g| = |G|^{q/p}` in the disc, then `‖g‖_p^p = ‖G‖_q^q`. -/
theorem hardyNorm_rpow_of_norm_eq_rpow {G : ℂ → ℂ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : ContinuousOn g (ball 0 1)) (hG : ContinuousOn G (ball 0 1))
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖G z‖ ^ (q / p)) :
    hardyNorm (ENNReal.ofReal p) g ^ p = hardyNorm (ENNReal.ofReal q) G ^ q := by
  rw [hardyNorm_ofReal_eq_iSup hp hg, hardyNorm_ofReal_eq_iSup hq hG]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ congrArg ENNReal.ofReal ?_
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  have hz' : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr.1] at hz
    exact mem_ball_zero_iff.2 (hz ▸ hr.2)
  simp only [h z hz', ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ q hp.ne']

/-- The data of the factorization on the disc of radius `ρ < 1`. -/
private lemma exists_factor_radius {p : ℝ} (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0) :
    ∃ B g G : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f (ρ * z) = B z * g z ∧ ‖B z‖ ≤ 1 ∧ g z ≠ 0 ∧
        ‖g z‖ = ‖G z‖ ^ (2 / p) ∧ ‖G z‖ = ‖g z‖ ^ (p / 2)) ∧
      hardyNorm 2 G ^ 2 ≤ hardyNorm (ENNReal.ofReal p) f ^ p := by
  obtain ⟨-, -, -, -, g, -, hg, hg0, -, hle, heq⟩ := exists_blaschkeProduct_dilate hf hρ h0
  obtain ⟨G, hG, hGg⟩ := exists_norm_eq_rpow_closedBall hg hg0 (p / 2)
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    hg.differentiableOn.mono ball_subset_closedBall
  refine ⟨fun z ↦ f (ρ * z) / g z, g, G,
    (differentiableOn_comp_mul hf (Ioo_subset_Icc_self hρ)).div hgd fun z hz ↦
      hg0 z (ball_subset_closedBall hz), hgd,
    hG.differentiableOn.mono ball_subset_closedBall, fun z hz ↦ ?_, ?_⟩
  · have hz' := ball_subset_closedBall hz
    refine ⟨(div_mul_cancel₀ _ (hg0 z hz')).symm, ?_, hg0 z hz', ?_, (hGg z hz').2⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (hle z hz') (norm_nonneg _)
    · rw [(hGg z hz').2, ← Real.rpow_mul (norm_nonneg _),
        show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  have hmem : ∀ t : UnitAddCircle, (toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t ↦ by simp
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hint : eLpNorm (fun t : UnitAddCircle ↦ G (toCircle t)) 2 haarAddCircle ^ (2 : ℝ) =
      eLpNorm (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) (ENNReal.ofReal p) haarAddCircle
        ^ p := by
    have hGc : Continuous fun t : UnitAddCircle ↦ G (toCircle t) :=
      hG.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_toCircle)
        fun t ↦ by simp
    have key (u : UnitAddCircle → ℂ) (hu : Continuous u) {q : ℝ} (hq : 0 < q) :
        eLpNorm u (ENNReal.ofReal q) haarAddCircle ^ q = ∫⁻ t, ‖u t‖ₑ ^ q ∂haarAddCircle := by
      rw [TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow hu.eNorm.aemeasurable hq,
        eLpNorm_eNorm _ hu.aestronglyMeasurable]
    rw [← h2, key _ hGc two_pos,
      key _ (continuous_comp_mul_toCircle hf.continuousOn (Ioo_subset_Ico_self hρ)) hp]
    refine lintegral_congr fun t ↦ ?_
    have ht := sphere_subset_closedBall (hmem t)
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, (hGg _ ht).2, heq _ (hmem t),
      ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ p two_ne_zero]
  rw [hardyNorm_eq_eLpNorm (hG.differentiableOn.diffContOnCl_ball subset_rfl), ← ENNReal.rpow_two,
    hint]
  gcongr
  exact eLpNorm_circle_le_hardyNorm _ f hρ

/-- A family of functions with `‖G‖₂² ≤ N` is uniformly bounded on the compact sets of the disc. -/
private lemma exists_bound_of_hardyNorm_le {G : ℕ → ℂ → ℂ} {N : ℝ≥0∞} (hN : N ≠ ∞)
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hGN : ∀ n, hardyNorm 2 (G n) ^ 2 ≤ N) {K : Set ℂ} (hK : K ⊆ ball 0 1)
    (hKc : IsCompact K) : ∃ M, ∀ n, ∀ z ∈ K, ‖G n z‖ ≤ M := by
  obtain ⟨s, hs, hKs⟩ := exists_pos_lt_subset_ball one_pos hKc.isClosed hK
  refine ⟨Real.sqrt (N.toReal / (1 - s ^ 2)), fun n z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hzs : ‖z‖ < s := mem_ball_zero_iff.1 (hKs hz)
  have h1 : 0 < 1 - s ^ 2 := by
    have := pow_lt_one₀ hs.1.le hs.2 two_ne_zero
    linarith
  have hfin : hardyNorm 2 (G n) < ∞ :=
    (ENNReal.pow_lt_top_iff.1 ((hGN n).trans_lt hN.lt_top)).resolve_right two_ne_zero
  have h2 := MemHardy.norm_sq_mul_le ⟨hG n, hfin⟩ (mem_ball_zero_iff.1 (hK hz))
  have h3 : (hardyNorm 2 (G n)).toReal ^ 2 ≤ N.toReal := by
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono hN (hGN n)
  rw [le_div_iff₀ h1]
  refine le_trans ?_ (h2.trans h3)
  gcongr

/-- A bound on the `L²` norms on the circles passes to pointwise limits (Fatou). -/
private lemma hardyNorm_two_le_of_tendsto {G : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {C : ℝ≥0∞}
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1)) (hH : DifferentiableOn ℂ H (ball 0 1))
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ G n z) atTop (𝓝 (H z)))
    (hC : ∀ n, hardyNorm 2 (G n) ≤ C) : hardyNorm 2 H ≤ C := by
  refine iSup₂_le fun r hr ↦ ?_
  have hr' := Ioo_subset_Ico_self hr
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (continuous_comp_mul_toCircle (hG n).continuousOn hr').aestronglyMeasurable) _
    (continuous_comp_mul_toCircle hH.continuousOn hr').aestronglyMeasurable
    (ae_of_all _ fun t ↦ hlim _ (mul_toCircle_mem_ball hr' t))).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
      (eLpNorm_circle_le_hardyNorm 2 (G n) hr).trans (hC n)))

/-- Montel's theorem for the three factors. -/
private lemma exists_subseq_tendsto {B g G : ℕ → ℂ → ℂ} {p : ℝ} (hp : 0 < p) {N : ℝ≥0∞}
    (hN : N ≠ ∞) (hB : ∀ n, DifferentiableOn ℂ (B n) (ball 0 1))
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball 0 1))
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hB1 : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖B n z‖ ≤ 1)
    (hgG : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖g n z‖ = ‖G n z‖ ^ (2 / p))
    (hGN : ∀ n, hardyNorm 2 (G n) ^ 2 ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : ℂ → ℂ × ℂ × ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ (B (φ k) z, g (φ k) z, G (φ k) z)) H atTop
        (ball 0 1) := by
  have hbd : TauCeti.IsLocallyBoundedOn (fun n z ↦ (B n z, g n z, G n z)) (ball (0 : ℂ) 1) := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K hK hKc ↦ ?_
    obtain ⟨M, hM⟩ := exists_bound_of_hardyNorm_le hN hG hGN hK hKc
    refine ⟨max 1 (max (M ^ (2 / p)) M), fun n z hz ↦ ?_⟩
    simp only [Prod.norm_def]
    refine max_le_max (hB1 n z (hK hz)) (max_le_max ?_ (hM n z hz))
    rw [hgG n z (hK hz)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM n z hz) (div_nonneg zero_le_two hp.le)
  obtain ⟨φ, H, hφ, hH, hlim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (hB n).prodMk ((hg n).prodMk (hG n))) hbd
  exact ⟨φ, hφ, H, hH, hlim⟩

/-- A relation `|u| = |v|^s` passes to the limit. -/
private lemma norm_eq_rpow_of_tendsto {u v : ℕ → ℂ} {a b : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (h : ∀ k, ‖u k‖ = ‖v k‖ ^ s) :
    ‖a‖ = ‖b‖ ^ s :=
  tendsto_nhds_unique hu.norm ((hv.norm.rpow_const (Or.inr hs)).congr fun k ↦ (h k).symm)

/-- The factorization of Riesz with the inequality `‖G‖₂² ≤ ‖f‖_p^p`. -/
private lemma exists_riesz_factorization_le {p : ℝ} (hp : 0 < p)
    (hf : MemHardy (ENNReal.ofReal p) f) (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ B G : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ 1) ∧
      MemHardy 2 G ∧ (∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) ∧
      (∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, f z = B z * g z) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖G z‖ ^ (2 / p)) ∧
      hardyNorm 2 G ^ 2 ≤ hardyNorm (ENNReal.ofReal p) f ^ p := by
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_seq_radius_forall_ne_zero hf.differentiableOn hf0
  choose B g G hB hg hG hfac hGN using fun n ↦
    exists_factor_radius hp hf.differentiableOn (hρ n) (hρ0 n)
  have hN : hardyNorm (ENNReal.ofReal p) f ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le hf.hardyNorm_lt_top.ne
  obtain ⟨φ, hφ, H, hH, hlim⟩ := exists_subseq_tendsto hp hN hB hg hG
    (fun n z hz ↦ (hfac n z hz).2.1) (fun n z hz ↦ (hfac n z hz).2.2.2.1) hGN
  have hgd : DifferentiableOn ℂ (fun z ↦ (H z).2.1) (ball 0 1) := hH.snd.fst
  have hGd : DifferentiableOn ℂ (fun z ↦ (H z).2.2) (ball 0 1) := hH.snd.snd
  have hBl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ B (φ k) z) atTop (𝓝 (H z).1) :=
    fun z hz ↦ (hlim.tendsto_at hz).fst_nhds
  have hgl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ g (φ k) z) atTop (𝓝 (H z).2.1) :=
    fun z hz ↦ (hlim.tendsto_at hz).snd_nhds.fst_nhds
  have hGl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ G (φ k) z) atTop (𝓝 (H z).2.2) :=
    fun z hz ↦ (hlim.tendsto_at hz).snd_nhds.snd_nhds
  have hfBg : ∀ z ∈ ball (0 : ℂ) 1, f z = (H z).1 * (H z).2.1 := fun z hz ↦ by
    refine tendsto_nhds_unique ?_ ((hBl z hz).mul (hgl z hz))
    have hcont : ContinuousAt f z :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
    have h : Tendsto (fun k ↦ (ρ (φ k) : ℂ) * z) atTop (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp
        (hρ1.comp hφ.tendsto_atTop)).mul_const z
    exact (hcont.tendsto.comp h).congr fun k ↦ (hfac (φ k) z hz).1
  have hgne : ∀ z ∈ ball (0 : ℂ) 1, (H z).2.1 ≠ 0 := by
    have huc : UniformContinuous fun x : ℂ × ℂ × ℂ ↦ x.2.1 :=
      uniformContinuous_fst.comp uniformContinuous_snd
    have hconv : TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) (fun z ↦ (H z).2.1) atTop
        (ball 0 1) := huc.comp_tendstoLocallyUniformlyOn hlim
    refine (TauCeti.hurwitz isOpen_ball (convex_ball 0 1).isPreconnected
      (Eventually.of_forall fun k ↦ hg (φ k)) hconv
      (Frequently.of_forall fun k z hz ↦ (hfac (φ k) z hz).2.2.1)).resolve_right
      fun h ↦ hf0 fun z hz ↦ ?_
    rw [hfBg z hz, h z hz, mul_zero, Pi.zero_apply]
  have hnorm : hardyNorm 2 (fun z ↦ (H z).2.2) ^ 2 ≤
      hardyNorm (ENNReal.ofReal p) f ^ p := by
    refine (ENNReal.rpow_two _).symm.le.trans ((ENNReal.le_rpow_inv_iff two_pos).1
      (hardyNorm_two_le_of_tendsto (fun k ↦ hG (φ k)) hGd hGl fun k ↦ ?_))
    exact (ENNReal.le_rpow_inv_iff two_pos).2 ((ENNReal.rpow_two _).le.trans (hGN (φ k)))
  refine ⟨fun z ↦ (H z).1, fun z ↦ (H z).2.2, hH.fst, fun z hz ↦ ?_, ⟨hGd, ?_⟩, fun z hz ↦ ?_,
    ⟨fun z ↦ (H z).2.1, hgd, hfBg, fun z hz ↦
      norm_eq_rpow_of_tendsto (div_nonneg zero_le_two hp.le) (hgl z hz) (hGl z hz)
        fun k ↦ (hfac (φ k) z hz).2.2.2.1⟩, hnorm⟩
  · exact le_of_tendsto' (hBl z hz).norm fun k ↦ (hfac (φ k) z hz).2.1
  · exact (ENNReal.pow_lt_top_iff.1 (hnorm.trans_lt hN.lt_top)).resolve_right two_ne_zero
  · have h : 0 < ‖(H z).2.2‖ := by
      rw [norm_eq_rpow_of_tendsto (div_nonneg hp.le zero_le_two) (hGl z hz) (hgl z hz)
        fun k ↦ (hfac (φ k) z hz).2.2.2.2]
      exact Real.rpow_pos_of_pos (norm_pos_iff.2 (hgne z hz)) _
    exact norm_pos_iff.1 h

/-- **Riesz's factorization**: for `0 < p < ∞`, a function `f ∈ H^p` that is not identically zero
is `f = B g` in the disc, where `B` and `g` are holomorphic, `|B| ≤ 1`, `g` has no zeros and
`‖g‖_p = ‖f‖_p`. Moreover `|g| = |G|^{2/p}`, where `G ∈ H²` has no zeros and
`‖G‖_2^2 = ‖f‖_p^p`. -/
theorem exists_riesz_factorization {p : ℝ} (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f)
    (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ B g G : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ 1) ∧
      MemHardy (ENNReal.ofReal p) g ∧ (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = B z * g z) ∧
      hardyNorm (ENNReal.ofReal p) g = hardyNorm (ENNReal.ofReal p) f ∧
      MemHardy 2 G ∧ (∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖G z‖ ^ (2 / p)) ∧
      hardyNorm 2 G ^ 2 = hardyNorm (ENNReal.ofReal p) f ^ p := by
  obtain ⟨B, G, hBd, hB, hG, hG0, ⟨g, hgd, hfg, hgG⟩, hle⟩ :=
    exists_riesz_factorization_le hp hf hf0
  have hpow := hardyNorm_rpow_of_norm_eq_rpow hp two_pos hgd.continuousOn
    hG.differentiableOn.continuousOn hgG
  rw [ENNReal.ofReal_ofNat, ENNReal.rpow_two] at hpow
  have hfg_le : hardyNorm (ENNReal.ofReal p) f ≤ hardyNorm (ENNReal.ofReal p) g := by
    refine iSup₂_mono fun r hr ↦ ?_
    have hr' := Ioo_subset_Ico_self hr
    refine eLpNorm_mono (continuous_comp_mul_toCircle hf.differentiableOn.continuousOn
      hr').aestronglyMeasurable fun t ↦ ?_
    have hz := mul_toCircle_mem_ball hr' t
    rw [hfg _ hz, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hB _ hz)
  have hgf : hardyNorm (ENNReal.ofReal p) g = hardyNorm (ENNReal.ofReal p) f :=
    le_antisymm ((ENNReal.rpow_le_rpow_iff hp).1 (hpow ▸ hle)) hfg_le
  refine ⟨B, g, G, hBd, hB, ⟨hgd, hgf ▸ hf.hardyNorm_lt_top⟩, fun z hz ↦ ?_, hfg, hgf, hG, hG0,
    hgG, by rw [← hpow, hgf]⟩
  rw [← norm_pos_iff, hgG z hz]
  exact Real.rpow_pos_of_pos (norm_pos_iff.2 (hG0 z hz)) _

end AnalysisToolkit
