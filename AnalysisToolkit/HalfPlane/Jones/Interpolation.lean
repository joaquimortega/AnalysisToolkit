/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.HarmonicComp
public import AnalysisToolkit.HalfPlane.CarlesonDelta
public import AnalysisToolkit.HalfPlane.Interpolation
public import AnalysisToolkit.Measures.LayerCakeExp
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Convex.SimplyConnected
public import TauCeti.Analysis.PDE.Harnack.Basic

/-!
# Jones's interpolation formula in the upper half-plane

An explicit solution of the interpolation problem `f(z_j) = w_j` by a bounded holomorphic function.
Let `g` be holomorphic in the upper half-plane, `g(i) = 1`, and let `u` be a harmonic majorant of
`|g|`. Put `g_j(z) = g((z - x_j) / y_j)` for `z_j = x_j + i y_j`, and let `B_j` be the Blaschke
product of the points `z_k`, `k ≠ j`. The formula is

`f(z) = ∑_j w_j B_j(z) / B_j(z_j) · g_j(z) · exp (-a (G_j(z) - G_j(z_j)))`,

where `Re G_n(z) = ∑_{y_j ≤ y_n} u((z - x_j) / y_j) / |B_j(z_j)|` and `a > 0`.

This is the formula of Jones with values at points as data. His formula for the equation `∂̄u = ν`,
with a measure as datum, is in `AnalysisToolkit.HalfPlane.Jones.Solution`. It uses a similar
exponential weight and is a different statement; neither is deduced here from the other.

## Main definitions

* `halfPlaneToI a z = (z - Re a) / Im a`: the affine map of the half-plane that sends `a` to `i`.
* `jonesConst Z u = sup_n Re G_n(z_n)`, in `ℝ≥0∞`.

## Main results

* `jones_interpolation_formula`: if `jonesConst Z u < ∞`, the series converges absolutely to a
  holomorphic solution of the problem, with `|f| ≤ sup |w_j| exp (a jonesConst Z u) / a`.
* `hInftyInterpConst_le_exp_mul_jonesConst`: `M(Z) ≤ e jonesConst Z u`.
* `jonesConst_mono`: the constant increases with the majorant.
* `pseudoHyperbolicHalfPlane_halfPlaneToI`: the pseudohyperbolic distance is invariant.
* `exists_re_hasSum_of_harmonicOnNhd`: a series of nonnegative harmonic functions on a simply
  connected open set that converges at one point is the real part of a holomorphic function.

**Provenance.** `InterpolationConstant/{Defs, Jones}.lean` of MR2036925 (same author, Apache-2.0).
Changes: `u` is any harmonic majorant of `|g|` (in the source the least one); `B_j` is the Blaschke
product and not a function with the same modulus; no assumption that the points are distinct or the
family countable, which follow from `jonesConst Z u < ∞`; the estimate of the exponential weight is
deduced from `lintegral_exp_neg_measure_sublevel_le_one`.
-/

@[expose] public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ENNReal Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ} {a z : ℂ} {g : ℂ → ℂ} {u : ℂ → ℝ}

/-! ## The affine maps -/

/-- The affine map `z ↦ (z - Re a) / Im a`. If `Im a > 0` it maps the upper half-plane onto itself
and sends `a` to `i`. -/
def halfPlaneToI (a z : ℂ) : ℂ := (z - (a.re : ℂ)) / (a.im : ℂ)

/-- `Im ((z - Re a) / Im a) = Im z / Im a`. -/
@[simp]
theorem im_halfPlaneToI (a z : ℂ) : (halfPlaneToI a z).im = z.im / a.im := by
  rw [halfPlaneToI, div_ofReal_im, sub_im, ofReal_im, sub_zero]

/-- `z ↦ (z - Re a) / Im a` maps the upper half-plane into itself if `Im a > 0`. -/
theorem im_halfPlaneToI_pos (ha : 0 < a.im) (hz : 0 < z.im) : 0 < (halfPlaneToI a z).im := by
  rw [im_halfPlaneToI]
  exact div_pos hz ha

/-- `z ↦ (z - Re a) / Im a` sends `a` to `i` if `Im a ≠ 0`. -/
theorem halfPlaneToI_self (ha : a.im ≠ 0) : halfPlaneToI a a = I := by
  have h : a - (a.re : ℂ) = (a.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [halfPlaneToI, h, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 ha)]

/-- `z ↦ (z - Re a) / Im a` is an entire function. -/
theorem differentiable_halfPlaneToI (a : ℂ) : Differentiable ℂ (halfPlaneToI a) :=
  (differentiable_id.sub_const _).div_const _

/-- If `u` is harmonic in the upper half-plane, so is `z ↦ u((z - Re a) / Im a)`, for
`Im a > 0`. -/
theorem harmonicOnNhd_comp_halfPlaneToI (hu : HarmonicOnNhd u upperHalfPlaneSet) (ha : 0 < a.im) :
    HarmonicOnNhd (fun z ↦ u (halfPlaneToI a z)) upperHalfPlaneSet :=
  hu.comp_analyticOnNhd (fun _ _ ↦ (differentiable_halfPlaneToI a).analyticAt _)
    fun _ hz ↦ im_halfPlaneToI_pos ha hz

/-- The pseudohyperbolic distance is invariant under `z ↦ (z - Re a) / Im a`, for `Im a ≠ 0`. -/
theorem pseudoHyperbolicHalfPlane_halfPlaneToI (ha : a.im ≠ 0) (z w : ℂ) :
    pseudoHyperbolicHalfPlane (halfPlaneToI a z) (halfPlaneToI a w) =
      pseudoHyperbolicHalfPlane z w := by
  have h : (a.im : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  simp only [pseudoHyperbolicHalfPlane, halfPlaneToI, map_div₀, map_sub, conj_ofReal]
  rw [div_sub_div_same, div_sub_div_same, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    div_div_div_cancel_right₀ h]

/-! ## Tools -/

/-- The lower Riemann sum of `∫₀^∞ e^{-t} dt`: `∑_j t_j exp (-∑_{y_k ≤ y_j} t_k) ≤ 1`. It is the
atomic case of `lintegral_exp_neg_measure_sublevel_le_one`. -/
theorem sum_mul_exp_neg_sum_le_one {κ : Type*} (S : Finset κ) (y t : κ → ℝ)
    (ht : ∀ j ∈ S, 0 ≤ t j) :
    ∑ j ∈ S, t j * Real.exp (-∑ k ∈ S with y k ≤ y j, t k) ≤ 1 := by
  classical
  let _ : MeasurableSpace κ := ⊤
  set m : Measure κ := ∑ j ∈ S, ENNReal.ofReal (t j) • Measure.dirac j with hmdef
  have hm : ∀ q : κ → ℝ≥0∞, ∫⁻ x, q x ∂m = ∑ j ∈ S, ENNReal.ofReal (t j) * q j := fun q ↦ by
    simp only [hmdef, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac' _ measurable_from_top, smul_eq_mul]
  have hfin : IsFiniteMeasure m := ⟨by
    rw [← setLIntegral_one, Measure.restrict_univ, hm]
    exact ENNReal.sum_lt_top.2 fun j _ ↦ by simp⟩
  have hs : ∀ j, (m {k | y k ≤ y j}).toReal = ∑ k ∈ S with y k ≤ y j, t k := fun j ↦ by
    rw [← lintegral_indicator_one MeasurableSpace.measurableSet_top, hm, Finset.sum_filter,
      ENNReal.toReal_sum fun k _ ↦ by simp [indicator_apply]; split_ifs <;> simp]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases h : y k ≤ y j <;> simp [h, ht k hk]
  have h1 := lintegral_exp_neg_measure_sublevel_le_one m (h := y) measurable_from_top
  simp only [hs, hm] at h1
  rw [Finset.sum_congr rfl fun j hj ↦ (ENNReal.ofReal_mul (ht j hj)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j hj ↦ mul_nonneg (ht j hj) (Real.exp_nonneg _)] at h1
  exact ENNReal.ofReal_le_one.1 h1

/-- Harnack's inequality at two points, uniformly in a family: `v_j(z) ≤ C v_j(z₀)`. -/
private theorem exists_le_mul_of_harmonicOnNhd {κ : Type*} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsSimplyConnected Ω) {v : κ → ℂ → ℝ} (hv : ∀ j, HarmonicOnNhd (v j) Ω)
    (h0 : ∀ j, ∀ z ∈ Ω, 0 ≤ v j z) {z₀ z : ℂ} (hz₀ : z₀ ∈ Ω) (hz : z ∈ Ω) :
    ∃ C : ℝ, ∀ j, v j z ≤ C * v j z₀ := by
  obtain ⟨C, -, hC⟩ := ((isCompact_singleton (x := z)).insert z₀).harnack_inequality hΩ
    hΩc.isPathConnected.isConnected.isPreconnected (by rintro ζ (rfl | rfl) <;> assumption)
  exact ⟨C, fun j ↦ hC _ (hv j) (h0 j) z (by simp) z₀ (by simp)⟩

/-- The case of a countable family of `exists_re_hasSum_of_harmonicOnNhd`. -/
private theorem exists_re_hasSum_of_countable {κ : Type*} [Countable κ] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsSimplyConnected Ω) {v : κ → ℂ → ℝ} (hv : ∀ j, HarmonicOnNhd (v j) Ω)
    (h0 : ∀ j, ∀ z ∈ Ω, 0 ≤ v j z) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hs : Summable fun j ↦ v j z₀) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G Ω ∧ ∀ z ∈ Ω, HasSum (fun j ↦ v j z) (G z).re := by
  have hsum : ∀ z ∈ Ω, Summable fun j ↦ v j z := by
    intro z hz
    obtain ⟨C, hC⟩ := exists_le_mul_of_harmonicOnNhd hΩ hΩc hv h0 hz₀ hz
    exact Summable.of_nonneg_of_le (fun j ↦ h0 j z hz) hC (hs.mul_left C)
  choose H hH hHv using fun j ↦ (hv j).exists_analyticOnNhd_re_eq_of_isSimplyConnected hΩ hΩc
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
  set E : ℕ → ℂ → ℂ := fun m z ↦ cexp (-∑ j ∈ S m, H j z) with hE
  have hEnorm : ∀ m, ∀ z ∈ Ω, ‖E m z‖ = Real.exp (-∑ j ∈ S m, v j z) := by
    intro m z hz
    simp only [hE, norm_exp, neg_re, re_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ hHv j hz]
  have hEd : ∀ m, DifferentiableOn ℂ (E m) Ω := fun m ↦
    (DifferentiableOn.fun_sum fun j _ ↦ (hH j).differentiableOn).neg.cexp
  have hEle : ∀ m, ∀ z ∈ Ω, ‖E m z‖ ≤ 1 := fun m z hz ↦ by
    rw [hEnorm m z hz, Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun j _ ↦ h0 j z hz
  obtain ⟨F, φ, hφ, hFd, -, hlim⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_norm_le hΩ hEd hEle
  have hF : ∀ z ∈ Ω, ‖F z‖ = Real.exp (-∑' j, v j z) := by
    intro z hz
    refine tendsto_nhds_unique (hlim.tendsto_at hz).norm ?_
    simp only [hEnorm _ z hz]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((hsum z hz).hasSum.comp (hS.comp hφ.tendsto_atTop)).neg)
  obtain ⟨L, hLd, hL⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hΩc hΩ hFd (by
    rintro ⟨z, hz, h⟩
    have := hF z hz
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this)
  refine ⟨-L, hLd.neg, fun z hz ↦ ?_⟩
  have h : ‖cexp (L z)‖ = Real.exp (-∑' j, v j z) := by
    rw [← hF z hz, ← hL hz, Function.comp_apply]
  rw [norm_exp, Real.exp_eq_exp] at h
  have e : ((-L) z).re = ∑' j, v j z := by simp [h]
  rw [e]
  exact (hsum z hz).hasSum

/-- A series of nonnegative harmonic functions on a simply connected open set that converges at one
point converges at every point, and its sum is the real part of a holomorphic function. -/
theorem exists_re_hasSum_of_harmonicOnNhd {κ : Type*} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsSimplyConnected Ω) {v : κ → ℂ → ℝ} (hv : ∀ j, HarmonicOnNhd (v j) Ω)
    (h0 : ∀ j, ∀ z ∈ Ω, 0 ≤ v j z) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hs : Summable fun j ↦ v j z₀) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G Ω ∧ ∀ z ∈ Ω, HasSum (fun j ↦ v j z) (G z).re := by
  set A := Function.support fun j ↦ v j z₀
  have : Countable A := hs.countable_support.to_subtype
  obtain ⟨G, hG, hGs⟩ := exists_re_hasSum_of_countable hΩ hΩc (v := fun j : A ↦ v j)
    (fun j ↦ hv j) (fun j ↦ h0 j) hz₀
    (hs.comp_injective (i := ((↑) : A → κ)) Subtype.val_injective)
  refine ⟨G, hG, fun z hz ↦ (hasSum_subtype_iff_of_support_subset (f := fun j ↦ v j z)
    fun j hj ↦ ?_).1 (hGs z hz)⟩
  -- by Harnack's inequality the terms that vanish at `z₀` vanish everywhere
  by_contra hjA
  obtain ⟨C, hC⟩ := exists_le_mul_of_harmonicOnNhd hΩ hΩc hv h0 hz₀ hz
  have h1 := hC j
  rw [Function.notMem_support.1 hjA, mul_zero] at h1
  exact hj (le_antisymm h1 (h0 j z hz))

/-- A series of holomorphic functions on an open set whose finite sums of moduli are at most `C` has
a holomorphic sum. -/
private theorem differentiableOn_tsum_of_sum_norm_le {κ : Type*} [Countable κ] {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {T : κ → ℂ → ℂ} (hT : ∀ j, DifferentiableOn ℂ (T j) Ω) {C : ℝ}
    (hC : ∀ z ∈ Ω, ∀ S : Finset κ, ∑ j ∈ S, ‖T j z‖ ≤ C) :
    DifferentiableOn ℂ (fun z ↦ ∑' j, T j z) Ω := by
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
  obtain ⟨G, φ, hφ, hG, -, h⟩ := exists_subseq_tendstoLocallyUniformlyOn_of_norm_le hΩ
    (f := fun m z ↦ ∑ j ∈ S m, T j z) (fun m ↦ DifferentiableOn.fun_sum fun j _ ↦ hT j)
    fun m z hz ↦ (norm_sum_le _ _).trans (hC z hz _)
  refine hG.congr fun z hz ↦ tendsto_nhds_unique ?_ (h.tendsto_at hz)
  exact ((summable_of_sum_le (fun _ ↦ norm_nonneg _) (hC z hz)).of_norm.hasSum.comp hS).comp
    hφ.tendsto_atTop

/-! ## The constant of the formula -/

/-- The constant `sup_n ∑_{y_j ≤ y_n} u((z_n - x_j) / y_j) / |B_j(z_j)|` of Jones's formula, where
`z_j = x_j + i y_j` and `|B_j(z_j)| = ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)|`. Here `u` is a
harmonic majorant of the modulus of a holomorphic function `g` with `g(i) = 1`. This is the constant
for the majorant `u`, not its infimum over `g` and `u`. It is `0` for the empty family. -/
def jonesConst (Z : ι → ℂ) (u : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ n, ∑' j : {j // (Z j).im ≤ (Z n).im}, ENNReal.ofReal (u (halfPlaneToI (Z j) (Z n))) /
    ENNReal.ofReal (∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k))

/-- `jonesConst Z u ≤ jonesConst Z v` if `u ≤ v` in the upper half-plane. -/
theorem jonesConst_mono {v : ℂ → ℝ} (hZ : ∀ j, 0 < (Z j).im)
    (h : ∀ z ∈ upperHalfPlaneSet, u z ≤ v z) : jonesConst Z u ≤ jonesConst Z v :=
  iSup_mono fun n ↦ tsum_le_tsum fun _ ↦ ENNReal.div_le_div_right
    (ENNReal.ofReal_le_ofReal (h _ (im_halfPlaneToI_pos (hZ _) (hZ n)))) _

/-- If `jonesConst Z u < ∞` and `u(i) > 0`, all the products
`∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)|` are positive. -/
theorem tprod_pos_of_jonesConst_ne_top (hZ : ∀ j, 0 < (Z j).im) (hu : 0 < u I)
    (hc : jonesConst Z u ≠ ∞) (j : ι) :
    0 < ∏' k : {k // k ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z k) := by
  by_contra h0
  refine hc (top_unique (le_trans ?_ (le_iSup _ j)))
  refine le_trans ?_ (le_tsum _ ⟨j, le_rfl⟩)
  simp only [halfPlaneToI_self (hZ j).ne', ENNReal.ofReal_of_nonpos (not_lt.1 h0)]
  rw [ENNReal.div_zero (ENNReal.ofReal_pos.2 hu).ne']

/-- If `jonesConst Z u < ∞`, the series `∑_{y_j ≤ y_n} u((z_n - x_j) / y_j) / |B_j(z_j)|` converges
for each `n`, with sum at most `jonesConst Z u`. -/
theorem summable_and_tsum_le_jonesConst (hZ : ∀ j, 0 < (Z j).im)
    (hu : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) (huI : 0 < u I) (hc : jonesConst Z u ≠ ∞) (n : ι) :
    Summable (fun j : {j // (Z j).im ≤ (Z n).im} ↦ u (halfPlaneToI (Z j) (Z n)) /
        ∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k)) ∧
      ∑' j : {j // (Z j).im ≤ (Z n).im}, u (halfPlaneToI (Z j) (Z n)) /
        ∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k) ≤
          (jonesConst Z u).toReal := by
  have hP := tprod_pos_of_jonesConst_ne_top hZ huI hc
  set q : {j // (Z j).im ≤ (Z n).im} → ℝ := fun j ↦ u (halfPlaneToI (Z j) (Z n)) /
    ∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k)
  have h0 : ∀ j, 0 ≤ q j := fun j ↦
    div_nonneg (hu _ (im_halfPlaneToI_pos (hZ _) (hZ n))) (hP _).le
  have hle : ∑' j, ENNReal.ofReal (q j) ≤ jonesConst Z u := by
    unfold jonesConst
    exact le_iSup_of_le n (tsum_congr fun j ↦ ENNReal.ofReal_div_of_pos (hP _)).le
  have hne : ∑' j, ENNReal.ofReal (q j) ≠ ∞ := ne_top_of_le_ne_top hc hle
  have hr : ∀ j, (ENNReal.ofReal (q j)).toReal = q j := fun j ↦ ENNReal.toReal_ofReal (h0 j)
  refine ⟨(ENNReal.summable_toReal hne).congr hr, ?_⟩
  have h := ENNReal.toReal_mono hc hle
  rwa [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top, tsum_congr hr] at h

/-- `1 ≤ jonesConst Z u` for a nonempty family, if `u(i) ≥ 1`. -/
theorem one_le_jonesConst [Nonempty ι] (hZ : ∀ j, 0 < (Z j).im) (hu : 1 ≤ u I) :
    1 ≤ jonesConst Z u := by
  obtain ⟨n⟩ := ‹Nonempty ι›
  refine le_trans ?_ (le_iSup _ n)
  refine le_trans ?_ (le_tsum _ ⟨n, le_rfl⟩)
  simp only [halfPlaneToI_self (hZ n).ne']
  rw [ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.2 (one_pos.trans_le hu)).ne')
    (Or.inr ENNReal.ofReal_ne_top), one_mul]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hu)
  simpa using tprod_pseudoHyperbolicHalfPlane_le_prod (Z := fun k : {k // k ≠ n} ↦ Z k)
    (fun k ↦ (hZ k).le) (hZ n).le ∅

/-! ## The formula -/

/-- The partial sums of the moduli of the terms of the formula are at most `K e^{a c} / a`, with
`c = jonesConst Z u` and `|w_j| ≤ K`. Here `P j` is `|B_j(z_j)|`. -/
private lemma sum_norm_jonesTerm_le {P : ι → ℝ} (hP : ∀ j, 0 < P j) (hZ : ∀ j, 0 < (Z j).im)
    (hgu : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z) {B G : ι → ℂ → ℂ}
    (hB : ∀ j, ∀ z ∈ upperHalfPlaneSet, ‖B j z‖ ≤ 1) (hBP : ∀ j, ‖B j (Z j)‖ = P j)
    (hG : ∀ n, ∀ z ∈ upperHalfPlaneSet, HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦
      u (halfPlaneToI (Z j) z) / P j) (G n z).re)
    {c : ℝ} (hc : ∀ n, (G n (Z n)).re ≤ c) {a K : ℝ} {w : ι → ℂ} (ha : 0 < a) (hK : 0 ≤ K)
    (hw : ∀ j, ‖w j‖ ≤ K) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (S : Finset ι) :
    ∑ j ∈ S, ‖w j * (B j z / B j (Z j)) * g (halfPlaneToI (Z j) z) *
      cexp (-a * (G j z - G j (Z j)))‖ ≤ K * (Real.exp (a * c) / a) := by
  have hu : ∀ j, 0 ≤ u (halfPlaneToI (Z j) z) := fun j ↦
    (norm_nonneg _).trans (hgu _ (im_halfPlaneToI_pos (hZ j) hz))
  set t : ι → ℝ := fun j ↦ a * (u (halfPlaneToI (Z j) z) / P j) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ mul_nonneg ha.le (div_nonneg (hu j) (hP j).le)
  have key : ∀ j ∈ S, ‖w j * (B j z / B j (Z j)) * g (halfPlaneToI (Z j) z) *
      cexp (-a * (G j z - G j (Z j)))‖ ≤ K * (Real.exp (a * c) / a) *
        (t j * Real.exp (-∑ k ∈ S with (Z k).im ≤ (Z j).im, t k)) := by
    intro j _
    have hfil : ∑ k ∈ S with (Z k).im ≤ (Z j).im, t k ≤ a * (G j z).re := by
      have h := sum_le_hasSum (S.subtype fun k ↦ (Z k).im ≤ (Z j).im)
        (fun k _ ↦ div_nonneg (hu k) (hP k).le) (hG j z hz)
      rw [Finset.sum_subtype_eq_sum_filter (f := fun k ↦ u (halfPlaneToI (Z k) z) / P k)] at h
      rw [ht, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h ha.le
    have hexp : ‖cexp (-a * (G j z - G j (Z j)))‖ ≤
        Real.exp (a * c) * Real.exp (-∑ k ∈ S with (Z k).im ≤ (Z j).im, t k) := by
      rw [norm_exp, ← Real.exp_add, Real.exp_le_exp, neg_mul, neg_re, re_ofReal_mul, sub_re]
      have := mul_le_mul_of_nonneg_left (hc j) ha.le
      linarith
    have hBz : ‖B j z / B j (Z j)‖ ≤ 1 / P j := by
      rw [norm_div, hBP j]
      exact div_le_div_of_nonneg_right (hB j z hz) (hP j).le
    have hPj := hP j
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖w j‖ * ‖B j z / B j (Z j)‖ * ‖g (halfPlaneToI (Z j) z)‖ *
          ‖cexp (-a * (G j z - G j (Z j)))‖
        ≤ K * (1 / P j) * u (halfPlaneToI (Z j) z) *
          (Real.exp (a * c) * Real.exp (-∑ k ∈ S with (Z k).im ≤ (Z j).im, t k)) := by
          have := hu j
          gcongr
          · exact hw j
          · exact hgu _ (im_halfPlaneToI_pos (hZ j) hz)
      _ = _ := by
          simp only [ht]
          field_simp
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg hK (div_nonneg (Real.exp_nonneg _) ha.le))
    (sum_mul_exp_neg_sum_le_one S (fun k ↦ (Z k).im) t fun j _ ↦ ht0 j)

/-- The holomorphic functions `G_n` of the formula, with
`Re G_n(z) = ∑_{y_j ≤ y_n} u((z - x_j) / y_j) / |B_j(z_j)|`. -/
private theorem exists_re_hasSum_div (hZ : ∀ j, 0 < (Z j).im)
    (hu : HarmonicOnNhd u upperHalfPlaneSet) (hu0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z)
    (huI : 0 < u I) (hc : jonesConst Z u ≠ ∞) (n : ι) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
      HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦ u (halfPlaneToI (Z j) z) /
        ∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k)) (G z).re := by
  have hP := tprod_pos_of_jonesConst_ne_top hZ huI hc
  refine exists_re_hasSum_of_harmonicOnNhd isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isSimplyConnected ⟨Z n, hZ n⟩) (z₀ := Z n)
    (v := fun (j : {j // (Z j).im ≤ (Z n).im}) z ↦ u (halfPlaneToI (Z j) z) /
        ∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k)) (fun j z hz ↦ ?_)
    (fun j z hz ↦ div_nonneg (hu0 _ (im_halfPlaneToI_pos (hZ _) hz)) (hP _).le) (hZ n)
    (summable_and_tsum_le_jonesConst hZ hu0 huI hc n).1
  have h := (harmonicOnNhd_comp_halfPlaneToI hu (hZ j) z hz).const_smul
    (c := (∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k))⁻¹)
  exact (harmonicAt_congr_nhds (.of_forall fun x ↦ by simp [div_eq_inv_mul])).1 h

/-- **Jones's interpolation formula.** Let `g` be holomorphic in the upper half-plane with
`g(i) = 1`, and let `u` be a harmonic majorant of `|g|` with `jonesConst Z u < ∞`. Then there are
holomorphic functions `G_n` with `Re G_n(z) = ∑_{y_j ≤ y_n} u((z - x_j) / y_j) / |B_j(z_j)|`, where
`z_j = x_j + i y_j` and `B_j` is the Blaschke product of the points `z_k`, `k ≠ j`, such that for
all `a > 0` and all bounded families `w` the series
`f(z) = ∑_j w_j B_j(z) / B_j(z_j) g((z - x_j) / y_j) exp (-a (G_j(z) - G_j(z_j)))`
converges to a holomorphic function with `f(z_j) = w_j` and
`|f| ≤ sup |w_j| exp (a jonesConst Z u) / a`. -/
theorem jones_interpolation_formula (hZ : ∀ j, 0 < (Z j).im)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hgI : g I = 1)
    (hu : HarmonicOnNhd u upperHalfPlaneSet) (hgu : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z)
    (hc : jonesConst Z u ≠ ∞) :
    ∃ G : ι → ℂ → ℂ,
      (∀ n, DifferentiableOn ℂ (G n) upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
        HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦ u (halfPlaneToI (Z j) z) /
          ∏' k : {k // k ≠ (j : ι)}, pseudoHyperbolicHalfPlane (Z j) (Z k)) (G n z).re) ∧
      ∀ (a : ℝ) (w : ι → ℂ) (K : ℝ), 0 < a → 0 ≤ K → (∀ j, ‖w j‖ ≤ K) →
        ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
          (∀ z ∈ upperHalfPlaneSet, HasSum (fun j ↦
            w j * (halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) z /
              halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) (Z j)) *
            g (halfPlaneToI (Z j) z) * cexp (-a * (G j z - G j (Z j)))) (f z)) ∧
          (∀ j, f (Z j) = w j) ∧
          ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ K * (Real.exp (a * (jonesConst Z u).toReal) / a) := by
  have hu0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z := fun z hz ↦ (norm_nonneg _).trans (hgu z hz)
  have huI : 0 < u I := one_pos.trans_le (by simpa [hgI] using hgu I (by simp))
  have hP := tprod_pos_of_jonesConst_ne_top hZ huI hc
  have : Countable ι := by
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨j⟩⟩
    · infer_instance
    · exact countable_of_summable_im_div hZ (summable_im_div_of_tprod_compl_ne_zero hZ j (hP j).ne')
  choose G hGd hG using fun n ↦ exists_re_hasSum_div hZ hu hu0 huI hc n
  have hGc : ∀ n, (G n (Z n)).re ≤ (jonesConst Z u).toReal := fun n ↦ by
    rw [← (hG n (Z n) (hZ n)).tsum_eq]
    exact (summable_and_tsum_le_jonesConst hZ hu0 huI hc n).2
  set B : ι → ℂ → ℂ := fun j ↦ halfPlaneBlaschkeProd fun k : {k // k ≠ j} ↦ Z k
  have hBd : ∀ j, DifferentiableOn ℂ (B j) upperHalfPlaneSet := fun j ↦
    differentiableOn_halfPlaneBlaschkeProd fun k ↦ hZ k
  have hB1 : ∀ j, ∀ z ∈ upperHalfPlaneSet, ‖B j z‖ ≤ 1 := fun j z hz ↦
    norm_halfPlaneBlaschkeProd_le_one (fun k ↦ hZ k) hz
  have hBP : ∀ j, ‖B j (Z j)‖ = ∏' k : {k // k ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z k) :=
    fun j ↦ norm_halfPlaneBlaschkeProd (Z := fun k : {k // k ≠ j} ↦ Z k) (fun k ↦ hZ k) (hZ j)
  refine ⟨G, fun n ↦ ⟨hGd n, hG n⟩, fun a w K ha hK hw ↦ ?_⟩
  set T : ι → ℂ → ℂ := fun j z ↦ w j * (B j z / B j (Z j)) * g (halfPlaneToI (Z j) z) *
    cexp (-a * (G j z - G j (Z j))) with hT
  have hle : ∀ z ∈ upperHalfPlaneSet, ∀ S : Finset ι, ∑ j ∈ S, ‖T j z‖ ≤
      K * (Real.exp (a * (jonesConst Z u).toReal) / a) := fun z hz S ↦
    sum_norm_jonesTerm_le hP hZ hgu hB1 hBP hG hGc ha hK hw hz S
  have hnorm : ∀ z ∈ upperHalfPlaneSet, Summable fun j ↦ ‖T j z‖ := fun z hz ↦
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (hle z hz)
  have hTd : ∀ j, DifferentiableOn ℂ (T j) upperHalfPlaneSet := fun j ↦
    ((((hBd j).div_const _).const_mul _).mul
      (hg.comp (differentiable_halfPlaneToI _).differentiableOn fun x hx ↦
        im_halfPlaneToI_pos (hZ j) hx)).mul (((hGd j).sub_const _).const_mul _).cexp
  refine ⟨fun z ↦ ∑' j, T j z,
    differentiableOn_tsum_of_sum_norm_le isOpen_upperHalfPlaneSet hTd hle,
    fun z hz ↦ (hnorm z hz).of_norm.hasSum, fun k ↦ ?_, fun z hz ↦ ?_⟩
  · have hBk : B k (Z k) ≠ 0 := norm_ne_zero_iff.1 ((hBP k).trans_ne (hP k).ne')
    have e : T k (Z k) = w k := by
      simp [hT, div_self hBk, halfPlaneToI_self (hZ k).ne', hgI]
    rw [← e]
    refine tsum_eq_single k fun j hj ↦ ?_
    have h0 : B j (Z k) = 0 :=
      halfPlaneBlaschkeProd_apply_self (fun k : {k // k ≠ j} ↦ Z k) ⟨k, hj.symm⟩
    simp [hT, h0]
  · exact (norm_tsum_le_tsum_norm (hnorm z hz)).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) (hle z hz))

/-- The bound of the constant of interpolation by Jones's formula: `M(Z) ≤ e jonesConst Z u`, if `u`
is a harmonic majorant of `|g|`, with `g` holomorphic in the upper half-plane and `g(i) = 1`. -/
theorem hInftyInterpConst_le_exp_mul_jonesConst (hZ : ∀ j, 0 < (Z j).im)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hgI : g I = 1)
    (hu : HarmonicOnNhd u upperHalfPlaneSet) (hgu : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z) :
    hInftyInterpConst Z ≤ ENNReal.ofReal (Real.exp 1) * jonesConst Z u := by
  have he : ENNReal.ofReal (Real.exp 1) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne'
  rcases eq_or_ne (jonesConst Z u) ∞ with hc | hc
  · rw [hc, ENNReal.mul_top he]
    exact le_top
  rcases isEmpty_or_nonempty ι with h | _
  · simp
  set c := (jonesConst Z u).toReal with hcdef
  have hc1 : 1 ≤ c := by
    simpa using ENNReal.toReal_mono hc
      (one_le_jonesConst hZ (by simpa [hgI] using hgu I (by simp)))
  have hc0 : 0 < c := one_pos.trans_le hc1
  obtain ⟨G, -, hf⟩ := jones_interpolation_formula hZ hg hgI hu hgu hc
  refine hInftyInterpConst_le fun w hw ↦ ?_
  obtain ⟨f, hfd, _, hfi, hfb⟩ := hf (1 / c) w 1 (by positivity) zero_le_one hw
  refine ⟨f, hfd, fun z hz ↦ ?_, hfi⟩
  have hb : ‖f z‖ ≤ Real.exp 1 * c := by
    have h := hfb z hz
    rwa [← hcdef, one_div_mul_cancel hc0.ne', one_mul, div_div_eq_mul_div, div_one] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

end AnalysisToolkit
