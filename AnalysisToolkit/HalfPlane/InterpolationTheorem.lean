/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.Division
public import AnalysisToolkit.HalfPlane.Jones.Interpolation
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# Carleson's interpolation theorem in the upper half-plane

A family `Z` of points of the upper half-plane is interpolating for the bounded holomorphic
functions if and only if it is uniformly separated, `δ(Z) > 0`, with explicit bounds of the constant
of interpolation `M(Z)`:

`1 / δ(Z) ≤ c_H(Z) ≤ M(Z) ≤ 2e c_H(Z) ≤ 2e (1 + 2 log (1 / δ(Z))) / δ(Z)`,

where `c_H(Z) = sup_k ∑_j 4 y_k y_j / |z_k - z̄_j|² / |B_j(z_j)|` is Havin's characteristic. The
lower bound of `M(Z)` is Carleson's duality argument for one test function, carried out in the unit
disc by the residue theorem; the upper bound is Jones's formula with `g(z) = -4 / (z + i)²`.

## Main definitions

* `havinConst Z`, in `ℝ≥0∞`: Havin's characteristic `c_H(Z)`.

## Main results

* `norm_sum_div_blaschke_le`: the residue theorem for `f / B` in the unit disc, `B` a finite
  Blaschke product.
* `havinConst_le_hInftyInterpConst`, `hInftyInterpConst_le_two_mul_exp_mul_havinConst`,
  `inv_carlesonDelta_le_havinConst`, `havinConst_le_log`: the four inequalities above.
* `hInftyInterpConst_le_log`: `M(Z) ≤ (2e + 4e log (1 / δ(Z))) / δ(Z)`.
* `isHInftyInterpolating_iff_carlesonDelta_pos`: Carleson's theorem.
* `isHInftyInterpolating_of_finite`: a finite family of distinct points is interpolating.

The characterization by separation and Carleson measures is in
`AnalysisToolkit.HalfPlane.CarlesonCharacterization`.

**Provenance.** `InterpolationConstant/{Defs, Majorant, Duality}.lean` of MR2036925 (same author,
Apache-2.0). Changes: only `0 < Im z_j` is assumed; that the points are distinct and the family
countable are consequences of each of the two conditions. The harmonic majorant of `4 / |z + i|²` is
given by a formula, and that it is the least one is not needed.
-/

@[expose] public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ENNReal Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ}

/-- Havin's characteristic `c_H(Z) = sup_k ∑_j 4 y_k y_j / |z_k - z̄_j|² / |B_j(z_j)|` of a family
of points `z_j = x_j + i y_j` of the upper half-plane, where
`|B_j(z_j)| = ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)|`. It is `0` for the empty family. -/
def havinConst (Z : ι → ℂ) : ℝ≥0∞ :=
  ⨆ k, ∑' j, ENNReal.ofReal (4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2) /
    ENNReal.ofReal (∏' l : {l // l ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z l))

/-! ## The residue theorem in the disc -/

/-- The residue estimate on the unit circle: if `q = h + ∑ r_j / (z - a_j)` there, with `h`
holomorphic in the disc and `‖q‖ ≤ C`, then `‖∑ r_j‖ ≤ C`. -/
private lemma norm_sum_le_of_eqOn_sphere {κ : Type*} (S : Finset κ) {a r : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) {h q : ℂ → ℂ} {C : ℝ}
    (hhd : DiffContOnCl ℂ h (Metric.ball 0 1)) (hhc : ContinuousOn h (Metric.sphere 0 1))
    (hdec : EqOn q (fun z ↦ h z + ∑ j ∈ S, r j * (z - a j)⁻¹) (Metric.sphere 0 1))
    (hC : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖q z‖ ≤ C) : ‖∑ j ∈ S, r j‖ ≤ C := by
  have hne : ∀ j ∈ S, ∀ z ∈ Metric.sphere (0 : ℂ) 1, z - a j ≠ 0 := fun j hj z hz h ↦
    (ha j hj).ne (sub_eq_zero.1 h ▸ mem_sphere_zero_iff_norm.1 hz)
  have hic : ∀ j ∈ S, ContinuousOn (fun z ↦ r j * (z - a j)⁻¹) (Metric.sphere 0 1) :=
    fun j hj ↦ continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ (hne j hj))
  have hint : (∮ z in C(0, 1), q z) = 2 * Real.pi * I * ∑ j ∈ S, r j := by
    rw [circleIntegral.integral_congr zero_le_one hdec,
      circleIntegral.integral_add (hhc.circleIntegrable zero_le_one)
        ((continuousOn_finsetSum S hic).circleIntegrable zero_le_one),
      (hhd.circleIntegral_eq_zero zero_le_one), zero_add,
      circleIntegral.integral_fun_sum fun j hj ↦ (hic j hj).circleIntegrable zero_le_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball
      (mem_ball_zero_iff.2 (ha j hj)), mul_comm]
  have hbound := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := 1) (C := C)
    (f := q) zero_le_one hC
  have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hint, norm_mul, h2pi, mul_one] at hbound
  exact le_of_mul_le_mul_left hbound Real.two_pi_pos

/-- Interpolation at the simple zeros `a_j`, `j ∈ S`, of `B`. Let `B(z) = (z - a_j) g_j(z)` with
`g_j(a_j) ≠ 0`, all functions being holomorphic in the open set `V`, where `B` has no other zeros.
Then `f = h B + ∑_j f(a_j) / g_j(a_j) · g_j` in `V`, with `h` holomorphic. -/
private lemma exists_eq_mul_add_sum {κ : Type*} (S : Finset κ) {a : κ → ℂ} (hinj : Set.InjOn a S)
    {V : Set ℂ} (hV : IsOpen V) {f B : ℂ → ℂ} {g : κ → ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hB : DifferentiableOn ℂ B V) (hg : ∀ j ∈ S, DifferentiableOn ℂ (g j) V)
    (hBg : ∀ j ∈ S, ∀ z, B z = (z - a j) * g j z) (hgne : ∀ j ∈ S, g j (a j) ≠ 0)
    (hzero : ∀ z ∈ V, B z = 0 → ∃ j ∈ S, z = a j) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, f z = h z * B z + ∑ j ∈ S, f (a j) / g j (a j) * g j z := by
  have hsimple : ∀ z ∈ V, B z = 0 → deriv B z ≠ 0 := by
    intro z hz h
    obtain ⟨j, hj, rfl⟩ := hzero z hz h
    have hd := ((hasDerivAt_id (a j)).sub_const (a j)).fun_mul
      ((hg j hj).differentiableAt (hV.mem_nhds hz)).hasDerivAt
    rw [show B = fun z ↦ (z - a j) * g j z from funext (hBg j hj),
      show deriv (fun z ↦ (z - a j) * g j z) (a j) = g j (a j) from hd.deriv.trans (by simp)]
    exact hgne j hj
  have hF0 : ∀ z ∈ V, B z = 0 → f z - ∑ j ∈ S, f (a j) / g j (a j) * g j z = 0 := by
    intro z hz h
    obtain ⟨j, hj, rfl⟩ := hzero z hz h
    rw [Finset.sum_eq_single_of_mem j hj fun i hi hij ↦ ?_, div_mul_cancel₀ _ (hgne j hj),
      sub_self]
    rw [hBg i hi] at h
    rw [(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun e ↦ hij (hinj hi hj e.symm)), mul_zero]
  obtain ⟨h, hhd, hh⟩ := exists_eq_mul_of_simple_zeros hV
    (hf.sub (DifferentiableOn.fun_sum fun j hj ↦ (hg j hj).const_mul _)) hB hsimple hF0
  exact ⟨h, hhd, fun z hz ↦ sub_eq_iff_eq_add.1 (hh z hz)⟩

/-- A finite Blaschke product `∏ (z - a_l) / (1 - ā_l z)` has modulus one on the unit circle. -/
private lemma norm_prod_blaschke_circle {κ : Type*} (S : Finset κ) {a : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖∏ l ∈ S, (z - a l) / (1 - conj (a l) * z)‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun l hl ↦ ?_
  rw [← TauCeti.blaschkeFactor_of_norm_lt_one (ha l hl),
    TauCeti.norm_blaschkeFactor_eq_one (ha l hl).le (mem_sphere_zero_iff_norm.1 hz)]

/-- The algebra of `exists_div_blaschke_eq_add_sum` at one point `z` of the unit circle. -/
private lemma div_eq_add_sum_of_eq_mul_add_sum {κ : Type*} [DecidableEq κ] (S : Finset κ)
    {a : κ → ℂ} (ha : ∀ j ∈ S, ‖a j‖ < 1) {f h B : ℂ → ℂ}
    (hBg : ∀ j ∈ S, ∀ z, B z = (z - a j) * ((1 - conj (a j) * z)⁻¹ *
      ∏ l ∈ S.erase j, (z - a l) / (1 - conj (a l) * z)))
    {z : ℂ} (hBz : B z ≠ 0) (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hfh : f z = h z * B z + ∑ j ∈ S, f (a j) / ((1 - conj (a j) * a j)⁻¹ *
      ∏ l ∈ S.erase j, (a j - a l) / (1 - conj (a l) * a j)) * ((1 - conj (a j) * z)⁻¹ *
        ∏ l ∈ S.erase j, (z - a l) / (1 - conj (a l) * z))) :
    f z / B z = h z + ∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      (∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))) * (z - a j)⁻¹ := by
  have hne : ∀ j ∈ S, z - a j ≠ 0 := fun j hj h ↦
    (ha j hj).ne (sub_eq_zero.1 h ▸ mem_sphere_zero_iff_norm.1 hz)
  rw [div_eq_iff hBz, hfh, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have e : 1 - conj (a j) * a j = ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']; push_cast; ring
  rw [e, div_mul_eq_div_div, div_inv_eq_mul, hBg j hj z, mul_assoc _ (z - a j)⁻¹,
    inv_mul_cancel_left₀ (hne j hj)]

/-- Partial fractions of `f / B` on the unit circle, `B(z) = ∏_{l ∈ S} (z - a_l) / (1 - ā_l z)`, for
a function `f` holomorphic in a neighbourhood `W` of the closed unit disc: the difference of `f / B`
and `∑_j r_j / (z - a_j)`, with `r_j = f(a_j) / B'(a_j)`, extends holomorphically to the disc. -/
private lemma exists_div_blaschke_eq_add_sum {κ : Type*} [DecidableEq κ] (S : Finset κ)
    {a : κ → ℂ} (ha : ∀ j ∈ S, ‖a j‖ < 1) (hinj : Set.InjOn a S) {f : ℂ → ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hsub : Metric.closedBall 0 1 ⊆ W) (hf : DifferentiableOn ℂ f W) :
    ∃ h : ℂ → ℂ, DiffContOnCl ℂ h (Metric.ball 0 1) ∧ ContinuousOn h (Metric.sphere 0 1) ∧
      EqOn (fun z ↦ f z / ∏ l ∈ S, (z - a l) / (1 - conj (a l) * z))
        (fun z ↦ h z + ∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
          (∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))) * (z - a j)⁻¹)
        (Metric.sphere 0 1) := by
  set b : κ → ℂ → ℂ := fun l z ↦ (z - a l) / (1 - conj (a l) * z)
  set B : ℂ → ℂ := fun z ↦ ∏ l ∈ S, b l z with hB
  set g : κ → ℂ → ℂ := fun j z ↦ (1 - conj (a j) * z)⁻¹ * ∏ l ∈ S.erase j, b l z with hg
  have hBg : ∀ j ∈ S, ∀ z, B z = (z - a j) * g j z := by
    intro j hj z
    simp only [hB, hg]
    rw [← Finset.mul_prod_erase S _ hj, ← mul_assoc, ← div_eq_mul_inv]
  set V : Set ℂ := W ∩ ⋂ l ∈ S, {z | 1 - conj (a l) * z ≠ 0}
  have hVo : IsOpen V := hW.inter <| isOpen_biInter_finset fun l _ ↦
    isOpen_ne_fun (by fun_prop) continuous_const
  have hVsub : Metric.closedBall 0 1 ⊆ V := fun z hz ↦
    ⟨hsub hz, mem_iInter₂.2 fun l hl ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.1 hz) (ha l hl)⟩
  have haV : ∀ j ∈ S, a j ∈ V := fun j hj ↦
    hVsub (mem_closedBall_zero_iff.2 (ha j hj).le)
  have hden : ∀ z ∈ V, ∀ l ∈ S, 1 - conj (a l) * z ≠ 0 := fun z hz l hl ↦
    mem_iInter₂.1 hz.2 l hl
  have hbd : ∀ l ∈ S, DifferentiableOn ℂ (b l) V := fun l hl ↦
    (differentiableOn_id.sub_const _).div
      ((differentiableOn_id.const_mul _).const_sub _) fun z hz ↦ hden z hz l hl
  have hgd : ∀ j ∈ S, DifferentiableOn ℂ (g j) V := fun j hj ↦
    (((differentiableOn_id.const_mul _).const_sub _).inv fun z hz ↦ hden z hz j hj).mul
      (DifferentiableOn.fun_finsetProd fun l hl ↦ hbd l (Finset.mem_of_mem_erase hl))
  have hgne : ∀ j ∈ S, g j (a j) ≠ 0 := by
    intro j hj
    refine mul_ne_zero (inv_ne_zero (hden _ (haV j hj) j hj))
      (Finset.prod_ne_zero_iff.2 fun l hl ↦ ?_)
    obtain ⟨hlj, hl⟩ := Finset.mem_erase.1 hl
    exact div_ne_zero (sub_ne_zero.2 fun h ↦ hlj (hinj hl hj h.symm))
      (hden _ (haV j hj) l hl)
  have hzero : ∀ z ∈ V, B z = 0 → ∃ j ∈ S, z = a j := by
    intro z hz h
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.1 h
    exact ⟨j, hj, sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right (hden z hz j hj))⟩
  obtain ⟨h, hhd, hfh⟩ := exists_eq_mul_add_sum S hinj hVo (hf.mono inter_subset_left)
    (DifferentiableOn.fun_finsetProd hbd) hgd hBg hgne hzero
  refine ⟨h, hhd.diffContOnCl_ball hVsub,
    hhd.continuousOn.mono (Metric.sphere_subset_closedBall.trans hVsub), fun z hz ↦ ?_⟩
  exact div_eq_add_sum_of_eq_mul_add_sum S ha hBg (norm_ne_zero_iff.1
    (by rw [norm_prod_blaschke_circle S ha hz]; exact one_ne_zero)) hz
    (hfh z (hVsub (Metric.sphere_subset_closedBall hz)))

/-- The estimate of `norm_sum_div_blaschke_le` for a function `f` holomorphic in a neighbourhood `W`
of the closed unit disc, with `|f| ≤ C` on the unit circle. -/
private lemma norm_sum_div_blaschke_le_aux {κ : Type*} [DecidableEq κ] (S : Finset κ) {a : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) (hinj : Set.InjOn a S) {f : ℂ → ℂ} {C : ℝ} {W : Set ℂ}
    (hW : IsOpen W) (hsub : Metric.closedBall 0 1 ⊆ W) (hf : DifferentiableOn ℂ f W)
    (hC : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
  obtain ⟨h, hhd, hhc, hdec⟩ := exists_div_blaschke_eq_add_sum S ha hinj hW hsub hf
  refine norm_sum_le_of_eqOn_sphere S ha hhd hhc hdec fun z hz ↦ ?_
  rw [norm_div, norm_prod_blaschke_circle S ha hz, div_one]
  exact hC z hz

/-- The residue theorem for `f / B` in the unit disc, where
`B(z) = ∏_{l ∈ S} (z - a_l) / (1 - ā_l z)` and `|f| ≤ C`: the sum of the residues `f(a_j) / B'(a_j)`
has modulus at most `C`. Here `B'(a_j) = (1 - |a_j|²)⁻¹ ∏_{l ≠ j} (a_j - a_l) / (1 - ā_l a_j)`. -/
theorem norm_sum_div_blaschke_le {κ : Type*} [DecidableEq κ] (S : Finset κ) {a : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) (hinj : Set.InjOn a S) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hC : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ‖∑ j ∈ S, f (t * a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
    intro t ht
    have hmaps : ∀ z : ℂ, ‖z‖ < 1 / t → (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, mul_comm]
      exact (lt_div_iff₀ ht.1).1 hz
    have h1t : 1 < 1 / t := (one_lt_div ht.1).2 ht.2
    refine norm_sum_div_blaschke_le_aux S ha hinj (f := fun z ↦ f (t * z))
      (W := Metric.ball 0 (1 / t)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball h1t) ?_ fun z hz ↦ ?_
    · exact hf.comp (differentiableOn_id.const_mul _) fun z hz ↦
        hmaps z (mem_ball_zero_iff.1 hz)
    · exact hC _ (hmaps z (by rwa [mem_sphere_zero_iff_norm.1 hz]))
  have hlim : ∀ j ∈ S, Tendsto (fun t : ℝ ↦ f (t * a j)) (𝓝[<] 1) (𝓝 (f (a j))) := by
    intro j hj
    have hfc : ContinuousAt f (a j) := (hf.differentiableAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (ha j hj)))).continuousAt
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * a j) (𝓝 1) (𝓝 (a j)) := by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)).mul_const (a j)
    exact (hfc.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (tendsto_finsetSum S fun j hj ↦
    ((hlim j hj).mul_const _).div_const _).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  exact key t ht

/-! ## The lower bound of the constant of interpolation -/

/-- The inequality `c_H(Z) ≤ M(Z)` for finite sums and finite products:
`∑_{j ∈ S} 4 y_k y_j / |z_k - z̄_j|² / ∏_{l ∈ S, l ≠ j} |(z_j - z_l) / (z_j - z̄_l)| ≤ M(Z)`, for
each index `k` and each finite set `S`. -/
theorem sum_div_prod_le_hInftyInterpConst [DecidableEq ι] (hZ : ∀ j, 0 < (Z j).im)
    (hM : hInftyInterpConst Z ≠ ∞) (k : ι) (S : Finset ι) :
    ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 /
      ∏ l ∈ S.erase j, pseudoHyperbolicHalfPlane (Z j) (Z l) ≤ (hInftyInterpConst Z).toReal := by
  have hZi := ((hInftyInterpConst_lt_top_iff hZ).1 (lt_top_iff_ne_top.2 hM)).injective
  have hk := hZ k
  set a : ι → ℂ := fun j ↦ (Z j - Z k) / (Z j - conj (Z k))
  have hψ : ∀ j, halfPlaneOfDisc (Z k) (a j) = Z j := fun j ↦ halfPlaneOfDisc_div hk (hZ j)
  have ha1 : ∀ j, ‖a j‖ < 1 := fun j ↦ pseudoHyperbolicHalfPlane_lt_one (hZ j) hk
  have hinj : Set.InjOn a S := fun i _ j _ h ↦ hZi (by rw [← hψ i, ← hψ j, h])
  set P : ι → ℂ := fun j ↦ ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j)) with hP
  have hPn : ∀ j, ‖P j‖ = ∏ l ∈ S.erase j, pseudoHyperbolicHalfPlane (Z j) (Z l) := fun j ↦ by
    rw [hP, norm_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← TauCeti.pseudoHyperbolicExpr_def, pseudoHyperbolicExpr_sub_div_sub_conj hk (hZ j) (hZ l)]
  have hPpos : ∀ j, 0 < ‖P j‖ := fun j ↦ by
    rw [hPn]
    refine Finset.prod_pos fun l hl ↦ pseudoHyperbolicHalfPlane_pos (hZ j) (hZ l) fun h ↦ ?_
    exact (Finset.mem_erase.1 hl).1 (hZi h).symm
  set w : ι → ℂ := fun j ↦ if j ∈ S then P j / (‖P j‖ : ℂ) else 0 with hw
  have hw1 : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ by
    simp only [hw]
    split_ifs
    · rw [norm_div, norm_real, norm_norm, div_self (hPpos j).ne']
    · simp
  obtain ⟨f, hfd, hfb, hfi⟩ :=
    exists_interpolation_of_hInftyInterpConst_ne_top hZ hM hw1
  have hmaps := (bijOn_halfPlaneOfDisc hk).mapsTo
  have h := norm_sum_div_blaschke_le S (a := a) (f := f ∘ halfPlaneOfDisc (Z k))
    (C := (hInftyInterpConst Z).toReal) (fun j _ ↦ ha1 j) hinj
    (hfd.comp (differentiableOn_halfPlaneOfDisc _) hmaps)
    fun z hz ↦ (hfb _ (hmaps hz)).trans_eq (mul_one _)
  set T : ι → ℝ := fun j ↦ 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 /
    ∏ l ∈ S.erase j, pseudoHyperbolicHalfPlane (Z j) (Z l) with hT
  have e : ∑ j ∈ S, (f ∘ halfPlaneOfDisc (Z k)) (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) / P j =
      ((∑ j ∈ S, T j : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : 1 - ‖a j‖ ^ 2 = 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 := by
      -- `‖a j‖` is by definition `ρ(z_j, z_k)`
      change 1 - pseudoHyperbolicHalfPlane (Z j) (Z k) ^ 2 = _
      rw [pseudoHyperbolicHalfPlane_comm, one_sub_pseudoHyperbolicHalfPlane_sq
        (sub_conj_ne_zero_of_im_add_pos (add_pos hk (hZ j)))]
    have h2 : P j ≠ 0 := norm_pos_iff.1 (hPpos j)
    have h3 : (‖P j‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hPpos j).ne'
    rw [Function.comp_apply, hψ, hfi, h1]
    simp only [hw, ite_eq_left hj, hT, ← hPn]
    rw [ofReal_div _ ‖P j‖]
    field_simp
  -- unfold `P` in the residue estimate
  change ‖∑ j ∈ S, (f ∘ halfPlaneOfDisc (Z k)) (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) / P j‖ ≤ _ at h
  rw [e, norm_real] at h
  exact (le_abs_self _).trans h

/-- The lower bound of the constant of interpolation: `c_H(Z) ≤ M(Z)`. -/
theorem havinConst_le_hInftyInterpConst (hZ : ∀ j, 0 < (Z j).im) :
    havinConst Z ≤ hInftyInterpConst Z := by
  classical
  rcases eq_or_ne (hInftyInterpConst Z) ∞ with hM | hM
  · rw [hM]; exact le_top
  have hZi := ((hInftyInterpConst_lt_top_iff hZ).1 (lt_top_iff_ne_top.2 hM)).injective
  refine iSup_le fun k ↦ ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S₀ ↦ ?_
  set t : ι → ℝ := fun j ↦ 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ div_nonneg
    (mul_nonneg (mul_nonneg zero_le_four (hZ k).le) (hZ j).le) (sq_nonneg _)
  set P : Finset ι → ι → ℝ := fun S j ↦ ∏ l ∈ S.erase j, pseudoHyperbolicHalfPlane (Z j) (Z l)
  have hlim : ∀ j, Tendsto (fun S ↦ P S j) atTop
      (𝓝 (∏' l : {l // l ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z l))) := by
    intro j
    have hsub : Tendsto (fun S : Finset ι ↦ S.subtype (· ≠ j)) atTop atTop :=
      tendsto_atTop_finset_of_monotone
        (fun S T h x hx ↦ Finset.mem_subtype.2 (h (Finset.mem_subtype.1 hx)))
        fun x ↦ ⟨{x.val}, Finset.mem_subtype.2 (Finset.mem_singleton_self _)⟩
    refine ((multipliable_pseudoHyperbolicHalfPlane (Z := fun l : {l // l ≠ j} ↦ Z l)
      (fun l ↦ (hZ l).le) (hZ j).le).hasProd.comp hsub).congr fun S ↦ ?_
    rw [Function.comp_apply, Finset.prod_subtype_eq_prod_filter
      (f := fun l ↦ pseudoHyperbolicHalfPlane (Z j) (Z l)), Finset.filter_ne']
  have htend : Tendsto (fun S ↦ ∑ j ∈ S₀, ENNReal.ofReal (t j) / ENNReal.ofReal (P S j)) atTop
      (𝓝 (∑ j ∈ S₀, ENNReal.ofReal (t j) /
        ENNReal.ofReal (∏' l : {l // l ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z l)))) :=
    tendsto_finsetSum _ fun j _ ↦ ENNReal.Tendsto.const_div
      (ENNReal.tendsto_ofReal (hlim j)) (Or.inr ENNReal.ofReal_ne_top)
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have hPpos : ∀ j, 0 < P S j := fun j ↦ Finset.prod_pos fun l hl ↦
    pseudoHyperbolicHalfPlane_pos (hZ j) (hZ l) fun h ↦ (Finset.mem_erase.1 hl).1 (hZi h).symm
  have h0 : ∀ j, 0 ≤ t j / P S j := fun j ↦ div_nonneg (ht0 j) (hPpos j).le
  rw [Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_div_of_pos (hPpos j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ h0 j, ← ENNReal.ofReal_toReal hM]
  exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg hS
    fun j _ _ ↦ h0 j).trans (sum_div_prod_le_hInftyInterpConst hZ hM k S))

/-! ## The upper bound -/

/-- `4 (y + 1) / |z + i|²`, `y = Im z`, is harmonic in the upper half-plane: it is the imaginary
part of `-4 / (z + i)`. -/
private lemma harmonicOnNhd_four_mul_div :
    HarmonicOnNhd (fun z : ℂ ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2) upperHalfPlaneSet := by
  intro z hz
  have h : z + I ≠ 0 := by
    simpa using sub_conj_ne_zero_of_im_add_pos (z := z) (w := I) (by simpa using add_pos hz one_pos)
  have hA : AnalyticAt ℂ (fun z : ℂ ↦ -4 / (z + I)) z := by fun_prop (disch := exact h)
  refine (harmonicAt_congr_nhds (.of_forall fun x ↦ ?_)).1 hA.harmonicAt_im
  rw [← normSq_eq_norm_sq]
  simp [div_eq_mul_inv, inv_im]
  ring

/-- The constant of Jones's formula for `g(z) = -4 / (z + i)²` and the harmonic majorant
`4 (Im z + 1) / |z + i|²` of `|g|` is at most `2 c_H(Z)`. -/
theorem jonesConst_le_two_mul_havinConst (hZ : ∀ j, 0 < (Z j).im) :
    jonesConst Z (fun z ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2) ≤ 2 * havinConst Z := by
  refine iSup_le fun n ↦ le_trans ?_ (mul_le_mul_right (le_iSup _ n) 2)
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (tsum_le_tsum fun j ↦ ?_)
    (tsum_comp_le_tsum_of_injective Subtype.val_injective _)
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj := hZ j
  have hn := hZ n
  have hj' : ((Z j).im : ℂ) ≠ 0 := ofReal_ne_zero.2 hj.ne'
  have hadd : halfPlaneToI (Z j) (Z n) + I = (Z n - conj (Z j)) / ((Z j).im : ℂ) := by
    rw [halfPlaneToI, eq_div_iff hj', add_mul, div_mul_cancel₀ _ hj']
    apply Complex.ext <;> simp
  have hne : 0 < ‖Z n - conj (Z j)‖ :=
    norm_pos_iff.2 (sub_conj_ne_zero_of_im_add_pos (add_pos hn hj))
  beta_reduce
  rw [im_halfPlaneToI, hadd, norm_div, norm_real, Real.norm_of_nonneg hj.le]
  have e : 4 * ((Z n).im / (Z j).im + 1) / (‖Z n - conj (Z j)‖ / (Z j).im) ^ 2 =
      4 * (Z j).im * ((Z n).im + (Z j).im) / ‖Z n - conj (Z j)‖ ^ 2 := by
    field_simp
  rw [e, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left j.property hj.le]

/-- The upper bound of the constant of interpolation: `M(Z) ≤ 2e c_H(Z)`. -/
theorem hInftyInterpConst_le_two_mul_exp_mul_havinConst (hZ : ∀ j, 0 < (Z j).im) :
    hInftyInterpConst Z ≤ ENNReal.ofReal (2 * Real.exp 1) * havinConst Z := by
  have hne : ∀ z ∈ upperHalfPlaneSet, z + I ≠ 0 := fun z hz ↦ by
    simpa using sub_conj_ne_zero_of_im_add_pos (z := z) (w := I) (by simpa using add_pos hz one_pos)
  have h := hInftyInterpConst_le_exp_mul_jonesConst (g := fun z ↦ -4 / (z + I) ^ 2) hZ
    (fun z hz ↦ ((differentiableAt_const _).fun_div
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (z + I) ^ 2) z)
      (pow_ne_zero 2 (hne z hz))).differentiableWithinAt)
    (by rw [← two_mul, mul_pow, I_sq]; norm_num) harmonicOnNhd_four_mul_div fun z hz ↦ by
      have hz' : 0 < z.im := hz
      rw [norm_div, norm_neg, norm_pow, RCLike.norm_ofNat]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  refine h.trans ((mul_le_mul_right (jonesConst_le_two_mul_havinConst hZ) _).trans_eq ?_)
  rw [mul_comm 2 (Real.exp 1), ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_ofNat,
    mul_assoc]

/-! ## Uniform separation -/

/-- The term `j = k` of the sum in `c_H(Z)`: `4 y² / |z - z̄|² = 1` for `y = Im z > 0`. -/
private lemma four_mul_im_div_self {z : ℂ} (hz : 0 < z.im) :
    4 * z.im * z.im / ‖z - conj z‖ ^ 2 = 1 := by
  rw [norm_sub_conj_self, abs_of_pos hz]
  field_simp
  ring

/-- The lower bound `1 / δ(Z) ≤ c_H(Z)`. -/
theorem inv_carlesonDelta_le_havinConst (hZ : ∀ j, 0 < (Z j).im) :
    (carlesonDelta Z)⁻¹ ≤ havinConst Z := by
  rw [carlesonDelta, ENNReal.inv_iInf]
  refine iSup_le fun k ↦ le_iSup_of_le k (le_trans (le_of_eq ?_) (le_tsum _ k))
  rw [four_mul_im_div_self (hZ k), ENNReal.ofReal_one, one_div]

/-- For a uniformly separated family,
`∑_{j ∈ S} 4 y_k y_j / |z_k - z̄_j|² ≤ 1 + 2 log (1 / δ(Z))`, for each index `k` and each finite set
`S` of indices. -/
theorem sum_four_mul_im_mul_im_div_le (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < carlesonDelta Z) (k : ι)
    (S : Finset ι) :
    ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 ≤
      1 + 2 * Real.log (1 / (carlesonDelta Z).toReal) := by
  classical
  have : Nonempty ι := ⟨k⟩
  have htop : carlesonDelta Z ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (carlesonDelta_le_one hZ)
  set δ := (carlesonDelta Z).toReal
  have hδ0 : 0 < δ := ENNReal.toReal_pos hδ.ne' htop
  have hk := hZ k
  set t : ι → ℝ := fun j ↦ 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ div_nonneg
    (mul_nonneg (mul_nonneg zero_le_four hk.le) (hZ j).le) (sq_nonneg _)
  have hpos : ∀ j ∈ S.erase k, 0 < pseudoHyperbolicHalfPlane (Z k) (Z j) := fun j hj ↦
    pseudoHyperbolicHalfPlane_pos hk (hZ j) fun h ↦
      (Finset.mem_erase.1 hj).1 (injective_of_carlesonDelta_pos hδ h).symm
  have hlog : ∀ j ∈ S.erase k, t j ≤ -2 * Real.log (pseudoHyperbolicHalfPlane (Z k) (Z j)) :=
    fun j hj ↦ by
      have h := Real.log_le_sub_one_of_pos (pow_pos (hpos j hj) 2)
      have h1 := one_sub_pseudoHyperbolicHalfPlane_sq
        (sub_conj_ne_zero_of_im_add_pos (add_pos hk (hZ j)))
      rw [Real.log_pow] at h
      push_cast at h
      simp only [ht]
      linarith
  have hprod : δ ≤ ∏ j ∈ S.erase k, pseudoHyperbolicHalfPlane (Z k) (Z j) :=
    (ofReal_le_carlesonDelta_iff hZ).1 (ENNReal.ofReal_toReal htop).le k _
      (Finset.notMem_erase k S)
  have hsum : ∑ j ∈ S.erase k, t j ≤ 2 * Real.log (1 / δ) := by
    refine (Finset.sum_le_sum hlog).trans ?_
    rw [← Finset.mul_sum, ← Real.log_prod fun j hj ↦ (hpos j hj).ne', one_div, Real.log_inv]
    have := Real.log_le_log hδ0 hprod
    linarith
  calc ∑ j ∈ S, t j ≤ ∑ j ∈ insert k (S.erase k), t j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset _ _)
          fun j _ _ ↦ ht0 j
    _ = 1 + ∑ j ∈ S.erase k, t j := by
        rw [Finset.sum_insert (Finset.notMem_erase _ _), ← four_mul_im_div_self hk]
    _ ≤ 1 + 2 * Real.log (1 / δ) := by linarith

/-- The upper bound `c_H(Z) ≤ (1 + 2 log (1 / δ(Z))) / δ(Z)`. -/
theorem havinConst_le_log (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < carlesonDelta Z) :
    havinConst Z ≤ ENNReal.ofReal
      ((1 + 2 * Real.log (1 / (carlesonDelta Z).toReal)) / (carlesonDelta Z).toReal) := by
  refine iSup_le fun k ↦ ?_
  have : Nonempty ι := ⟨k⟩
  have htop : carlesonDelta Z ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (carlesonDelta_le_one hZ)
  have hδ0 : 0 < (carlesonDelta Z).toReal := ENNReal.toReal_pos hδ.ne' htop
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have hle : ∀ j, carlesonDelta Z ≤
      ENNReal.ofReal (∏' l : {l // l ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z l)) := fun j ↦
    iInf_le _ j
  have hterm : ∀ j ∈ S, ENNReal.ofReal (4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2) /
      ENNReal.ofReal (∏' l : {l // l ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z l)) ≤
      ENNReal.ofReal (4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2) / carlesonDelta Z :=
    fun j _ ↦ ENNReal.div_le_div_left (hle j) _
  refine (Finset.sum_le_sum hterm).trans ?_
  simp_rw [div_eq_mul_inv _ (carlesonDelta Z)]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg
    (mul_nonneg (mul_nonneg zero_le_four (hZ k).le) (hZ j).le) (sq_nonneg _),
    ENNReal.ofReal_div_of_pos hδ0, ENNReal.ofReal_toReal htop]
  exact ENNReal.div_le_div_right
    (ENNReal.ofReal_le_ofReal (sum_four_mul_im_mul_im_div_le hZ hδ k S)) _

/-- The explicit bound of the constant of interpolation by Carleson's characteristic:
`M(Z) ≤ (2e + 4e log (1 / δ(Z))) / δ(Z)`. -/
theorem hInftyInterpConst_le_log (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < carlesonDelta Z) :
    hInftyInterpConst Z ≤ ENNReal.ofReal
      ((2 * Real.exp 1 + 4 * Real.exp 1 * Real.log (1 / (carlesonDelta Z).toReal)) /
        (carlesonDelta Z).toReal) := by
  refine ((hInftyInterpConst_le_two_mul_exp_mul_havinConst hZ).trans
    (mul_le_mul_right (havinConst_le_log hZ hδ) _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Carleson's interpolation theorem**: a family of points of the upper half-plane is
interpolating for the bounded holomorphic functions if and only if it is uniformly separated,
`δ(Z) = inf_j ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)| > 0`. -/
theorem isHInftyInterpolating_iff_carlesonDelta_pos (hZ : ∀ j, 0 < (Z j).im) :
    IsHInftyInterpolating Z ↔ 0 < carlesonDelta Z := by
  rw [← hInftyInterpConst_lt_top_iff hZ]
  refine ⟨fun hM ↦ ?_, fun hδ ↦ (hInftyInterpConst_le_log hZ hδ).trans_lt ENNReal.ofReal_lt_top⟩
  have h := ((inv_carlesonDelta_le_havinConst hZ).trans
    (havinConst_le_hInftyInterpConst hZ)).trans_lt hM
  exact pos_iff_ne_zero.2 (ENNReal.inv_ne_top.1 h.ne)

/-- A finite family of distinct points of the upper half-plane is interpolating for the bounded
holomorphic functions. -/
theorem isHInftyInterpolating_of_finite [Finite ι] (hZ : ∀ j, 0 < (Z j).im)
    (hinj : Function.Injective Z) : IsHInftyInterpolating Z := by
  rw [isHInftyInterpolating_iff_carlesonDelta_pos hZ, carlesonDelta]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j ↦
    ENNReal.ofReal (∏' k : {k // k ≠ j}, pseudoHyperbolicHalfPlane (Z j) (Z k)))
  have := Fintype.ofFinite ι
  classical
  rw [← hj, ENNReal.ofReal_pos, tprod_fintype]
  exact Finset.prod_pos fun k _ ↦
    pseudoHyperbolicHalfPlane_pos (hZ j) (hZ k) fun h ↦ k.property (hinj h).symm

end AnalysisToolkit
