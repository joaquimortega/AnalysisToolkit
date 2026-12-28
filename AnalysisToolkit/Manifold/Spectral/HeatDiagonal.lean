/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.HeatSum
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The heat kernel on the diagonal

`t^{m/2} ∑ e^{-t λ_i²} φ_i(y)² → (4π)^{-m/2}` as `t → 0`, uniformly in `y`, for the eigenfunctions
of the Laplacian on a compact Riemannian manifold without boundary. Duhamel's formula shows that the
coefficients of an approximate heat kernel are close in `ℓ²` to those of the heat kernel.

## Main results

* `SpectralSystem.IsLaplace.heat_diagonal`.

## Implementation notes

* In Duhamel's formula the monotonicity is used on `[0, T)`: the function is differentiable at `0`,
  so no separate limit at `0` is needed. The formula is applied for `T ≤ 1/2` and `T < s₀`.
* The Cauchy–Schwarz inequality for the error term is Tau Ceti's
  `sq_integral_mul_le_integral_sq_mul_integral_sq`.

**Provenance.** Second part of `BeurlingLandau/Manifold/Weyl.lean` of MR2956935 (same author,
Apache-2.0); long proofs divided.
-/

public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold HeatParametrix

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable {S : SpectralSystem M (riemannianVolume I M)}

omit [T2Space M] in
/-- The error term of an approximate heat kernel against a function of `L²` norm at most one. -/
private theorem abs_integral_mul_error_le {C₀ s₀ : ℝ} {g g' : M → ℝ → M → ℝ}
    (hg : IsApproxHeatKernel I C₀ s₀ g g') (y : M) {u : M → ℝ} (hu : Continuous u)
    (hu1 : ∫ x, u x ^ 2 ∂riemannianVolume I M ≤ 1) {T s : ℝ} (hT : 0 < T) (hs : T / 2 ≤ s)
    (hs' : s < s₀) :
    |∫ x, u x * (g' y s x - laplaceBeltrami I (g y s) x) ∂riemannianVolume I M| ≤
      √C₀ * √((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2)) * T ^ (-(finrank ℝ E : ℝ) / 4) * (√s)⁻¹ := by
  set m : ℝ := (finrank ℝ E : ℝ)
  have hC₀ := hg.C_pos
  have hs0 : 0 < s := by linarith
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (m / 2) := Real.rpow_pos_of_pos two_pos _
  set Tm : ℝ := T ^ (-m / 4) with hTm
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y s) :=
    (hg.contMDiff y _ hs0 hs').of_le (by exact WithTop.coe_le_coe.2 le_top)
  set e : M → ℝ := fun x ↦ g' y s x - laplaceBeltrami I (g y s) x
  have hec : Continuous e := (hg.continuous_deriv y hs0 hs').sub (continuous_laplaceBeltrami hg2)
  change |∫ x, u x * e x ∂riemannianVolume I M| ≤ _
  have h4 : ∫ x, e x ^ 2 ∂riemannianVolume I M ≤ C₀ * (2 : ℝ) ^ (m / 2) * Tm ^ 2 * s⁻¹ := by
    refine (hg.integral_error_sq y _ hs0 hs').trans ?_
    have h5 : s ^ (-m / 2) ≤ (2 : ℝ) ^ (m / 2) * Tm ^ 2 := by
      have h6 : s ^ (-m / 2) ≤ (T / 2) ^ (-m / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hs
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
      refine h6.trans_eq ?_
      rw [Real.div_rpow hT.le two_pos.le, neg_div, Real.rpow_neg two_pos.le, div_inv_eq_mul,
        mul_comm, hTm, ← Real.rpow_mul_natCast hT.le]
      congr 2
      push_cast
      ring
    rw [show -1 - m / 2 = -1 + -m / 2 by ring, Real.rpow_add hs0, Real.rpow_neg_one]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
      (inv_nonneg.2 hs0.le)) hC₀.le) (le_of_eq (by ring))
  have h7 : (∫ x, u x * e x ∂riemannianVolume I M) ^ 2 ≤
      (∫ x, u x ^ 2 ∂riemannianVolume I M) * ∫ x, e x ^ 2 ∂riemannianVolume I M :=
    sq_integral_mul_le_integral_sq_mul_integral_sq
      (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hec.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt h2m.le,
    Real.sq_sqrt hs0.le]
  exact h7.trans ((mul_le_of_le_one_left (integral_nonneg fun x ↦ sq_nonneg _) hu1).trans h4)

/-- A bound for the pairings with all unit vectors is a bound for the norm. -/
private theorem sum_sq_le_of_forall_unit {ι : Type*} (F : Finset ι) (d : ι → ℝ) {R : ℝ}
    (h : ∀ c : ι → ℝ, ∑ i ∈ F, c i ^ 2 ≤ 1 → ∑ i ∈ F, c i * d i ≤ R) :
    ∑ i ∈ F, d i ^ 2 ≤ R ^ 2 := by
  set N : ℝ := ∑ i ∈ F, d i ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact sq_nonneg _
  have hr : 0 < √N := Real.sqrt_pos.2 h0
  have h1 := h (fun i ↦ d i / √N) (le_of_eq (by
    simp only [div_pow, Real.sq_sqrt hN0]
    rw [← Finset.sum_div, ← hN, div_self h0.ne']))
  have h2 : ∑ i ∈ F, d i / √N * d i = √N := by
    have : ∀ i, d i / √N * d i = d i ^ 2 / √N := fun i ↦ by ring
    simp only [this]
    rw [← Finset.sum_div, ← hN, Real.div_sqrt]
  rw [h2] at h1
  have h3 := pow_le_pow_left₀ hr.le h1 2
  rwa [Real.sq_sqrt hN0] at h3

/-- The derivative of `t ↦ ∫ u(t) g(y, T - t)`, `u` the heat flow of a unit vector of coefficients,
is `O(T^{-m/4} (T - t)^{-1/2})`. -/
private theorem abs_integral_heatSum_error_le (h : S.IsLaplace I) {Ch C₀ s₀ : ℝ} (hCh : 0 < Ch)
    (hheat : ∀ y : M, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)) ∧
        ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) ≤ Ch * t ^ (-(finrank ℝ E : ℝ) / 2))
    {g g' : M → ℝ → M → ℝ} (hg : IsApproxHeatKernel I C₀ s₀ g g') (y : M) {T t : ℝ} (hT : 0 < T)
    (hT2 : T ≤ 1 / 2) (hTs : T < s₀) (h1 : 0 ≤ t) (h2 : t < T) {F : Finset S.ι} {c : S.ι → ℝ}
    (hc : ∑ i ∈ F, c i ^ 2 ≤ 1) :
    |∫ x, (heatSumDeriv S F c t x * g y (T - t) x - heatSum S F c t x * g' y (T - t) x)
        ∂riemannianVolume I M| ≤
      (√Ch * C₀ + √C₀ * √((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2))) * T ^ (-(finrank ℝ E : ℝ) / 4) *
        (√(T - t))⁻¹ := by
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := √Ch * C₀ + √C₀ * √((2 : ℝ) ^ (m / 2))
  set Tm : ℝ := T ^ (-m / 4)
  have hTm0 : 0 < Tm := Real.rpow_pos_of_pos hT _
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set u : ℝ → M → ℝ := heatSum S F c with hu
  set u' : ℝ → M → ℝ := heatSumDeriv S F c
  have hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiff_heatSum h F c
  have huc : ∀ t, Continuous (u t) := fun t ↦ (hsm t).continuous
  have hΔ : ∀ t x, laplaceBeltrami I (u t) x = u' t x := fun t x ↦
    h.laplaceBeltrami_sum_mul F _ x
  have hs0 : 0 < T - t := by linarith
  have hs : T - t < s₀ := by linarith
  have hsq : 0 < √(T - t) := Real.sqrt_pos.2 hs0
  have hg'c := hg.continuous_deriv y hs0 hs
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y (T - t)) := (hg.contMDiff y _ hs0 hs).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  have hu2 : ContMDiff I 𝓘(ℝ) 2 (u t) := (hsm t).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  set e : M → ℝ := fun x ↦ g' y (T - t) x - laplaceBeltrami I (g y (T - t)) x
  have hec : Continuous e := hg'c.sub (continuous_laplaceBeltrami hg2)
  have hJe : ∫ x, (u' t x * g y (T - t) x - u t x * g' y (T - t) x) ∂riemannianVolume I M =
      -∫ x, u t x * e x ∂riemannianVolume I M := by
    have h0 := integral_laplaceBeltrami_add_mul_sub 0 hu2 hg2 hg'c
    simpa only [zero_mul, add_zero, zero_sub, hΔ] using h0
  rw [hJe, abs_neg]
  rcases le_total (T / 2) t with ht | ht
  · have hub : ∀ x, |u t x| ≤ √Ch * Tm := fun x ↦
      abs_sum_exp_mul_le hCh hheat hT hT2 ht h2.le hc x
    have h8 : ‖∫ x, u t x * e x ∂riemannianVolume I M‖ ≤
        ∫ x, √Ch * Tm * |e x| ∂riemannianVolume I M := by
      refine norm_integral_le_of_norm_le ((hi _ hec.abs).const_mul _)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hub x) (abs_nonneg _)
    rw [integral_const_mul] at h8
    have h9 : ∫ x, |e x| ∂riemannianVolume I M ≤ C₀ * (√(T - t))⁻¹ := by
      refine (hg.integral_error y _ hs0 hs).trans_eq ?_
      rw [neg_div, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
    refine h8.trans ((mul_le_mul_of_nonneg_left h9 (by positivity)).trans ?_)
    have h10 : √Ch * C₀ ≤ C₁ := le_add_of_nonneg_right (by positivity)
    refine le_trans (le_of_eq (by ring : _ = √Ch * C₀ * Tm * (√(T - t))⁻¹)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hTm0.le)
      (inv_nonneg.2 hsq.le)
  · have h3 : ∫ x, u t x ^ 2 ∂riemannianVolume I M ≤ 1 := by
      rw [hu, integral_sq_heatSum]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hc
      rw [mul_pow]
      refine mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le ?_)
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg h1 (sq_nonneg _)
    refine (abs_integral_mul_error_le hg y (huc t) h3 hT (s := T - t) (by linarith) hs).trans ?_
    have h10 : √C₀ * √((2 : ℝ) ^ (m / 2)) ≤ C₁ := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hTm0.le)
      (inv_nonneg.2 hsq.le)

/-- Duhamel's formula paired with a unit vector of coefficients. -/
private theorem sum_mul_coef_sub_le (h : S.IsLaplace I) {Ch C₀ s₀ : ℝ} (hCh : 0 < Ch)
    (hheat : ∀ y : M, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)) ∧
        ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) ≤ Ch * t ^ (-(finrank ℝ E : ℝ) / 2))
    {g g' : M → ℝ → M → ℝ} (hg : IsApproxHeatKernel I C₀ s₀ g g') (y : M) {T : ℝ} (hT : 0 < T)
    (hTs : T < s₀) (hT2 : T ≤ 1 / 2) (F : Finset S.ι) {c : S.ι → ℝ} (hc : ∑ i ∈ F, c i ^ 2 ≤ 1) :
    ∑ i ∈ F, c i * (S.φ i y * Real.exp (-T * S.freq i ^ 2) - S.coef (g y T) i) ≤
      2 * (√Ch * C₀ + √C₀ * √((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2))) *
        T ^ (-(finrank ℝ E : ℝ) / 4) * √T := by
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := √Ch * C₀ + √C₀ * √((2 : ℝ) ^ (m / 2))
  have : 0 < C₁ :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.2 hCh) hC₀) (by positivity)
  set Tm : ℝ := T ^ (-m / 4)
  set R : ℝ := 2 * C₁ * Tm * √T with hR
  have : 0 ≤ R := by positivity
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgT := hg.continuous y hT hTs
  set u : ℝ → M → ℝ := heatSum S F c with hu
  set u' : ℝ → M → ℝ := heatSumDeriv S F c
  have hcu : Continuous (fun p : ℝ × M ↦ u p.1 p.2) := (continuous_heatSum F c).1
  have hcu' : Continuous (fun p : ℝ × M ↦ u' p.1 p.2) := (continuous_heatSum F c).2
  have hdu : ∀ t x, HasDerivAt (fun t ↦ u t x) (u' t x) t := hasDerivAt_heatSum F c
  set J : ℝ → ℝ := fun t ↦ ∫ x, u t x * g y (T - t) x ∂riemannianVolume I M with hJ
  set J' : ℝ → ℝ := fun t ↦
    ∫ x, (u' t x * g y (T - t) x - u t x * g' y (T - t) x) ∂riemannianVolume I M
  have hderiv : ∀ t, 0 ≤ t → t < T → HasDerivAt J (J' t) t := fun t h1 h2 ↦
    hg.hasDerivAt_integral_mul y hcu hcu' hdu h2 (by linarith)
  have hbound : ∀ t, 0 ≤ t → t < T → |J' t| ≤ C₁ * Tm * (√(T - t))⁻¹ := fun t h1 h2 ↦
    abs_integral_heatSum_error_le h hCh hheat hg y hT hT2 hTs h1 h2 hc
  -- monotonicity
  have hd' : ∀ (σ t : ℝ), 0 ≤ t → t < T →
      HasDerivAt (fun t ↦ σ * J t + 2 * (C₁ * Tm) * √(T - t))
        (σ * J' t - C₁ * Tm * (√(T - t))⁻¹) t := by
    intro σ t h1 h2
    have h0 : T - t ≠ 0 := (sub_pos.2 h2).ne'
    have h3 := (((hasDerivAt_id t).const_sub T).sqrt h0).const_mul (2 * (C₁ * Tm))
    refine (((hderiv t h1 h2).const_mul σ).add h3).congr_deriv ?_
    simp only [id]
    ring
  have hmono : ∀ σ : ℝ, |σ| = 1 → ∀ t ∈ Set.Ico 0 T, σ * J t - σ * J 0 ≤ R := by
    intro σ hσ t ht
    have hanti : AntitoneOn (fun t ↦ σ * J t + 2 * (C₁ * Tm) * √(T - t)) (Set.Ico 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
        (f' := fun t ↦ σ * J' t - C₁ * Tm * (√(T - t))⁻¹)
        (fun t ht ↦ (hd' σ t ht.1 ht.2).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd' σ t (interior_subset ht).1 (interior_subset ht).2).hasDerivWithinAt)
        fun t ht ↦ ?_
      have ht' := interior_subset ht
      refine sub_nonpos.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, hσ, one_mul]
      exact hbound t ht'.1 ht'.2
    have h1 := hanti ⟨le_rfl, hT⟩ ht ht.1
    have h2 : 0 ≤ 2 * (C₁ * Tm) * √(T - t) := by positivity
    have : 2 * (C₁ * Tm) * √T = R := by
      rw [hR]
      ring
    simp only [sub_zero] at h1
    linarith
  have hlim : |u T y - J 0| ≤ R := by
    refine le_of_tendsto (((hg.tendsto_integral_mul y hcu T).sub_const (J 0)).abs) ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have h1 := hmono 1 abs_one t ⟨ht.1.le, ht.2⟩
    have h2 := hmono (-1) (by rw [abs_neg, abs_one]) t ⟨ht.1.le, ht.2⟩
    change |J t - J 0| ≤ R
    rw [abs_le]
    constructor <;> linarith
  have hJ0 : J 0 = ∑ i ∈ F, c i * S.coef (g y T) i := by
    have e : ∀ x, u 0 x * g y (T - 0) x = ∑ i ∈ F, c i * (g y T x * S.φ i x) := by
      intro x
      simp only [hu, heatSum, sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hJ, e]
    rw [integral_finsetSum (f := fun i x ↦ c i * (g y T x * S.φ i x)) F
      fun i _ ↦ (hi _ (hgT.mul (S.continuous_φ i))).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    rfl
  have huT : u T y = ∑ i ∈ F, c i * (S.φ i y * Real.exp (-T * S.freq i ^ 2)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hlim)
  rw [huT, hJ0, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _

/-- Duhamel's formula: the coefficients of the approximate heat kernel `g y T` are close to those of
the heat kernel, in `ℓ²`. -/
private theorem exists_coef_sub_le (h : S.IsLaplace I) {C₀ s₀ : ℝ} {g g' : M → ℝ → M → ℝ}
    (hg : IsApproxHeatKernel I C₀ s₀ g g') : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → T < s₀ → T ≤ 1 / 2 →
      ∀ (y : M) (F : Finset S.ι),
        ∑ i ∈ F, (S.φ i y * Real.exp (-T * S.freq i ^ 2) - S.coef (g y T) i) ^ 2 ≤
          (C * T ^ (-(finrank ℝ E : ℝ) / 4) * √T) ^ 2 := by
  obtain ⟨Ch, hCh, hheat⟩ := h.exists_tsum_heat_le
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := √Ch * C₀ + √C₀ * √((2 : ℝ) ^ (m / 2))
  have : 0 < C₁ :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.2 hCh) hC₀) (by positivity)
  refine ⟨2 * C₁, by positivity, fun T hT hTs hT2 y F ↦ ?_⟩
  refine sum_sq_le_of_forall_unit F _ fun c hc ↦ ?_
  exact sum_mul_coef_sub_le h hCh hheat hg y hT hTs hT2 F hc

/-- Minkowski's inequality: two square summable families that are close in `ℓ²` have close norms. -/
private theorem abs_sqrt_tsum_sq_sub_le {ι : Type*} {a b : ι → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2)
    (h : ∀ F : Finset ι, ∑ i ∈ F, (a i - b i) ^ 2 ≤ R ^ 2) :
    |√(∑' i, a i ^ 2) - √(∑' i, b i ^ 2)| ≤ R := by
  have key : ∀ a b : ι → ℝ, Summable (fun i ↦ b i ^ 2) →
      (∀ F : Finset ι, ∑ i ∈ F, (a i - b i) ^ 2 ≤ R ^ 2) →
      √(∑' i, a i ^ 2) ≤ √(∑' i, b i ^ 2) + R := by
    intro a b hb h
    have hB : 0 ≤ √(∑' i, b i ^ 2) + R := add_nonneg (Real.sqrt_nonneg _) hR
    refine (Real.sqrt_le_left hB).2 (Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg _) fun F ↦ ?_)
    have h1 : ‖(WithLp.toLp 2 fun i : F ↦ a i)‖ ≤
        ‖(WithLp.toLp 2 fun i : F ↦ b i)‖ + ‖(WithLp.toLp 2 fun i : F ↦ a i - b i)‖ := by
      have e : (WithLp.toLp 2 fun i : F ↦ a i) =
          (WithLp.toLp 2 fun i : F ↦ b i) + WithLp.toLp 2 fun i : F ↦ a i - b i := by
        ext i
        simp
      rw [e]
      exact norm_add_le _ _
    have h2 : ∀ v : ι → ℝ, ‖(WithLp.toLp 2 fun i : F ↦ v i)‖ = √(∑ i ∈ F, v i ^ 2) := by
      intro v
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort F]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [h2 a, h2 b, h2 fun i ↦ a i - b i] at h1
    have h3 : √(∑ i ∈ F, b i ^ 2) ≤ √(∑' i, b i ^ 2) :=
      Real.sqrt_le_sqrt (hb.sum_le_tsum F fun i _ ↦ sq_nonneg _)
    have h4 : √(∑ i ∈ F, (a i - b i) ^ 2) ≤ R := (Real.sqrt_le_left hR).2 (h F)
    exact (Real.sqrt_le_left hB).1 (h1.trans (add_le_add h3 h4))
  have h1 := key a b hb h
  have h2 := key b a ha fun F ↦ by
    simpa only [show ∀ i, (b i - a i) ^ 2 = (a i - b i) ^ 2 from fun i ↦ by ring] using h F
  rw [abs_le]
  constructor <;> linarith

/-- The square of `b e^{-(t/2) l²}` is `b² e^{-t l²}`. -/
private theorem sq_mul_exp_half (b l t : ℝ) :
    (b * Real.exp (-(t / 2) * l ^ 2)) ^ 2 = b ^ 2 * Real.exp (-t * l ^ 2) := by
  rw [mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- If `X` is close to `Y ≥ 0` and `Y²` is close to `1`, then `X²` is close to `1`. -/
private theorem abs_sq_sub_one_le {X Y δ : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hδ2 : δ ≤ 1 / 2)
    (hXY : |X - Y| ≤ δ) (hY2 : |Y ^ 2 - 1| ≤ δ) : |X ^ 2 - 1| ≤ 8 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hXY
  have hY1 : Y ≤ 2 := by nlinarith [(abs_le.1 hY2).2]
  have h2 := abs_le.1 hXY
  have h3 : |X ^ 2 - Y ^ 2| ≤ δ * 5 := by
    rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (add_nonneg hX0 hY0)]
    exact mul_le_mul hXY (by linarith [h2.2]) (add_nonneg hX0 hY0) hδ0
  have h4 := abs_sub_le (X ^ 2) (Y ^ 2) 1
  linarith

/-- The `ℓ²` estimate of the coefficients gives an estimate of the norms. -/
private theorem abs_sqrt_heat_sub_le (h : S.IsLaplace I) {C₀ s₀ C t : ℝ} {g g' : M → ℝ → M → ℝ}
    (hg : IsApproxHeatKernel I C₀ s₀ g g') (hC : 0 ≤ C) (ht : 0 < t) (hts : t / 2 < s₀) (y : M)
    (hcoef : ∀ F : Finset S.ι, ∑ i ∈ F,
      (S.φ i y * Real.exp (-(t / 2) * S.freq i ^ 2) - S.coef (g y (t / 2)) i) ^ 2 ≤
        (C * (t / 2) ^ (-(finrank ℝ E : ℝ) / 4) * √(t / 2)) ^ 2) :
    |√(∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)) -
        √(∫ x, g y (t / 2) x ^ 2 ∂riemannianVolume I M)| ≤
      C * (t / 2) ^ (-(finrank ℝ E : ℝ) / 4) * √(t / 2) := by
  have hT : 0 < t / 2 := by positivity
  have hgT := hg.continuous y hT hts
  set a : S.ι → ℝ := fun i ↦ S.φ i y * Real.exp (-(t / 2) * S.freq i ^ 2)
  have hasq : ∀ i, a i ^ 2 = S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) := fun i ↦
    sq_mul_exp_half _ _ _
  have hsa : Summable fun i ↦ a i ^ 2 := by
    simp only [hasq]
    exact h.summable_heat y ht
  have hsb : HasSum (fun i ↦ S.coef (g y (t / 2)) i ^ 2)
      (∫ x, g y (t / 2) x ^ 2 ∂riemannianVolume I M) :=
    h.complete _ (hgT.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hR0 : 0 ≤ C * (t / 2) ^ (-(finrank ℝ E : ℝ) / 4) * √(t / 2) := by
    have := Real.rpow_nonneg hT.le (-(finrank ℝ E : ℝ) / 4)
    positivity
  have h1 := abs_sqrt_tsum_sq_sub_le hR0 hsa hsb.summable hcoef
  rwa [hsb.tsum_eq, tsum_congr hasq] at h1

/-- The heat kernel on the diagonal is asymptotic to `(4πt)^{-m/2}`, uniformly: for every `η > 0`
there is `t₀` with `|t^{m/2} ∑ e^{-t λ_i²} φ_i(y)² - (4π)^{-m/2}| ≤ η` for all `0 < t < t₀` and all
`y`, where `m` is the dimension. -/
theorem SpectralSystem.IsLaplace.heat_diagonal (h : S.IsLaplace I) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y : M,
      |t ^ ((finrank ℝ E : ℝ) / 2) * ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) -
        (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2)| ≤ η := by
  obtain ⟨C₀, s₀, g, g', hg⟩ := exists_isApproxHeatKernel I M
  obtain ⟨C, hC, hcoef⟩ := exists_coef_sub_le h hg
  set m : ℝ := (finrank ℝ E : ℝ)
  have hπ : (0 : ℝ) < 8 * Real.pi := by positivity
  set P : ℝ := (4 * Real.pi) ^ (m / 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  set D : ℝ := (8 * Real.pi) ^ (m / 4) * C with hD
  have hD0 : 0 < D := mul_pos (Real.rpow_pos_of_pos hπ _) hC
  -- the elementary step: `X` close to `Y` and `Y²` close to `1`
  set δ : ℝ := min (1 / 2) (η * P / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨s₁, hs₁, hsq⟩ := hg.integral_sq δ hδ0
  set T₀ : ℝ := min (min s₁ (min s₀ (1 / 2))) ((δ / D) ^ 2)
  have hT₀0 : 0 < T₀ :=
    lt_min (lt_min hs₁ (lt_min hg.s₀_pos (by norm_num))) (by positivity)
  refine ⟨2 * T₀, by positivity, fun t ht htt y ↦ ?_⟩
  set T : ℝ := t / 2 with hTdef
  have hT : 0 < T := by positivity
  have hTT₀ : T < T₀ := by linarith
  have hT1 : T < s₁ := hTT₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hT2 : T < s₀ :=
    hTT₀.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hT3 : T ≤ 1 / 2 :=
    hTT₀.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hT4 : T ≤ (δ / D) ^ 2 := hTT₀.le.trans (min_le_right _ _)
  set a : S.ι → ℝ := fun i ↦ S.φ i y * Real.exp (-T * S.freq i ^ 2) with ha
  have hasq : ∀ i, a i ^ 2 = S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) := fun i ↦ by
    rw [ha, hTdef, sq_mul_exp_half]
  set R : ℝ := C * T ^ (-m / 4) * √T with hR
  have h1 : |√(∑' i, a i ^ 2) - √(∫ x, g y T x ^ 2 ∂riemannianVolume I M)| ≤ R := by
    simp only [hasq, hTdef, hR]
    exact abs_sqrt_heat_sub_le h hg hC.le ht hT2 y (hcoef T hT hT2 hT3 y)
  set Q : ℝ := (8 * Real.pi * T) ^ (m / 4) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos (by positivity) _
  set X : ℝ := Q * √(∑' i, a i ^ 2) with hX
  set Y : ℝ := Q * √(∫ x, g y T x ^ 2 ∂riemannianVolume I M) with hY
  have hQ2 : Q ^ 2 = (8 * Real.pi * T) ^ (m / 2) := by
    rw [hQ, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have hXY : |X - Y| ≤ δ := by
    rw [hX, hY, ← mul_sub, abs_mul, abs_of_pos hQ0]
    refine (mul_le_mul_of_nonneg_left h1 hQ0.le).trans ?_
    have h2 : Q * R = D * √T := by
      have h3 : T ^ (m / 4) * T ^ (-m / 4) = 1 := by
        rw [← Real.rpow_add hT, show m / 4 + -m / 4 = 0 by ring, Real.rpow_zero]
      rw [hQ, hR, hD, Real.mul_rpow hπ.le hT.le]
      linear_combination ((8 * Real.pi) ^ (m / 4) * C * √T) * h3
    rw [h2]
    have h4 : √T ≤ δ / D := (Real.sqrt_le_left (by positivity)).2 hT4
    rw [le_div_iff₀ hD0, mul_comm] at h4
    exact h4
  have hY2 : |Y ^ 2 - 1| ≤ δ := by
    rw [hY, mul_pow, hQ2, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]
    exact hsq T hT hT1 y
  have hX2 : |X ^ 2 - 1| ≤ 8 * δ :=
    abs_sq_sub_one_le (mul_nonneg hQ0.le (Real.sqrt_nonneg _))
      (mul_nonneg hQ0.le (Real.sqrt_nonneg _)) (min_le_left _ _) hXY hY2
  have hfinal : t ^ (m / 2) * ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)
      = X ^ 2 / P := by
    have h2 : (8 * Real.pi * T) ^ (m / 2) = P * t ^ (m / 2) := by
      rw [hP, ← Real.mul_rpow (by positivity) ht.le, hTdef]
      congr 1
      ring
    rw [hX, mul_pow, hQ2, Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg _), h2]
    simp only [hasq]
    field_simp
  have hPinv : (4 * Real.pi) ^ (-m / 2) = 1 / P := by
    rw [hP, neg_div, Real.rpow_neg (by positivity), one_div]
  rw [hfinal, hPinv, ← sub_div, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
  have h5 : δ ≤ η * P / 8 := min_le_right _ _
  linarith

end AnalysisToolkit.Spectral
