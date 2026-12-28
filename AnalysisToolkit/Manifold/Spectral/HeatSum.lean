/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.SobolevBounds

/-!
# The heat series on the diagonal and the heat flow of a finite sum

For the eigenfunctions `φ_i` of the Laplacian with frequencies `λ_i`: the bound
`∑ e^{-t λ_i²} φ_i(y)² ≤ C t^{-m/2}` for `0 < t ≤ 1`, and the heat flow
`heatSum S F c t = ∑_{i ∈ F} c_i e^{-t λ_i²} φ_i` of a finite sum.

## Main results

* `SpectralSystem.IsLaplace.exists_tsum_heat_le`, `SpectralSystem.IsLaplace.summable_heat`.
* `abs_sum_exp_mul_le`: the heat flow of a unit vector of coefficients is `O(T^{-m/4})` at the times
  of `[T/2, T]`.

**Provenance.** First part of `BeurlingLandau/Manifold/Weyl.lean` of MR2956935 (same author,
Apache-2.0); auxiliary results made public.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- The heat kernel on the diagonal is bounded by `C t^{-m/2}` for `0 < t ≤ 1`. -/
theorem SpectralSystem.IsLaplace.exists_tsum_heat_le (h : S.IsLaplace I) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : M, ∀ t : ℝ, 0 < t →
    t ≤ 1 → (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)) ∧
      ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) ≤ C * t ^ (-(finrank ℝ E : ℝ) / 2) := by
  set m := finrank ℝ E
  obtain ⟨B, hB, hdiag⟩ := h.hasSupBound.diag_le
  obtain ⟨C, hC, hsum⟩ := exists_sum_weight_le m
  set A : ℝ := Real.exp (((m + 2 : ℕ) : ℝ) ^ 2 / 4) with hA
  refine ⟨C * A * B, by positivity, fun y t ht ht1 ↦ ?_⟩
  set L : ℝ := (√t)⁻¹ with hLdef
  have hsqt : 0 < √t := Real.sqrt_pos.2 ht
  have hL : 1 ≤ L := (one_le_inv₀ hsqt).2 (Real.sqrt_le_one.2 ht1)
  have hLm : L ^ m = t ^ (-(m : ℝ) / 2) := by
    rw [hLdef, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hW : ∀ s : ℝ, 0 ≤ s → Real.exp (-s ^ 2) ≤ A / (1 + s) ^ (m + 2) := by
    intro s hs
    rw [le_div_iff₀ (by positivity)]
    have h1 : (1 + s) ^ (m + 2) ≤ Real.exp (((m + 2 : ℕ) : ℝ) * s) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) _
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hA]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (s - ((m + 2 : ℕ) : ℝ) / 2)]
  have hfin : ∀ F : Finset S.ι, ∑ i ∈ F, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)
      ≤ C * A * B * t ^ (-(m : ℝ) / 2) := by
    intro F
    have h1 := hsum S.freq (fun i ↦ S.φ i y ^ 2) A B (fun s ↦ Real.exp (-s ^ 2)) S.freq_nonneg
      (fun i ↦ sq_nonneg _) (Real.exp_pos _).le (fun Λ hΛ G hG ↦ ?_) hW L hL 0 le_rfl F
      (fun i _ ↦ by rw [zero_mul]; exact S.freq_nonneg i)
    · rw [add_zero, div_one, hLm] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
      rw [mul_comm, hLdef, div_inv_eq_mul, mul_pow, Real.sq_sqrt ht.le]
      ring_nf
    · refine le_trans ?_ (hdiag Λ hΛ y)
      simp only [SpectralSystem.reproducingKernel, ← pow_two]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ S.mem_idx.2 (hG i hi))
        fun i _ _ ↦ sq_nonneg _
  have h0 : ∀ i, 0 ≤ S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) := fun i ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hs := summable_of_sum_le h0 hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- The heat series on the diagonal converges. -/
theorem SpectralSystem.IsLaplace.summable_heat (h : S.IsLaplace I) (y : M) {t : ℝ} (ht : 0 < t) :
    Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) := by
  obtain ⟨C, -, hC⟩ := h.exists_tsum_heat_le
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun i ↦ ?_) (hC y (min t 1) (lt_min ht one_pos) (min_le_right _ _)).1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)

namespace HeatParametrix

/-- The heat flow `∑ c_i e^{-t λ_i²} φ_i` of a finite sum of eigenfunctions. -/
noncomputable def heatSum (S : SpectralSystem M (riemannianVolume I M)) (F : Finset S.ι)
    (c : S.ι → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∑ i ∈ F, c i * Real.exp (-t * S.freq i ^ 2) * S.φ i x

/-- The time derivative of `heatSum`. -/
noncomputable def heatSumDeriv (S : SpectralSystem M (riemannianVolume I M))
    (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∑ i ∈ F, c i * Real.exp (-t * S.freq i ^ 2) * (-S.freq i ^ 2 * S.φ i x)

omit [T2Space M] [I.Boundaryless] in
/-- `heatSum` and its derivative are jointly continuous. -/
theorem continuous_heatSum (F : Finset S.ι) (c : S.ι → ℝ) :
    Continuous (fun p : ℝ × M ↦ heatSum S F c p.1 p.2) ∧
      Continuous (fun p : ℝ × M ↦ heatSumDeriv S F c p.1 p.2) := by
  have hac : ∀ i, Continuous (fun t ↦ c i * Real.exp (-t * S.freq i ^ 2)) := fun i ↦ by fun_prop
  exact ⟨continuous_finsetSum _ fun i _ ↦ ((hac i).comp continuous_fst).mul
      ((S.continuous_φ i).comp continuous_snd),
    continuous_finsetSum _ fun i _ ↦ ((hac i).comp continuous_fst).mul
      (continuous_const.mul ((S.continuous_φ i).comp continuous_snd))⟩

omit [T2Space M] [I.Boundaryless] in
/-- `heatSumDeriv` is the time derivative of `heatSum`. -/
theorem hasDerivAt_heatSum (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) (x : M) :
    HasDerivAt (fun t ↦ heatSum S F c t x) (heatSumDeriv S F c t x) t := by
  have h1 : ∀ i, HasDerivAt (fun t ↦ c i * Real.exp (-t * S.freq i ^ 2))
      (c i * Real.exp (-t * S.freq i ^ 2) * -S.freq i ^ 2) t := by
    intro i
    refine (((hasDerivAt_id t).neg.mul_const (S.freq i ^ 2)).exp.const_mul (c i)).congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  refine (HasDerivAt.fun_sum fun i _ ↦ (h1 i).mul_const (S.φ i x)).congr_deriv ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [T2Space M] in
/-- `heatSum` is smooth in the space variable. -/
theorem contMDiff_heatSum (h : S.IsLaplace I) (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (heatSum S F c t) :=
  contMDiff_finsetSum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)

omit [T2Space M] [I.Boundaryless] in
/-- The square of the `L²` norm of `heatSum`. -/
theorem integral_sq_heatSum (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) :
    ∫ x, heatSum S F c t x ^ 2 ∂riemannianVolume I M =
      ∑ i ∈ F, (c i * Real.exp (-t * S.freq i ^ 2)) ^ 2 := by
  set a : S.ι → ℝ := fun i ↦ c i * Real.exp (-t * S.freq i ^ 2)
  set u : M → ℝ := fun x ↦ ∑ i ∈ F, a i * S.φ i x with hu
  change ∫ x, u x ^ 2 ∂riemannianVolume I M = ∑ i ∈ F, a i ^ 2
  have huc : Continuous u :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (S.continuous_φ i)
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ x, u x ^ 2 = ∑ i ∈ F, a i * (u x * S.φ i x) := by
    intro x
    rw [pow_two]
    conv_lhs => arg 2; rw [hu]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum (f := fun i x ↦ a i * (u x * S.φ i x)) F
    fun i _ ↦ (hi _ (huc.mul (S.continuous_φ i))).const_mul _]
  refine Finset.sum_congr rfl fun i hiF ↦ ?_
  rw [integral_const_mul, pow_two]
  congr 1
  simp only [hu]
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (f := fun j x ↦ a j * (S.φ j x * S.φ i x)) F
    fun j _ ↦ (hi _ ((S.continuous_φ j).mul (S.continuous_φ i))).const_mul _]
  simp [integral_const_mul, S.integral_mul, hiF]

omit [T2Space M] [I.Boundaryless] in
/-- The pointwise bound of the heat flow of a unit vector of coefficients. -/
theorem abs_sum_exp_mul_le {Ch : ℝ} (hCh : 0 < Ch)
    (hheat : ∀ y : M, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2)) ∧
        ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.freq i ^ 2) ≤ Ch * t ^ (-(finrank ℝ E : ℝ) / 2))
    {T t : ℝ} (hT : 0 < T) (hT2 : T ≤ 1 / 2) (ht : T / 2 ≤ t) (ht' : t ≤ T) {F : Finset S.ι}
    {c : S.ι → ℝ} (hc : ∑ i ∈ F, c i ^ 2 ≤ 1) (x : M) :
    |∑ i ∈ F, c i * Real.exp (-t * S.freq i ^ 2) * S.φ i x| ≤
      √Ch * T ^ (-(finrank ℝ E : ℝ) / 4) := by
  set m : ℝ := (finrank ℝ E : ℝ)
  have h2t : 0 < 2 * t := by linarith
  obtain ⟨hsum, hle⟩ := hheat x (2 * t) h2t (by linarith)
  have h4 : (∑ i ∈ F, c i * Real.exp (-t * S.freq i ^ 2) * S.φ i x) ^ 2 ≤ (∑ i ∈ F, c i ^ 2) *
      ∑ i ∈ F, S.φ i x ^ 2 * Real.exp (-(2 * t) * S.freq i ^ 2) := by
    have e2 : ∑ i ∈ F, c i * Real.exp (-t * S.freq i ^ 2) * S.φ i x =
        ∑ i ∈ F, c i * (S.φ i x * Real.exp (-t * S.freq i ^ 2)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h5 : ∑ i ∈ F, S.φ i x ^ 2 * Real.exp (-(2 * t) * S.freq i ^ 2)
      ≤ Ch * (2 * t) ^ (-m / 2) :=
    (hsum.sum_le_tsum F fun i _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le).trans hle
  have h6 : (2 * t) ^ (-m / 2) ≤ T ^ (-m / 2) :=
    Real.rpow_le_rpow_of_nonpos hT (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
  have h7 : T ^ (-m / 2) = (T ^ (-m / 4)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    push_cast
    ring
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT.le _))
  rw [mul_pow, Real.sq_sqrt hCh.le, ← h7]
  refine h4.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hc).trans (h5.trans ?_))
  exact mul_le_mul_of_nonneg_left h6 hCh.le

end HeatParametrix

end AnalysisToolkit.Spectral
