/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.MeanValue
public import AnalysisToolkit.Manifold.Spectral.Laplace

/-!
# Sup and gradient bounds for band-limited functions

For the eigenfunctions of the Laplacian on a compact Riemannian manifold without boundary and
`f ∈ S.bandlimited L`, `L ≥ 1`: `|f|² ≤ C L^m ‖f‖²` and `|∇f|² ≤ C L^{m+2} ‖f‖²`. They follow
from the mean value inequality applied to `u²` and to `|∇u|²`, where `u` is the backwards heat flow
of `f`.

## Main results

* `SpectralSystem.IsLaplace.hasSupBound`, `SpectralSystem.IsLaplace.exists_norm_mgradient_sq_le`,
  `SpectralSystem.IsLaplace.hasLipschitzBound`.

## Implementation notes

* The absorption step is done with the infimum of the set of admissible constants (`le_of_absorb`),
  without normalising `‖f‖₂ = 1`.
* The range `1 ≤ L ≤ L₀` is handled by monotonicity of `S.bandlimited L` (`exists_bound_of_large`).

**Provenance.** Second part of `BeurlingLandau/Manifold/MeanValue.lean` of MR2956935 (same author,
Apache-2.0); long proofs divided.
-/

public section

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

/-! ### Absorption -/

/-- If every bound `a ≤ B b` improves to `a ≤ (α + β B) b` with `β ≤ 1/2`, then `a ≤ 2 α b`. -/
private theorem le_of_absorb {J : Type*} {a b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    (h0 : ∃ B, ∀ j, a j ≤ B * b j) {α β : ℝ} (hβ : β ≤ 1 / 2)
    (h : ∀ B, 0 ≤ B → (∀ j, a j ≤ B * b j) → ∀ j, a j ≤ (α + β * B) * b j)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) : ∀ j, a j ≤ 2 * α * b j := by
  set 𝓑 : Set ℝ := {B | 0 ≤ B ∧ ∀ j, a j ≤ B * b j} with h𝓑
  have hne : 𝓑.Nonempty := by
    obtain ⟨B, hB⟩ := h0
    exact ⟨max B 0, le_max_right _ _, fun j ↦
      (hB j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb j))⟩
  have hbdd : BddBelow 𝓑 := ⟨0, fun B hB ↦ hB.1⟩
  have hclosed : IsClosed 𝓑 := by
    have e : 𝓑 = Set.Ici 0 ∩ ⋂ j, {B | a j ≤ B * b j} := by
      ext B
      simp [h𝓑]
    rw [e]
    exact isClosed_Ici.inter (isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hmem := hclosed.csInf_mem hne hbdd
  have h1 : α + β * sInf 𝓑 ∈ 𝓑 :=
    ⟨add_nonneg hα (mul_nonneg hβ0 hmem.1), h _ hmem.1 hmem.2⟩
  have h2 := csInf_le hbdd h1
  have h3 : β * sInf 𝓑 ≤ 1 / 2 * sInf 𝓑 := mul_le_mul_of_nonneg_right hβ hmem.1
  intro j
  exact (hmem.2 j).trans (mul_le_mul_of_nonneg_right (by linarith) (hb j))

variable {S : SpectralSystem M (riemannianVolume I M)}

omit [T2Space M] [I.Boundaryless] in
/-- A bound for large `L` of a quantity attached to `f ∈ S.bandlimited L` holds for all `L ≥ 1`. -/
private theorem exists_bound_of_large (p : ℕ) (Q : (M → ℝ) → M → ℝ) {C L₀ : ℝ} (hC : 0 < C)
    (hL₀ : 1 ≤ L₀) (h : ∀ L : ℝ, L₀ ≤ L → ∀ f ∈ S.bandlimited L, ∀ x,
      Q f x ≤ C * L ^ p * ∫ y, f y ^ 2 ∂riemannianVolume I M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x,
      Q f x ≤ C * L ^ p * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  refine ⟨C * L₀ ^ p, mul_pos hC (pow_pos (one_pos.trans_le hL₀) _), fun L hL f hf x ↦ ?_⟩
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂riemannianVolume I M := integral_nonneg fun y ↦ sq_nonneg _
  have hLp : 1 ≤ L ^ p := one_le_pow₀ hL
  have hL₀p : 1 ≤ L₀ ^ p := one_le_pow₀ hL₀
  rcases le_total L₀ L with h' | h'
  · refine (h L h' f hf x).trans (mul_le_mul_of_nonneg_right ?_ hI)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hL₀p) (by positivity)
  · have hf' : f ∈ S.bandlimited L₀ :=
      Submodule.span_mono (Set.image_mono (show {i | S.freq i ≤ L} ⊆ {i | S.freq i ≤ L₀} from
        fun i hi ↦ le_trans hi h')) hf
    refine (h L₀ le_rfl f hf' x).trans (mul_le_mul_of_nonneg_right ?_ hI)
    exact le_mul_of_one_le_right (by positivity) hLp

/-! ### The heat flow backwards from `f ∈ S.bandlimited L` -/

/-- The coefficients of the solution of the heat equation that equals `f` at time `T`. -/
private noncomputable def heatCoef (S : SpectralSystem M (riemannianVolume I M)) (f : M → ℝ)
    (T t : ℝ) (i : S.ι) : ℝ :=
  S.coef f i * Real.exp ((T - t) * S.freq i ^ 2)

omit [T2Space M] [I.Boundaryless] in
/-- The coefficients `heatCoef` solve `c' = -λ² c`. -/
private theorem hasDerivAt_heatCoef (f : M → ℝ) (T t : ℝ) (i : S.ι) :
    HasDerivAt (fun t ↦ heatCoef S f T t i) (-S.freq i ^ 2 * heatCoef S f T t i) t := by
  refine ((((hasDerivAt_id t).const_sub T).mul_const (S.freq i ^ 2)).exp.const_mul
    (S.coef f i)).congr_deriv ?_
  simp only [heatCoef, id]
  ring

omit [T2Space M] [I.Boundaryless] in
/-- `heatCoef` is continuous in time. -/
private theorem continuous_heatCoef (f : M → ℝ) (T : ℝ) (i : S.ι) :
    Continuous (fun t ↦ heatCoef S f T t i) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_heatCoef f T t i).continuousAt

omit [T2Space M] [I.Boundaryless] in
/-- On `[T/2, T]`, `T = L⁻²`, the coefficients grow by a bounded factor. -/
private theorem sq_heatCoef_le (f : M → ℝ) {L T t : ℝ} (hT : T * L ^ 2 = 1) (ht : T / 2 ≤ t)
    (ht' : t ≤ T) {i : S.ι} (hi : i ∈ S.idx L) :
    heatCoef S f T t i ^ 2 ≤ Real.exp 1 * S.coef f i ^ 2 := by
  have h1 : S.freq i ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (S.freq_nonneg i) (S.mem_idx.1 hi) 2
  have h2 : (T - t) * S.freq i ^ 2 ≤ T / 2 * L ^ 2 :=
    mul_le_mul (by linarith) h1 (sq_nonneg _) (by linarith)
  rw [heatCoef, mul_pow, mul_comm, ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  push_cast
  nlinarith

omit [T2Space M] [I.Boundaryless] in
/-- The `L²` norm of the heat flow on `[T/2, T]` is controlled by that of `f`. -/
private theorem integral_sq_heat_le {L T t : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L)
    (hT : T * L ^ 2 = 1) (ht : T / 2 ≤ t) (ht' : t ≤ T) :
    ∫ x, (∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i x) ^ 2 ∂riemannianVolume I M ≤
      Real.exp 1 * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  rw [S.integral_sq_sum, S.integral_sq_eq_sum hf, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ sq_heatCoef_le f hT ht ht' hi

omit [T2Space M] [I.Boundaryless] in
/-- At time `T` the heat flow equals `f`. -/
private theorem sum_heatCoef_self {L T : ℝ} {f : M → ℝ} (hf : f ∈ S.bandlimited L) (x : M) :
    ∑ i ∈ S.idx L, heatCoef S f T T i * S.φ i x = f x := by
  rw [S.eq_sum_coef hf x]
  simp [heatCoef]

omit [T2Space M] [I.Boundaryless] in
/-- On `S.bandlimited L` the values are bounded by the `L²` norm, with a constant depending on
`L`. -/
private theorem exists_sq_le_mul_integral_sq (L : ℝ) :
    ∃ A : ℝ, ∀ f ∈ S.bandlimited L, ∀ x, f x ^ 2 ≤ A * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  have hc : Continuous (fun x ↦ ∑ i ∈ S.idx L, S.φ i x ^ 2) :=
    continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).pow 2
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨A, fun f hf x ↦ ?_⟩
  rw [S.integral_sq_eq_sum hf, S.eq_sum_coef hf x]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hA x trivial))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

omit [T2Space M] in
/-- On `S.bandlimited L` the gradient is bounded by the `L²` norm, with a constant depending
on `L`. -/
private theorem exists_normSq_mgradient_le_mul_integral_sq (h : S.IsLaplace I) (L : ℝ) :
    ∃ A : ℝ, ∀ f ∈ S.bandlimited L, ∀ x,
      ‖mgradient I f x‖ ^ 2 ≤ A * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  have hc : Continuous (fun x ↦ ∑ i ∈ S.idx L, ‖mgradient I (S.φ i) x‖ ^ 2) :=
    continuous_finsetSum _ fun i _ ↦ continuous_norm_sq_mgradient
      ((h.contMDiff i).of_le (WithTop.coe_le_coe.2 le_top))
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨A, fun f hf x ↦ ?_⟩
  have e : f = fun z ↦ ∑ i ∈ S.idx L, S.coef f i * S.φ i z := funext (S.eq_sum_coef hf)
  have e' : mgradient I f x = ∑ i ∈ S.idx L, S.coef f i • mgradient I (S.φ i) x :=
    (congrArg (fun v ↦ mgradient I v x) e).trans (mgradient_sum_mul _ _
      fun i _ ↦ (h.contMDiff i).mdifferentiable (by simp) x)
  rw [e', S.integral_sq_eq_sum hf]
  have h1 : ‖∑ i ∈ S.idx L, S.coef f i • mgradient I (S.φ i) x‖ ≤
      ∑ i ∈ S.idx L, |S.coef f i| * ‖mgradient I (S.φ i) x‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs])
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  simp only [sq_abs]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  exact (le_abs_self _).trans (hA x trivial)

/-! ### The bounds -/

/-- The facts on the time `T = L⁻²` used in the bounds for `S.bandlimited L`. -/
private theorem heat_time (m : ℕ) {L T₀ : ℝ} (hT₀ : 0 < T₀) (hL1 : 1 ≤ L) (hLT : T₀⁻¹ ≤ L) :
    0 < (L ^ 2)⁻¹ ∧ (L ^ 2)⁻¹ * L ^ 2 = 1 ∧ (L ^ 2)⁻¹ ≤ T₀ ∧ √(L ^ 2)⁻¹ = L⁻¹ ∧
      ((L ^ 2)⁻¹) ^ (-(m : ℝ) / 2) = L ^ m := by
  have hL0 : 0 < L := by linarith
  refine ⟨by positivity, inv_mul_cancel₀ (by positivity),
    inv_le_of_inv_le₀ hT₀ (hLT.trans (le_self_pow₀ hL1 two_ne_zero)), ?_, ?_⟩
  · rw [Real.sqrt_inv, Real.sqrt_sq hL0.le]
  · rw [neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L m]
    congr 1
    push_cast
    ring

omit [T2Space M] in
/-- The regularity of `|∇u|²` for the heat flow `u` of a finite sum of eigenfunctions. -/
private theorem heatFlow_normSq_mgradient (h : S.IsLaplace I) (f : M → ℝ) (F : Finset S.ι) (T : ℝ)
    {u : ℝ → M → ℝ} (hu : u = fun t z ↦ ∑ i ∈ F, heatCoef S f T t i * S.φ i z) :
    Continuous (fun p : ℝ × M ↦ ‖mgradient I (u p.1) p.2‖ ^ 2) ∧
    Continuous (fun p : ℝ × M ↦
      2 * ⟪mgradient I (u p.1) p.2, mgradient I (laplaceBeltrami I (u p.1)) p.2⟫_ℝ) ∧
    (∀ t z, HasDerivAt (fun t ↦ ‖mgradient I (u t) z‖ ^ 2)
      (2 * ⟪mgradient I (u t) z, mgradient I (laplaceBeltrami I (u t)) z⟫_ℝ) t) ∧
    ∀ t, ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ ‖mgradient I (u t) z‖ ^ 2) := by
  have hgrad : ∀ (a : S.ι → ℝ) (x : M),
      mgradient I (fun z ↦ ∑ i ∈ F, a i * S.φ i z) x = ∑ i ∈ F, a i • mgradient I (S.φ i) x :=
    fun a x ↦ mgradient_sum_mul _ a fun i _ ↦ (h.contMDiff i).mdifferentiable (by simp) x
  have hsum : ∀ (a b : S.ι → ℝ) (x : M),
      ⟪∑ i ∈ F, a i • mgradient I (S.φ i) x, ∑ j ∈ F, b j • mgradient I (S.φ j) x⟫_ℝ =
        ∑ i ∈ F, ∑ j ∈ F,
          a i * b j * ⟪mgradient I (S.φ i) x, mgradient I (S.φ j) x⟫_ℝ := fun a b x ↦ by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  set Γ : S.ι → S.ι → M → ℝ := fun i j z ↦
    ⟪mgradient I (S.φ i) z, mgradient I (S.φ j) z⟫_ℝ
  have hΓs : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (Γ i j) := by
    intro i j
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := inferInstanceAs (IsManifold I ∞ M)
    have hs : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun z ↦ (TotalSpace.mk' E z (mgradient I (S.φ k) z) :
          TotalSpace E (fun x : M ↦ TangentSpace I x))) := fun k ↦
      contMDiff_mgradient (n := ∞) (h.contMDiff k)
    exact ContMDiff.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (hs i) (hs j)
  set d : ℝ → S.ι → ℝ := fun t i ↦ -S.freq i ^ 2 * heatCoef S f T t i with hd
  have hcd : ∀ i, Continuous (fun t ↦ d t i) := fun i ↦
    continuous_const.mul (continuous_heatCoef f T i)
  have hΔ : ∀ t, laplaceBeltrami I (u t) = fun z ↦ ∑ i ∈ F, d t i * S.φ i z := by
    intro t
    funext z
    rw [hu, h.laplaceBeltrami_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd]
    ring
  have hwΓ : ∀ t z, ‖mgradient I (u t) z‖ ^ 2 = ∑ i ∈ F, ∑ j ∈ F,
      heatCoef S f T t i * heatCoef S f T t j * Γ i j z := by
    intro t z
    simp only [hu]
    rw [← real_inner_self_eq_norm_sq, hgrad, hsum]
  have hw'Γ : ∀ t z, 2 * ⟪mgradient I (u t) z, mgradient I (laplaceBeltrami I (u t)) z⟫_ℝ =
      2 * ∑ i ∈ F, ∑ j ∈ F, heatCoef S f T t i * d t j * Γ i j z := by
    intro t z
    simp only [hΔ]
    simp only [hu]
    rw [hgrad, hgrad, hsum]
  have hc2 : ∀ a b : ℝ → S.ι → ℝ, (∀ i, Continuous (fun t ↦ a t i)) →
      (∀ i, Continuous (fun t ↦ b t i)) → Continuous (fun p : ℝ × M ↦
        ∑ i ∈ F, ∑ j ∈ F, a p.1 i * b p.1 j * Γ i j p.2) := by
    intro a b ha hb
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((ha i).comp continuous_fst).mul ((hb j).comp continuous_fst)).mul
        ((hΓs i j).continuous.comp continuous_snd)
  refine ⟨?_, ?_, fun t z ↦ ?_, fun t ↦ ?_⟩
  · simp only [hwΓ]
    exact hc2 _ _ (continuous_heatCoef f T) (continuous_heatCoef f T)
  · simp only [hw'Γ]
    exact continuous_const.mul (hc2 _ _ (continuous_heatCoef f T) hcd)
  · have h1 : HasDerivAt (fun t ↦ ∑ i ∈ F, heatCoef S f T t i • mgradient I (S.φ i) z)
        (∑ i ∈ F, d t i • mgradient I (S.φ i) z) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_heatCoef f T t i).smul_const _
    have e : (fun t ↦ ‖mgradient I (u t) z‖ ^ 2) = fun t ↦
        ‖∑ i ∈ F, heatCoef S f T t i • mgradient I (S.φ i) z‖ ^ 2 := by
      funext t
      simp only [hu, hgrad]
    rw [e]
    refine h1.norm_sq.congr_deriv ?_
    simp only [hΔ]
    simp only [hu, hgrad]
  · rw [funext (hwΓ t)]
    exact ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ contMDiff_const.mul (hΓs i j)


/-- `|f|² ≤ C L^m ‖f‖²` for `f ∈ S.bandlimited L` and `L ≥ 1`, where `m` is the dimension. -/
theorem SpectralSystem.IsLaplace.hasSupBound (h : S.IsLaplace I) : S.HasSupBound (finrank ℝ E) := by
  obtain ⟨C, T₀, hC, hT₀, -, hmv⟩ := exists_le_of_heat_subsolution I M 0
  set m := finrank ℝ E
  set C₁ : ℝ := C * Real.exp 1 with hC₁
  have : 0 < C₁ := by positivity
  set L₀ : ℝ := max (max 1 (2 * C₁)) T₀⁻¹
  have hL₀1 : 1 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine exists_bound_of_large m (fun f x ↦ f x ^ 2) (C := 2 * C₁) (by positivity) hL₀1 ?_
  intro L hL
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := by linarith
  set T : ℝ := (L ^ 2)⁻¹
  obtain ⟨hT, hTL, hTT₀, hsqrt, hTm⟩ :
      0 < T ∧ T * L ^ 2 = 1 ∧ T ≤ T₀ ∧ √T = L⁻¹ ∧ T ^ (-(m : ℝ) / 2) = L ^ m :=
    heat_time m hT₀ hL1 ((le_max_right _ _).trans hL)
  set J := {f : M → ℝ // f ∈ S.bandlimited L} × M
  have hI : ∀ j : J, 0 ≤ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M := fun j ↦
    integral_nonneg fun y ↦ sq_nonneg _
  have key := le_of_absorb (J := J) (a := fun j ↦ j.1.val j.2 ^ 2)
    (b := fun j ↦ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M) hI ?_ (α := C₁ * L ^ m)
    (β := C₁ * L⁻¹) ?_ ?_ (by positivity) (by positivity)
  · intro f hf x
    exact (key (⟨f, hf⟩, x)).trans_eq (by ring)
  · obtain ⟨A, hA⟩ := exists_sq_le_mul_integral_sq (S := S) L
    exact ⟨A, fun j ↦ hA j.1.val j.1.property j.2⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith [(le_max_right 1 (2 * C₁)).trans ((le_max_left _ T₀⁻¹).trans hL)]
  · rintro B hB0 hB ⟨⟨f, hf⟩, x⟩
    simp only
    set N := ∫ y, f y ^ 2 ∂riemannianVolume I M
    have : 0 ≤ N := integral_nonneg fun y ↦ sq_nonneg _
    set u : ℝ → M → ℝ := fun t z ↦ ∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i z
    set u' : ℝ → M → ℝ := fun t z ↦
      ∑ i ∈ S.idx L, heatCoef S f T t i * (-S.freq i ^ 2 * S.φ i z)
    have hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (u t) := fun t ↦
      contMDiff_finsetSum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)
    have hcu : Continuous (fun p : ℝ × M ↦ u p.1 p.2) :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_heatCoef f T i).comp continuous_fst).mul
        ((S.continuous_φ i).comp continuous_snd)
    have hcu' : Continuous (fun p : ℝ × M ↦ u' p.1 p.2) :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_heatCoef f T i).comp continuous_fst).mul
        (continuous_const.mul ((S.continuous_φ i).comp continuous_snd))
    have hdu : ∀ t z, HasDerivAt (fun t ↦ u t z) (u' t z) t := by
      intro t z
      refine (HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_heatCoef f T t i).mul_const (S.φ i z)).congr_deriv ?_
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hΔ : ∀ t z, laplaceBeltrami I (u t) z = u' t z := by
      intro t z
      exact h.laplaceBeltrami_sum_mul _ _ z
    have hmain := hmv T hT hTT₀ (fun t z ↦ u t z ^ 2) (fun t z ↦ 2 * u t z * u' t z)
      (B * (Real.exp 1 * N)) (hcu.pow 2) ((continuous_const.mul hcu).mul hcu')
      (fun t z ↦ ((hdu t z).pow 2).congr_deriv (by ring))
      (fun t _ ↦ (contDiff_id.pow 2 : ContDiff ℝ ∞ fun r : ℝ ↦ r ^ 2).comp_contMDiff (hsm t))
      (fun t _ z ↦ sq_nonneg _) (fun t _ z ↦ ?_) (fun t ht z ↦ ?_) x
    · have e : u T x = f x := sum_heatCoef_self hf x
      rw [e, hTm, hsqrt] at hmain
      have h1 := integral_sq_heat_le hf hTL le_rfl (by linarith : T / 2 ≤ T)
      refine hmain.trans ?_
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * L ^ m by positivity)
      refine (add_le_add h2 le_rfl).trans_eq ?_
      rw [hC₁]
      ring
    · rw [laplaceBeltrami_sq ((hsm t z).of_le (WithTop.coe_le_coe.2 le_top)), hΔ, zero_mul]
      have := sq_nonneg ‖mgradient I (u t) z‖
      linarith
    · refine (hB (⟨u t, S.sum_mem_bandlimited _⟩, z)).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_sq_heat_le hf hTL ht.1 ht.2) hB0

/-- `|∇f|² ≤ C L^{m+2} ‖f‖²` for `f ∈ S.bandlimited L` and `L ≥ 1`, where `m` is the dimension. -/
theorem SpectralSystem.IsLaplace.exists_norm_mgradient_sq_le (h : S.IsLaplace I) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.bandlimited L, ∀ x,
      ‖mgradient I f x‖ ^ 2 ≤ C * L ^ (finrank ℝ E + 2) * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  obtain ⟨K, -, hbochner⟩ := exists_bochner I M
  obtain ⟨C, T₀, hC, hT₀, -, hmv⟩ := exists_le_of_heat_subsolution I M (2 * K)
  set m := finrank ℝ E
  set C₁ : ℝ := C * Real.exp 1 with hC₁
  have : 0 < C₁ := by positivity
  set L₀ : ℝ := max (max 1 (2 * C₁)) T₀⁻¹
  have hL₀1 : 1 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine exists_bound_of_large (m + 2) (fun f x ↦ ‖mgradient I f x‖ ^ 2) (C := 2 * C₁)
    (by positivity) hL₀1 ?_
  intro L hL
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := by linarith
  set T : ℝ := (L ^ 2)⁻¹
  obtain ⟨hT, hTL, hTT₀, hsqrt, hTm⟩ :
      0 < T ∧ T * L ^ 2 = 1 ∧ T ≤ T₀ ∧ √T = L⁻¹ ∧ T ^ (-(m : ℝ) / 2) = L ^ m :=
    heat_time m hT₀ hL1 ((le_max_right _ _).trans hL)
  set J := {f : M → ℝ // f ∈ S.bandlimited L} × M
  have hI : ∀ j : J, 0 ≤ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M := fun j ↦
    integral_nonneg fun y ↦ sq_nonneg _
  have key := le_of_absorb (J := J) (a := fun j ↦ ‖mgradient I j.1.val j.2‖ ^ 2)
    (b := fun j ↦ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M) hI ?_ (α := C₁ * L ^ (m + 2))
    (β := C₁ * L⁻¹) ?_ ?_ (by positivity) (by positivity)
  · intro f hf x
    exact (key (⟨f, hf⟩, x)).trans_eq (by ring)
  · obtain ⟨A, hA⟩ := exists_normSq_mgradient_le_mul_integral_sq h L
    exact ⟨A, fun j ↦ hA j.1.val j.1.property j.2⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith [(le_max_right 1 (2 * C₁)).trans ((le_max_left _ T₀⁻¹).trans hL)]
  · rintro B hB0 hB ⟨⟨f, hf⟩, x⟩
    simp only
    set N := ∫ y, f y ^ 2 ∂riemannianVolume I M with hN
    have : 0 ≤ N := integral_nonneg fun y ↦ sq_nonneg _
    set u : ℝ → M → ℝ := fun t z ↦ ∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i z with hu
    have hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (u t) := fun t ↦
      contMDiff_finsetSum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)
    set w : ℝ → M → ℝ := fun t z ↦ ‖mgradient I (u t) z‖ ^ 2 with hw
    set w' : ℝ → M → ℝ := fun t z ↦
      2 * ⟪mgradient I (u t) z, mgradient I (laplaceBeltrami I (u t)) z⟫_ℝ with hw'
    obtain ⟨hwc, hw'c, hdw, hws⟩ := heatFlow_normSq_mgradient h f (S.idx L) T hu
    have hmain := hmv T hT hTT₀ w w' (B * (Real.exp 1 * N)) hwc hw'c hdw (fun t _ ↦ hws t)
      (fun t _ z ↦ sq_nonneg _) (fun t _ z ↦ ?_) (fun t ht z ↦ ?_) x
    · have e : u T = f := funext fun z ↦ sum_heatCoef_self hf z
      have h0 : ∫ z, w (T / 2) z ∂riemannianVolume I M ≤ L ^ 2 * (Real.exp 1 * N) := by
        simp only [hw]
        rw [h.integral_norm_mgradient_sq (f := u (T / 2)) (L := L) (S.sum_mem_bandlimited _), hN,
          S.integral_sq_eq_sum hf, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hu, S.coef_sum, ite_eq_left (S.mem_idx.1 hi)]
        exact mul_le_mul (pow_le_pow_left₀ (S.freq_nonneg i) (S.mem_idx.1 hi) 2)
          (sq_heatCoef_le f hTL le_rfl (by linarith) hi) (sq_nonneg _) (sq_nonneg _)
      have e' : w T x = ‖mgradient I f x‖ ^ 2 := by simp only [hw, e]
      rw [e', hTm, hsqrt] at hmain
      refine hmain.trans ?_
      have h2 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ C * L ^ m by positivity)
      refine (add_le_add h2 le_rfl).trans_eq ?_
      rw [hC₁]
      ring
    · have := hbochner (u t) (hsm t) z
      simp only [hw, hw']
      linarith
    · refine (hB (⟨u t, S.sum_mem_bandlimited _⟩, z)).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_sq_heat_le hf hTL ht.1 ht.2) hB0

section Metric

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M] {S : SpectralSystem M (riemannianVolume I M)}

/-- `|f(x) - f(y)|² ≤ C L^{m+2} d(x, y)² ‖f‖²` for `f ∈ S.bandlimited L` and `L ≥ 1`, where `m` is
the dimension. -/
theorem SpectralSystem.IsLaplace.hasLipschitzBound (h : S.IsLaplace I) :
    S.HasLipschitzBound (finrank ℝ E) := by
  obtain ⟨C, hC, hb⟩ := h.exists_norm_mgradient_sq_le
  refine ⟨C, hC, fun L hL f hf x y ↦ ?_⟩
  set A : ℝ := C * L ^ (finrank ℝ E + 2) * ∫ z, f z ^ 2 ∂riemannianVolume I M with hA
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ A :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg hL0 _)) (integral_nonneg fun z ↦ sq_nonneg _)
  have h1 := abs_sub_le_of_norm_mgradient_le (I := I)
    ((h.contMDiff_of_mem_bandlimited hf).of_le (WithTop.coe_le_coe.2 le_top)) (B := √A)
    (fun z ↦ Real.le_sqrt_of_sq_le (hb L hL f hf z)) x y
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hA0] at h2
  exact h2.trans_eq (by rw [hA]; ring)

end Metric

end AnalysisToolkit.Spectral
