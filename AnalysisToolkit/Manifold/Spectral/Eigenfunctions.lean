/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.BallVolume
public import AnalysisToolkit.Manifold.Spectral.Eigenbasis
public import AnalysisToolkit.Manifold.Spectral.Localized

/-!
# Weyl's law, kernels and bounds for the eigenfunctions of the Laplacian

The main results of `Manifold.Spectral` for an orthonormal basis `-Δφ_i = lam_i φ_i` of a compact
Riemannian manifold `M` of dimension `d`, in the terms of `Manifold.Defs`: the basis is
`IsLaplaceEigenbasis d V φ lam`, and `V` is the volume of the metric, `IsRiemannianVolume d V` (not
normalized). The statements use only these definitions and Mathlib. A sum over the eigenvalues
`lam_i ≤ Λ` is written with a finite set `F` such that `i ∈ F ↔ lam i ≤ Λ`; it exists by
`IsLaplaceEigenbasis.finite_setOf_le`. In the bounds one of the two inclusions is enough.

## Main results

The constants depend on the manifold (and on `H` and `N` for the kernels), not on `L` or the points.
`M` is only assumed to have a metric space structure where the Riemannian distance appears.

* `IsLaplaceEigenbasis.local_weyl_law`: `∑_{lam_i ≤ L²} φ_i(x)² = c_d L^d + o(L^d)`, uniformly in
  `x`, with `c_d = (4π)^{-d/2} / Γ(d/2 + 1)`.
* `IsLaplaceEigenbasis.weyl_law`: the number of eigenvalues `≤ L²` is `c_d V(M) L^d + o(L^d)`.
* `IsLaplaceEigenbasis.heat_kernel_diagonal`: `t^{d/2} ∑ e^{-t lam_i} φ_i(x)² → (4π)^{-d/2}` as
  `t → 0`, uniformly in `x`.
* `IsLaplaceEigenbasis.exists_kernel_le`, `IsLaplaceEigenbasis.exists_kernel_sub_le`: decay and
  Lipschitz bound of the kernel `∑ H(√lam_i / L) φ_i(x) φ_i(y)`, `H` smooth, even and zero outside
  `(-1, 1)`.
* `IsLaplaceEigenbasis.exists_finite_propagation`: finite propagation speed of `cos (t √(-Δ))`,
  with a constant that is not the optimal one.
* `IsLaplaceEigenbasis.exists_sq_sum_le`, `IsLaplaceEigenbasis.exists_norm_gradient_sum_sq_le`: the
  bounds `‖f‖_∞² ≤ C L^d ‖f‖₂²` and `‖∇f‖_∞² ≤ C L^{d+2} ‖f‖₂²` for sums of eigenfunctions with
  `lam_i ≤ L²`.
* `IsRiemannianVolume.exists_abs_real_ball_sub_le`, `IsRiemannianVolume.exists_real_annulus_le`:
  the volume of small balls and of annuli, uniformly in the centre.

The general versions, for any model with corners without boundary and for `SpectralSystem`, are in
`Manifold.Spectral.{Weyl, Propagation, Localized}` and in `Spectral.KernelDecay`.

**Provenance.** New statements, corollaries of results taken from MR2956935 (`BeurlingLandau`).
-/

public section

open MeasureTheory Module Bundle Filter Topology TauCeti
open scoped ContDiff Manifold AnalysisToolkit.RiemannianManifold

namespace AnalysisToolkit.RiemannianManifold

open Spectral

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}

omit [T2Space M] [CompactSpace M] [BorelSpace M] in
/-- A manifold with a basis of eigenfunctions of the Laplacian has dimension at least `1`. -/
theorem IsLaplaceEigenbasis.one_le_dim (h : IsLaplaceEigenbasis d V φ lam) : 1 ≤ d := by
  by_contra hd
  obtain rfl : d = 0 := by lia
  have h0 : ∀ x, φ 1 x = 0 := fun x ↦ by
    have : Subsingleton (TangentSpace (𝓡 0) x) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    have h1 := (h.eigenfunction 1).neg_laplacian x
    rw [laplacian, Subsingleton.elim (ContinuousLinearMap.toLinearMap _) 0, map_zero, neg_zero,
      eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left h.lam_one_pos.ne'
  simpa [h0] using h.orthonormal 1 1

/-- The indices of the spectral system with frequency at most `L` are those with `lam i ≤ L²`. -/
private theorem mem_idx_spectralSystem (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {L : ℝ} (hL : 0 ≤ L) {i : ℕ} :
    i ∈ (h.spectralSystem hV).idx L ↔ lam i ≤ L ^ 2 :=
  (SpectralSystem.mem_idx _).trans (Real.sqrt_le_left hL)

/-- The kernel of a multiplier as a sum over any finite set with the indices `lam i < L²`: the other
terms vanish. -/
private theorem multiplierKernel_spectralSystem (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {H : ℝ → ℝ} (hH0 : ∀ x, 1 ≤ |x| → H x = 0) {L : ℝ} (hL : 0 < L)
    {F : Finset ℕ} (hF : ∀ i, lam i < L ^ 2 → i ∈ F) (x y : M) :
    (h.spectralSystem hV).multiplierKernel H L x y =
      ∑ i ∈ F, H (√(lam i) / L) * φ i x * φ i y := by
  have hzero (i : ℕ) (hi : ¬ lam i < L ^ 2) : H (√(lam i) / L) * φ i x * φ i y = 0 := by
    have h1 : L ≤ √(lam i) := Real.le_sqrt_of_sq_le (not_lt.1 hi)
    rw [hH0 _ (((one_le_div hL).2 h1).trans (le_abs_self _)), zero_mul, zero_mul]
  have hsum (G : Finset ℕ) (hG : ∀ i, lam i < L ^ 2 → i ∈ G) :
      ∑ i ∈ G, H (√(lam i) / L) * φ i x * φ i y =
        ∑ i ∈ (h.finite_setOf_le (L ^ 2)).toFinset with lam i < L ^ 2,
          H (√(lam i) / L) * φ i x * φ i y := by
    refine (Finset.sum_subset (fun i hi ↦ hG i (Finset.mem_filter.1 hi).2) fun i _ hi ↦
      hzero i fun hlt ↦ hi ?_).symm
    exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (Set.mem_ofPred.2 hlt.le), hlt⟩
  exact (hsum _ fun i hi ↦ (mem_idx_spectralSystem h hV hL.le).2 hi.le).trans (hsum F hF).symm

/-- **The local Weyl law**: `∑_{lam_i ≤ L²} φ_i(x)² = (4π)^{-d/2} / Γ(d/2 + 1) L^d + o(L^d)` as
`L → ∞`, uniformly in `x`. -/
theorem IsLaplaceEigenbasis.local_weyl_law (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ F : Finset ℕ, (∀ i, i ∈ F ↔ lam i ≤ L ^ 2) → ∀ x : M,
      |∑ i ∈ F, φ i x ^ 2 - (4 * Real.pi) ^ (-(d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) * L ^ d| ≤
        η * L ^ d := by
  obtain ⟨L₀, hL₀, hw⟩ := (h.isLaplace_spectralSystem hV).weyl hη
  refine ⟨L₀, hL₀, fun L hL F hF x ↦ ?_⟩
  have := hw L hL x
  have hidx : (h.spectralSystem hV).idx L = F := Finset.ext fun i ↦
    (mem_idx_spectralSystem h hV (hL₀.le.trans hL)).trans (hF i).symm
  rw [SpectralSystem.reproducingKernel, hidx, finrank_euclideanSpace_fin] at this
  have e : ∑ i ∈ F, φ i x ^ 2 = ∑ i ∈ F, φ i x * φ i x := Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [e]
  exact this

/-- **Weyl's law**: the number of eigenvalues `lam_i ≤ L²`, with multiplicity, is
`(4π)^{-d/2} / Γ(d/2 + 1) V(M) L^d + o(L^d)` as `L → ∞`. -/
theorem IsLaplaceEigenbasis.weyl_law (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) :
    Tendsto (fun L : ℝ ↦ ({i | lam i ≤ L ^ 2}.ncard : ℝ) / L ^ d) atTop
      (𝓝 ((4 * Real.pi) ^ (-(d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) * V.real Set.univ)) := by
  have := hV.isFiniteMeasure
  set c : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)
  set v := V.real Set.univ
  have hv : 0 ≤ v := measureReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / (2 * (v + 1)) := by positivity
  obtain ⟨L₀, hL₀, hw⟩ := h.local_weyl_law hV hη
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have hLd : 0 < L ^ d := pow_pos (hL₀.trans_le hL) d
  set F := (h.finite_setOf_le (L ^ 2)).toFinset with hFdef
  have hF : ∀ i, i ∈ F ↔ lam i ≤ L ^ 2 := fun i ↦ by simp [hFdef]
  have hint : ∀ i, Integrable (fun x ↦ φ i x ^ 2) V := fun i ↦ (h.memLp i).integrable_sq
  have hcard : ({i | lam i ≤ L ^ 2}.ncard : ℝ) = ∫ x, ∑ i ∈ F, φ i x ^ 2 ∂V := by
    rw [integral_finsetSum _ fun i _ ↦ hint i, Set.ncard_eq_toFinset_card _ (h.finite_setOf_le _),
      Finset.sum_congr rfl fun i _ ↦ show ∫ x, φ i x ^ 2 ∂V = 1 by
        simpa [sq] using h.orthonormal i i]
    simp [hFdef]
  have hsub : ({i | lam i ≤ L ^ 2}.ncard : ℝ) - c * L ^ d * v =
      ∫ x, (∑ i ∈ F, φ i x ^ 2 - c * L ^ d) ∂V := by
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hint i) (integrable_const _), hcard,
      integral_const, smul_eq_mul, mul_comm (V.real _)]
  have hle : |({i | lam i ≤ L ^ 2}.ncard : ℝ) - c * L ^ d * v| ≤
      ε / (2 * (v + 1)) * L ^ d * v := by
    rw [hsub, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ hw L hL F hF x)
  have h2 : ({i | lam i ≤ L ^ 2}.ncard : ℝ) / L ^ d - c * v =
      (({i | lam i ≤ L ^ 2}.ncard : ℝ) - c * L ^ d * v) / L ^ d := by
    field_simp
  rw [Real.dist_eq, h2, abs_div, abs_of_pos hLd, div_lt_iff₀ hLd]
  refine hle.trans_lt ?_
  have h3 : ε / (2 * (v + 1)) * v < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **The heat kernel on the diagonal**: `t^{d/2} ∑ e^{-t lam_i} φ_i(x)² → (4π)^{-d/2}` as `t → 0`,
uniformly in `x`. -/
theorem IsLaplaceEigenbasis.heat_kernel_diagonal (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ x : M,
      |t ^ ((d : ℝ) / 2) * ∑' i, φ i x ^ 2 * Real.exp (-t * lam i) -
        (4 * Real.pi) ^ (-(d : ℝ) / 2)| ≤ η := by
  obtain ⟨t₀, ht₀, hw⟩ := (h.isLaplace_spectralSystem hV).heat_diagonal hη
  refine ⟨t₀, ht₀, fun t ht htt x ↦ ?_⟩
  have := hw t ht htt x
  have e : ∀ i, (h.spectralSystem hV).freq i ^ 2 = lam i := fun i ↦ Real.sq_sqrt (h.lam_nonneg i)
  rw [finrank_euclideanSpace_fin, tsum_congr fun i ↦ by rw [e i]] at this
  exact this

/-- The combination `∑ a_i φ_i` of eigenfunctions with `lam_i ≤ L²` has frequency at most `L`. -/
private theorem sum_mem_bandlimited_spectralSystem (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {L : ℝ} (hL : 0 ≤ L) {F : Finset ℕ}
    (hF : ∀ i ∈ F, lam i ≤ L ^ 2) (a : ℕ → ℝ) :
    (fun x ↦ ∑ i ∈ F, a i * φ i x) ∈ (h.spectralSystem hV).bandlimited L := by
  have e : (fun x ↦ ∑ i ∈ F, a i * φ i x) = ∑ i ∈ F, a i • φ i := by
    ext x
    simp
  rw [e]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    ((h.spectralSystem hV).φ_mem_bandlimited ((Real.sqrt_le_left hL).2 (hF i hi)))

/-- `‖f‖_∞² ≤ C L^d ‖f‖₂²` for the sums `f = ∑ a_i φ_i` of eigenfunctions with `lam_i ≤ L²`,
`1 ≤ L`. -/
theorem IsLaplaceEigenbasis.exists_sq_sum_le (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ F : Finset ℕ, (∀ i ∈ F, lam i ≤ L ^ 2) →
      ∀ (a : ℕ → ℝ) (x : M), (∑ i ∈ F, a i * φ i x) ^ 2 ≤ C * L ^ d * ∑ i ∈ F, a i ^ 2 := by
  obtain ⟨C, hC, hb⟩ := (h.isLaplace_spectralSystem hV).hasSupBound
  refine ⟨C, hC, fun L hL F hF a x ↦ ?_⟩
  have := hb L hL _ (sum_mem_bandlimited_spectralSystem h hV (by linarith) hF a) x
  have hsq : ∫ y, (∑ i ∈ F, a i * φ i y) ^ 2 ∂riemannianVolume (𝓡 d) M = ∑ i ∈ F, a i ^ 2 :=
    (h.spectralSystem hV).integral_sq_sum F a
  rw [hsq, finrank_euclideanSpace_fin] at this
  exact this

/-- `‖∇f‖_∞² ≤ C L^{d+2} ‖f‖₂²` for the sums `f = ∑ a_i φ_i` of eigenfunctions with `lam_i ≤ L²`,
`1 ≤ L`. -/
theorem IsLaplaceEigenbasis.exists_norm_gradient_sum_sq_le (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ F : Finset ℕ, (∀ i ∈ F, lam i ≤ L ^ 2) →
      ∀ (a : ℕ → ℝ) (x : M), ‖gradient d (fun y ↦ ∑ i ∈ F, a i * φ i y) x‖ ^ 2 ≤
        C * L ^ (d + 2) * ∑ i ∈ F, a i ^ 2 := by
  obtain ⟨C, hC, hb⟩ := (h.isLaplace_spectralSystem hV).exists_norm_mgradient_sq_le
  refine ⟨C, hC, fun L hL F hF a x ↦ ?_⟩
  have := hb L hL _ (sum_mem_bandlimited_spectralSystem h hV (by linarith) hF a) x
  have hsq : ∫ y, (∑ i ∈ F, a i * φ i y) ^ 2 ∂riemannianVolume (𝓡 d) M = ∑ i ∈ F, a i ^ 2 :=
    (h.spectralSystem hV).integral_sq_sum F a
  rw [hsq, finrank_euclideanSpace_fin] at this
  rw [gradient_eq_mgradient]
  exact this

section Distance

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M]
  {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}

/-- **Decay of the kernels of functions of the Laplacian.** If `H` is smooth, even and zero outside
`(-1, 1)`, the kernel `∑ H(√lam_i / L) φ_i(x) φ_i(y)` is at most `C L^d (1 + L d(x, y))^{-N}`, for
every `N`. The sum is over any finite set of indices that contains those with `lam_i < L²`; the
other terms are `0`. -/
theorem IsLaplaceEigenbasis.exists_kernel_le (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hHe : ∀ x, H (-x) = H x)
    (hH0 : ∀ x, 1 ≤ |x| → H x = 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ F : Finset ℕ, (∀ i, lam i < L ^ 2 → i ∈ F) → ∀ x y : M,
      |∑ i ∈ F, H (√(lam i) / L) * φ i x * φ i y| ≤ C * L ^ d / (1 + L * dist x y) ^ N := by
  have hS := h.isLaplace_spectralSystem hV
  obtain ⟨c, -, hp⟩ := hS.exists_hasPropagation
  obtain ⟨C, hC, hb⟩ := SpectralSystem.kernel_decay_of_propagation hS.complete hp hS.hasSupBound
    ⟨hH, hHe, hH0⟩ N
  refine ⟨C, hC, fun L hL F hF x y ↦ ?_⟩
  have := hb L hL x y
  rw [multiplierKernel_spectralSystem h hV hH0 (by linarith) hF,
    finrank_euclideanSpace_fin] at this
  exact this

/-- **Lipschitz bound of the kernels of functions of the Laplacian**: if `d(x, x') ≤ 1 / L`, the
values of the kernel of `exists_kernel_le` at `(x, y)` and `(x', y)` differ by at most
`C L^d (L d(x, x')) (1 + L d(x, y))^{-N}`. -/
theorem IsLaplaceEigenbasis.exists_kernel_sub_le (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hHe : ∀ x, H (-x) = H x)
    (hH0 : ∀ x, 1 ≤ |x| → H x = 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ F : Finset ℕ, (∀ i, lam i < L ^ 2 → i ∈ F) →
      ∀ x x' y : M, dist x x' ≤ 1 / L →
        |∑ i ∈ F, H (√(lam i) / L) * φ i x * φ i y - ∑ i ∈ F, H (√(lam i) / L) * φ i x' * φ i y| ≤
          C * L ^ d * (L * dist x x') / (1 + L * dist x y) ^ N := by
  have hS := h.isLaplace_spectralSystem hV
  obtain ⟨c, -, hp⟩ := hS.exists_hasPropagation
  obtain ⟨C, hC, hb⟩ := SpectralSystem.kernel_lipschitz_of_propagation hS.complete hp
    hS.hasSupBound hS.hasLipschitzBound ⟨hH, hHe, hH0⟩ N
  refine ⟨C, hC, fun L hL F hF x x' y hx ↦ ?_⟩
  have := hb L hL x x' y hx
  rw [multiplierKernel_spectralSystem h hV hH0 (by linarith) hF,
    multiplierKernel_spectralSystem h hV hH0 (by linarith) hF, finrank_euclideanSpace_fin] at this
  exact this

/-- **Finite propagation speed** of the wave operators `cos (t √(-Δ))`: there is a speed `c` such
that `⟨cos (t √(-Δ)) f, g⟩ = 0` if the supports of `f` and `g` are at distance at least
`r > c |t|`. Here `c` is some constant of the manifold; the optimal value `1` is not proved. -/
theorem IsLaplaceEigenbasis.exists_finite_propagation (h : IsLaplaceEigenbasis d V φ lam)
    (hV : IsRiemannianVolume d V) :
    ∃ c : ℝ, 0 < c ∧ ∀ f g : M → ℝ, MemLp f 2 V → MemLp g 2 V → ∀ t r : ℝ, c * |t| < r →
      (∀ x y, f x ≠ 0 → g y ≠ 0 → r ≤ dist x y) →
        ∑' i, Real.cos (t * √(lam i)) * (∫ x, f x * φ i x ∂V) * (∫ x, g x * φ i x ∂V) = 0 := by
  obtain ⟨c, hc, hp⟩ := (h.isLaplace_spectralSystem hV).exists_hasPropagation
  refine ⟨c, hc, ?_⟩
  rw [hV.eq_riemannianVolume]
  exact hp

/-- **The volume of small balls** is `ω_d r^d + o(r^d)` as `r → 0`, uniformly in the centre, where
`ω_d` is the volume of the unit ball of `ℝ^d`. -/
theorem IsRiemannianVolume.exists_abs_real_ball_sub_le (hV : IsRiemannianVolume d V) {η : ℝ}
    (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ x : M,
      |V.real (Metric.ball x r) -
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ d| ≤ η * r ^ d := by
  have := exists_abs_volume_real_ball_sub_le (𝓡 d) M hη
  rw [← hV.eq_riemannianVolume, finrank_euclideanSpace_fin] at this
  exact this

/-- The volume of an annulus of width `t` is at most `C t (r + t)^{d-1}`, uniformly in the centre
and in the radii. -/
theorem IsRiemannianVolume.exists_real_annulus_le (hV : IsRiemannianVolume d V) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (r t : ℝ), 0 ≤ r → 0 ≤ t →
      V.real (Metric.ball x (r + t) \ Metric.ball x r) ≤ C * t * (r + t) ^ (d - 1) := by
  have := exists_volume_annulus_le (I := 𝓡 d) (M := M) (by simpa using hd)
  rw [← hV.eq_riemannianVolume, finrank_euclideanSpace_fin] at this
  exact this

end Distance

end AnalysisToolkit.RiemannianManifold
