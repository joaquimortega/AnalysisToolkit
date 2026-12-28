/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Gaussian analytic functions: definitions and the covariance kernel

For a sequence of functions `uₙ : X → ℂ` and coefficients `aₙ(ω)`, the random function is
`∑ₙ aₙ uₙ`.  The coefficients of a Gaussian analytic function are independent standard proper
complex Gaussians (`TauCeti.Probability.properComplexGaussianScalar`, density `π⁻¹ e^{-‖z‖²}`, so
`E ‖aₙ‖² = 1`).

The kernels and the sum are defined for functions on any type `X`, and the laws of the values of the
sum are proved for them (`AnalysisToolkit.GaussianAnalytic.Law`).  Gaussian analytic functions are
those of a system `IsGAFSystem` of entire functions on `ℂ`.  The holomorphy and the zeros of the sum
are not treated for functions on a domain: for the disc, `∑ ‖uₙ‖²` is in general not bounded on
compact sets of the plane.

## Main definitions

* `AnalysisToolkit.covKernel u`: the covariance kernel `K(z, w) = ∑ₙ uₙ(z) conj (uₙ(w))`.
* `AnalysisToolkit.corrKernel u`: the correlation `θ(z, w) = K(z, w) / (K(z, z) K(w, w))^{1/2}`.
* `AnalysisToolkit.IsGAFSystem u`: the `uₙ` are entire and `∑ ‖uₙ‖²` is bounded on compact sets.
* `AnalysisToolkit.IsStdComplexGaussianSeq a P`: the `aₙ` are independent standard complex
  Gaussians.
* `AnalysisToolkit.gaf u a ω`: the sum `∑ₙ aₙ(ω) uₙ`, as the limit of the partial sums.
* `AnalysisToolkit.normGaf u a ω`: the normalized function `gaf(z) / K(z, z)^{1/2}`.

## Main results

The matrices `(K(zᵢ, zⱼ))`, where the series converges, and `(θ(zᵢ, zⱼ))` are positive
semidefinite, `‖θ‖ ≤ 1`, and for a system `K` is continuous and holomorphic in the first variable.
There is a sequence of independent standard complex Gaussians
(`AnalysisToolkit.exists_isStdComplexGaussianSeq`).

**Provenance.** MR3254523, `RandomZeros/Defs.lean`, `System.lean`, `System/Vector.lean`,
`Correlation.lean` (same author, Apache-2.0).  The Gaussian law of the coefficients is that of Tau
Ceti; the map to `ℓ²` is now private, and the kernels and the sum are for functions on any type.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace AnalysisToolkit

/-- The covariance kernel `K(z, w) = ∑ₙ uₙ(z) conj (uₙ(w))` of the random function `∑ₙ aₙ uₙ`.
It is `0` where the series does not converge absolutely. -/
def covKernel {X : Type*} (u : ℕ → X → ℂ) (z w : X) : ℂ :=
  ∑' n, u n z * conj (u n w)

/-- The correlation `θ(z, w) = K(z, w) / (K(z, z) K(w, w))^{1/2}`, the covariance kernel of the
normalized function.  It is `0` if `K` vanishes at `(z, z)` or at `(w, w)`. -/
def corrKernel {X : Type*} (u : ℕ → X → ℂ) (z w : X) : ℂ :=
  covKernel u z w / (√((covKernel u z z).re * (covKernel u w w).re) : ℂ)

/-- The hypotheses under which `∑ aₙ uₙ` is a Gaussian analytic function: the `uₙ` are entire and
`∑ ‖uₙ‖²` is bounded on compact sets.  For finitely many functions take `uₙ = 0` for the other
`n`. -/
structure IsGAFSystem (u : ℕ → ℂ → ℂ) : Prop where
  /-- Every `uₙ` is entire. -/
  differentiable : ∀ n, Differentiable ℂ (u n)
  /-- The partial sums of `∑ ‖uₙ‖²` are uniformly bounded on every closed disc about `0`. -/
  exists_bound : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M

/-- `(aₙ)` is a sequence of independent random variables, each with the standard proper complex
Gaussian law (density `π⁻¹ e^{-‖z‖²}`). -/
structure IsStdComplexGaussianSeq {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → ℂ) (P : Measure Ω) :
    Prop where
  /-- Every `aₙ` is a standard complex Gaussian. -/
  hasLaw : ∀ n, HasLaw (a n) properComplexGaussianScalar P
  /-- The `aₙ` are independent. -/
  iIndepFun : iIndepFun a P

/-- The random function `∑ₙ aₙ(ω) uₙ(z)`, the limit of the partial sums in the order of `ℕ` (the
series need not converge absolutely).  Where there is no limit the value is a junk value. -/
def gaf {X Ω : Type*} (u : ℕ → X → ℂ) (a : ℕ → Ω → ℂ) (ω : Ω) (z : X) : ℂ :=
  limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n ω * u n z

/-- The normalized function `f̂(z) = f(z) / K(z, z)^{1/2}`, where `f = gaf u a ω`. -/
def normGaf {X Ω : Type*} (u : ℕ → X → ℂ) (a : ℕ → Ω → ℂ) (ω : Ω) (z : X) : ℂ :=
  gaf u a ω z / (√(covKernel u z z).re : ℂ)

end AnalysisToolkit

end

public section

namespace AnalysisToolkit

/-- There is a sequence of independent standard complex Gaussians, on the countable product of the
law of one of them. -/
theorem exists_isStdComplexGaussianSeq : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (a : ℕ → Ω → ℂ), IsStdComplexGaussianSeq a P := by
  refine ⟨ℕ → ℂ, inferInstance, Measure.infinitePi fun _ ↦ properComplexGaussianScalar,
    fun n ω ↦ ω n, fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, ?_⟩, ?_⟩
  · exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ properComplexGaussianScalar) n).map_eq
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ properComplexGaussianScalar) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id

variable {u : ℕ → ℂ → ℂ}

/-- For a system `u` as in `IsGAFSystem` the series `∑ |uₙ(z)|²` converges at every point. -/
theorem IsGAFSystem.summable (hu : IsGAFSystem u) (z : ℂ) : Summable fun n ↦ ‖u n z‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hu.exists_bound ‖z‖
  exact summable_of_sum_le (fun _ ↦ by positivity) (hM z (by simp))

section AnyType

variable {X : Type*} {u : ℕ → X → ℂ}

/-- The series `∑ uₙ(z) conj uₙ(w)` converges if `∑ ‖uₙ‖²` converges at `z` and at `w`. -/
private theorem summable_mul_conj {z w : X} (hz : Summable fun n ↦ ‖u n z‖ ^ 2)
    (hw : Summable fun n ↦ ‖u n w‖ ^ 2) : Summable fun n ↦ u n z * conj (u n w) := by
  refine Summable.of_norm_bounded ((hz.add hw).div_const 2) fun n ↦ ?_
  rw [norm_mul, RCLike.norm_conj]
  linarith [two_mul_le_add_sq ‖u n z‖ ‖u n w‖]

/-- `K(z, z) = ∑ ‖uₙ(z)‖²`.  Both sides are `0` if the series diverges. -/
theorem covKernel_self (z : X) : covKernel u z z = ((∑' n, ‖u n z‖ ^ 2 : ℝ) : ℂ) := by
  rw [covKernel, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by
    rw [Complex.mul_conj']
    push_cast
    rfl

/-- The covariance kernel is Hermitian. -/
theorem conj_covKernel (z w : X) : conj (covKernel u z w) = covKernel u w z := by
  rw [covKernel, covKernel, Complex.conj_tsum]
  exact tsum_congr fun n ↦ by simp [mul_comm]

/-- If `∑ ‖uₙ‖²` converges at `z` and at `w`, the series of the covariance kernel converges to
`K(z, w)`. -/
theorem hasSum_covKernel {z w : X} (hz : Summable fun n ↦ ‖u n z‖ ^ 2)
    (hw : Summable fun n ↦ ‖u n w‖ ^ 2) :
    HasSum (fun n ↦ u n z * conj (u n w)) (covKernel u z w) :=
  (summable_mul_conj hz hw).hasSum

/-- `K(z, z) = 0` where `∑ ‖uₙ(z)‖²` diverges. -/
private theorem covKernel_self_of_not_summable {z : X} (hz : ¬Summable fun n ↦ ‖u n z‖ ^ 2) :
    covKernel u z z = 0 := by
  rw [covKernel_self, tsum_eq_zero_of_not_summable hz, ofReal_zero]

/-- `θ(z, w) = 0` where `∑ ‖uₙ(z)‖²` or `∑ ‖uₙ(w)‖²` diverges. -/
private theorem corrKernel_of_not_summable {z w : X}
    (h : ¬((Summable fun n ↦ ‖u n z‖ ^ 2) ∧ Summable fun n ↦ ‖u n w‖ ^ 2)) :
    corrKernel u z w = 0 := by
  rcases not_and_or.1 h with h | h <;> simp [corrKernel, covKernel_self_of_not_summable h]

/-- If `K(z, z) > 0` then `∑ ‖uₙ(z)‖²` converges. -/
theorem summable_norm_sq_of_covKernel_self_pos {z : X} (hz : 0 < (covKernel u z z).re) :
    Summable fun n ↦ ‖u n z‖ ^ 2 := by
  by_contra h
  simp [covKernel_self_of_not_summable h] at hz

end AnyType

/-! ### The map `z ↦ (uₙ(z))ₙ` with values in `ℓ²` -/

/-- The vector `(uₙ(z))ₙ ∈ ℓ²`. -/
private noncomputable def kernelVec {X : Type*} {u : ℕ → X → ℂ}
    (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z : X) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ u n z, memℓp_gen (by simpa using hu z)⟩

/-- The partial sums of `z ↦ (uₙ(z))ₙ`. -/
private noncomputable def partialKernelVec (u : ℕ → ℂ → ℂ) (N : ℕ) (z : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ n ∈ Finset.range N, u n z • lp.single 2 n (1 : ℂ)

/-- The coordinates of the partial sums. -/
private theorem partialKernelVec_apply (N : ℕ) (z : ℂ) (n : ℕ) :
    partialKernelVec u N z n = if n < N then u n z else 0 := by
  rw [partialKernelVec, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, smul_eq_mul]
  simp [Pi.single_apply]

/-- The partial sums are holomorphic. -/
private theorem differentiable_partialKernelVec (hd : ∀ n, Differentiable ℂ (u n)) (N : ℕ) :
    Differentiable ℂ (partialKernelVec u N) := by
  unfold partialKernelVec
  exact Differentiable.fun_sum fun n _ ↦ (hd n).smul_const _

/-- The norm of `ℓ²`. -/
private theorem norm_sq_ell2 (f : lp (fun _ : ℕ ↦ ℂ) 2) : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using this

/-- The partial sums are locally uniformly bounded. -/
private theorem exists_norm_partialKernelVec_le
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) R, ∀ N, ‖partialKernelVec u N z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hbd R
  refine ⟨√M, Real.sqrt_nonneg _, fun z hz N ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_sq_ell2, tsum_eq_sum (s := Finset.range N)]
  · refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_) (hM z hz (Finset.range N))
    rw [partialKernelVec_apply, ite_eq_left (Finset.mem_range.1 hn)]
  · intro n hn
    rw [partialKernelVec_apply, ite_eq_right (by simpa using hn)]
    simp

/-- The partial sums converge pointwise. -/
private theorem tendsto_partialKernelVec (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z : ℂ) :
    Tendsto (fun N ↦ partialKernelVec u N z) atTop (𝓝 (kernelVec hu z)) := by
  have h := (lp.hasSum_single (p := 2) (by simp) (kernelVec hu z)).tendsto_sum_nat
  refine h.congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← lp.single_smul]
  simp [kernelVec]

/-- Equicontinuity and pointwise convergence of the partial sums. -/
private theorem tendstoLocallyUniformly_partialKernelVec (hd : ∀ n, Differentiable ℂ (u n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (hs : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) :
    TendstoLocallyUniformly (partialKernelVec u) (kernelVec hs) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z₀
  obtain ⟨M, hM0, hM⟩ := exists_norm_partialKernelVec_le hbd (‖z₀‖ + 2)
  have hball : ∀ x ∈ ball z₀ 1, ∀ N, ‖deriv (partialKernelVec u N) x‖ ≤ M := by
    intro x hx N
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (f := partialKernelVec u N) (c := x)
      one_pos
      (differentiable_partialKernelVec hd N).diffContOnCl (C := M) (fun w hw ↦ hM w ?_ N)
    · simpa using h
    · rw [mem_closedBall_zero_iff]
      have h1 := norm_sub_norm_le w z₀
      have h2 := dist_triangle w x z₀
      rw [mem_sphere] at hw
      rw [mem_ball] at hx
      rw [← dist_eq_norm] at h1
      linarith
  have hlip : ∀ N, ∀ x ∈ ball z₀ 1,
      dist (partialKernelVec u N x) (partialKernelVec u N z₀) ≤ M * dist x z₀ := by
    intro N x hx
    simpa [dist_eq_norm] using (convex_ball z₀ 1).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (differentiable_partialKernelVec hd N) y) (fun y hy ↦ hball y hy N)
      (mem_ball_self one_pos) hx
  have hlipU : ∀ x ∈ ball z₀ 1,
      dist (kernelVec hs x) (kernelVec hs z₀) ≤ M * dist x z₀ := fun x hx ↦
    le_of_tendsto ((tendsto_partialKernelVec hs x).dist (tendsto_partialKernelVec hs z₀))
      (Eventually.of_forall fun N ↦ hlip N x hx)
  set δ := min 1 (ε / (3 * (M + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨ball z₀ δ, ball_mem_nhds _ hδ, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (tendsto_partialKernelVec hs z₀)) (ε / 3)
    (by positivity)] with N hN x hx
  have hx1 : x ∈ ball z₀ 1 := ball_subset_ball (min_le_left _ _) hx
  have hd : M * dist x z₀ < ε / 3 := by
    have h1 : dist x z₀ < ε / (3 * (M + 1)) := (mem_ball.1 hx).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [dist_nonneg (x := x) (y := z₀)]
  have h1 := hlip N x hx1
  have h2 := hlipU x hx1
  have h3 := dist_triangle4 (kernelVec hs x) (kernelVec hs z₀) (partialKernelVec u N z₀)
    (partialKernelVec u N x)
  rw [dist_comm (kernelVec hs z₀) (partialKernelVec u N z₀),
    dist_comm (partialKernelVec u N z₀) (partialKernelVec u N x)] at h3
  linarith

/-- `z ↦ (uₙ(z))ₙ` is holomorphic with values in `ℓ²`. -/
private theorem differentiable_kernelVec (hd : ∀ n, Differentiable ℂ (u n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (hs : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) :
    Differentiable ℂ (kernelVec hs) := by
  rw [← differentiableOn_univ]
  have h := tendstoLocallyUniformly_partialKernelVec hd hbd hs
  exact (tendstoLocallyUniformlyOn_univ.2 h).differentiableOn
    (Eventually.of_forall fun N ↦ (differentiable_partialKernelVec hd N).differentiableOn)
    isOpen_univ

/-- `K(z, w) = ⟪U w, U z⟫` with `U z = (uₙ(z))ₙ`. -/
private theorem covKernel_eq_inner {X : Type*} {u : ℕ → X → ℂ}
    (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : X) :
    covKernel u z w = inner ℂ (kernelVec hu w) (kernelVec hu z) := by
  rw [lp.inner_eq_tsum, covKernel]
  simp [kernelVec, RCLike.inner_apply]

/-- `K(z, z) = ‖U z‖²`. -/
private theorem re_covKernel_self {X : Type*} {u : ℕ → X → ℂ}
    (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z : X) :
    (covKernel u z z).re = ‖kernelVec hu z‖ ^ 2 := by
  rw [covKernel_eq_inner hu, inner_self_eq_norm_sq_to_K]
  norm_cast

/-! ### Properties of the kernel and of the correlation -/

section AnyType

variable {X : Type*} {u : ℕ → X → ℂ}

/-- The matrix `(K(zᵢ, zⱼ))` is positive semidefinite if `∑ ‖uₙ‖²` converges at the points
`zᵢ`. -/
theorem posSemidef_covKernel {ι : Type*} (z : ι → X)
    (hu : ∀ i, Summable fun n ↦ ‖u n (z i)‖ ^ 2) :
    (Matrix.of fun i j ↦ covKernel u (z i) (z j)).PosSemidef := by
  convert (Matrix.posSemidef_gram ℂ
    (kernelVec (u := fun n i ↦ u n (z i)) hu)).transpose using 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.gram_apply, ← covKernel_eq_inner hu, Matrix.of_apply]
  rfl

/-- The matrix `(θ(zᵢ, zⱼ))` is positive semidefinite if `∑ ‖uₙ‖²` converges at every point. -/
private theorem posSemidef_corrKernel_of_summable (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) :
    (Matrix.of (corrKernel u)).PosSemidef := by
  have h := (Matrix.posSemidef_gram ℂ fun z ↦
    ((‖kernelVec hu z‖⁻¹ : ℝ) : ℂ) • kernelVec hu z).transpose
  convert h using 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.gram_apply, inner_smul_left, inner_smul_right, conj_ofReal,
    ← covKernel_eq_inner hu, Matrix.of_apply, corrKernel, re_covKernel_self hu,
    re_covKernel_self hu,
    ← mul_pow, Real.sqrt_sq (by positivity)]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- The correlation and the normalized function do not see the points where `∑ ‖uₙ‖²` diverges:
they are those of functions `vₙ` for which the series converges everywhere. -/
private theorem exists_summable_corrKernel_eq (u : ℕ → X → ℂ) {ι : Type*} (z : ι → X) :
    ∃ v : ℕ → ι → ℂ, (∀ i, Summable fun n ↦ ‖v n i‖ ^ 2) ∧
      (∀ i j, corrKernel u (z i) (z j) = corrKernel v i j) ∧
      ∀ {Ω : Type*} (a : ℕ → Ω → ℂ) (ω : Ω) (i : ι), normGaf u a ω (z i) = normGaf v a ω i := by
  classical
  refine ⟨fun n i ↦ if Summable fun m ↦ ‖u m (z i)‖ ^ 2 then u n (z i) else 0, fun i ↦ ?_,
    fun i j ↦ ?_, fun a ω i ↦ ?_⟩
  · by_cases h : Summable fun m ↦ ‖u m (z i)‖ ^ 2 <;> simp [h]
  · by_cases h : (Summable fun m ↦ ‖u m (z i)‖ ^ 2) ∧ Summable fun m ↦ ‖u m (z j)‖ ^ 2
    · simp [corrKernel, covKernel, h.1, h.2]
    · rw [corrKernel_of_not_summable h]
      rcases not_and_or.1 h with h | h <;> simp [corrKernel, covKernel, h]
  · by_cases h : Summable fun m ↦ ‖u m (z i)‖ ^ 2
    · simp [normGaf, gaf, covKernel, h]
    · rw [normGaf, covKernel_self_of_not_summable h]
      simp [normGaf, covKernel, h]

/-- The matrix `(θ(zᵢ, zⱼ))` is positive semidefinite. Where `∑ ‖uₙ(zᵢ)‖²` diverges, the row and
the column of `zᵢ` are `0`. -/
theorem posSemidef_corrKernel (u : ℕ → X → ℂ) {ι : Type*} (z : ι → X) :
    (Matrix.of fun i j ↦ corrKernel u (z i) (z j)).PosSemidef := by
  obtain ⟨v, hv, he, -⟩ := exists_summable_corrKernel_eq.{_, _, 0} u z
  simp_rw [he]
  exact posSemidef_corrKernel_of_summable hv

/-- `θ(z, z) = 1` where `K(z, z) > 0`. -/
theorem corrKernel_self {z : X} (hz : 0 < (covKernel u z z).re) : corrKernel u z z = 1 := by
  rw [corrKernel, Real.sqrt_mul_self hz.le]
  rw [covKernel_self, Complex.ofReal_re] at hz ⊢
  exact div_self (Complex.ofReal_ne_zero.2 hz.ne')

/-- The normalized correlation is Hermitian. -/
theorem conj_corrKernel (u : ℕ → X → ℂ) (z w : X) : conj (corrKernel u z w) = corrKernel u w z := by
  rw [corrKernel, corrKernel, map_div₀, conj_covKernel, Complex.conj_ofReal, mul_comm]

/-- `‖θ(z, w)‖ ≤ 1`. Where `∑ ‖uₙ‖²` diverges at `z` or at `w`, `θ(z, w) = 0` in Lean. -/
theorem norm_corrKernel_le_one (u : ℕ → X → ℂ) (z w : X) : ‖corrKernel u z w‖ ≤ 1 := by
  by_cases h : (Summable fun n ↦ ‖u n z‖ ^ 2) ∧ Summable fun n ↦ ‖u n w‖ ^ 2
  swap
  · simp [corrKernel_of_not_summable h]
  -- the restriction of the `uₙ` to the points `z` and `w`
  have hu : ∀ b : Bool, Summable fun n ↦ ‖u n (bif b then z else w)‖ ^ 2 := by simp [h.1, h.2]
  -- `corrKernel u z w` only sees the values at `z` and `w`: it is that of the restriction
  change ‖corrKernel (fun n b ↦ u n (bif b then z else w)) true false‖ ≤ 1
  rw [corrKernel, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    re_covKernel_self hu, re_covKernel_self hu, covKernel_eq_inner hu, ← mul_pow,
    Real.sqrt_sq (by positivity)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [mul_comm]
  exact norm_inner_le_norm _ _

/-- The modulus of the normalized correlation is symmetric. -/
theorem norm_corrKernel_comm (u : ℕ → X → ℂ) (z w : X) :
    ‖corrKernel u w z‖ = ‖corrKernel u z w‖ := by
  rw [← conj_corrKernel u z w, RCLike.norm_conj]

end AnyType


/-- The covariance kernel is continuous. -/
theorem IsGAFSystem.continuous_covKernel (hu : IsGAFSystem u) :
    Continuous fun p : ℂ × ℂ ↦ covKernel u p.1 p.2 := by
  simp only [covKernel_eq_inner hu.summable]
  have := (differentiable_kernelVec hu.differentiable hu.exists_bound hu.summable).continuous
  fun_prop

/-- The covariance kernel is holomorphic in the first variable. -/
theorem IsGAFSystem.differentiable_covKernel (hu : IsGAFSystem u) (w : ℂ) :
    Differentiable ℂ fun z ↦ covKernel u z w := by
  simp only [covKernel_eq_inner hu.summable]
  exact (innerSL ℂ (kernelVec hu.summable w)).differentiable.comp
    (differentiable_kernelVec hu.differentiable hu.exists_bound hu.summable)

/-- The correlation is continuous if the kernel is positive on the diagonal. -/
theorem IsGAFSystem.continuous_corrKernel (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) :
    Continuous fun p : ℂ × ℂ ↦ corrKernel u p.1 p.2 := by
  have h2 : Continuous fun w ↦ covKernel u w w :=
    hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
  refine hu.continuous_covKernel.div (Complex.continuous_ofReal.comp
    (((Complex.continuous_re.comp (h2.comp continuous_fst)).mul
      (Complex.continuous_re.comp (h2.comp continuous_snd))).sqrt)) fun q ↦ ?_
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos (hK q.1) (hK q.2))).ne'

end AnalysisToolkit
