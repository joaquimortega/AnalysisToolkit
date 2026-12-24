/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Integral.Kernel.FiniteRank

/-!
# Projection kernels with finite trace

A kernel `K : X → X → ℂ` on a measure space is a projection kernel if it is measurable, Hermitian,
square integrable in each variable and `∫ K(x, z) K(z, y) dμ(z) = K(x, y)` at every point. It has
trace `n` if `∫ K(x, x) dμ(x) = n`.

## Main definitions

* `AnalysisToolkit.IsProjectionKernel μ K`, `AnalysisToolkit.HasTrace μ K n`.

## Main results

* `IsProjectionKernel.norm_sq_le`: `|K(x, y)|² ≤ K(x, x) K(y, y)`.
* `IsProjectionKernel.integral_norm_sq`: `∫ |K(x, y)|² dμ(y) = K(x, x)`.
* `isProjectionKernel_of_orthonormal`: the Gram kernel of a finite orthonormal family.
* `IsProjectionKernel.exists_finiteRankKernel`: a projection kernel of trace `n` is the Gram
  kernel of `n` orthonormal functions, at every point.
* `IsProjectionKernel.exists_hasTrace`: if the diagonal of a projection kernel is integrable, its
  trace is a natural number.

The kernel `∑ φᵢ(x) conj (φᵢ(y))` is Tau Ceti's `TauCeti.finiteRankKernel`. No σ-finiteness of `μ`
is used.

The reproducing kernel of a finite-dimensional subspace of `L²`, with complex scalars
(`IsReproducingKernel`, in `AnalysisToolkit.Kernels.FiniteDimensional`), follows the same
convention, `K x y = ∑ i, e i x * conj (e i y)`; a measurable one is a projection kernel
(`IsReproducingKernel.isProjectionKernel`).

**Provenance.** `PeriodicRiesz/Defs.lean` and `PeriodicRiesz/Dpp/Projection.lean` of MR3742810
(the version on the sphere is `HarmonicEnsemble/Kernel/Projection.lean` of MR3550366; same author,
Apache-2.0). The idempotence of a Gram kernel is now Tau Ceti's.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TauCeti

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {K : X → X → ℂ}

/-- `K` is a projection kernel for the measure `μ`: it is measurable, Hermitian, square integrable
in the second variable, and `∫ K(x, z) K(z, y) dμ(z) = K(x, y)`, that is, the integral operator
with kernel `K` is an orthogonal projection. All the identities hold at every point, not only almost
everywhere: the determinantal process uses the values of `K` on the diagonal. -/
structure IsProjectionKernel (μ : Measure X) (K : X → X → ℂ) : Prop where
  /-- The kernel is measurable. -/
  measurable : Measurable (Function.uncurry K)
  /-- The functions `K(x, ·)` are square integrable. -/
  memLp (x : X) : MemLp (K x) 2 μ
  /-- The kernel is Hermitian. -/
  conj_apply (x y : X) : (starRingEnd ℂ) (K x y) = K y x
  /-- The operator is idempotent: `∫ K(x, z) K(z, y) dμ(z) = K(x, y)`. -/
  integral_mul (x y : X) : ∫ z, K x z * K z y ∂μ = K x y

/-- The trace of the kernel `K` is `n`: the diagonal is integrable and `∫ K(x, x) dμ(x) = n`. -/
def HasTrace (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : Prop :=
  Integrable (fun x ↦ K x x) μ ∧ ∫ x, K x x ∂μ = n

namespace IsProjectionKernel

/-- The function `K(·, x)` of a projection kernel is square integrable. -/
theorem memLp_left (hK : IsProjectionKernel μ K) (x : X) : MemLp (fun z ↦ K z x) 2 μ := by
  have h : star (K x) = fun z ↦ K z x := funext fun z ↦ hK.conj_apply x z
  exact h ▸ (hK.memLp x).star

/-- The class of `K(·, x)` in `L²(μ)`. -/
private def kvec (hK : IsProjectionKernel μ K) (x : X) : Lp ℂ 2 μ :=
  (hK.memLp_left x).toLp _

private theorem coeFn_kvec (hK : IsProjectionKernel μ K) (x : X) :
    hK.kvec x =ᵐ[μ] fun z ↦ K z x :=
  (hK.memLp_left x).coeFn_toLp

private theorem inner_kvec (hK : IsProjectionKernel μ K) (x y : X) :
    inner ℂ (hK.kvec x) (hK.kvec y) = K x y := by
  rw [L2.inner_def, ← hK.integral_mul x y]
  refine integral_congr_ae ?_
  filter_upwards [hK.coeFn_kvec x, hK.coeFn_kvec y] with z hx hy
  rw [hx, hy, RCLike.inner_apply, hK.conj_apply, mul_comm]

private theorem norm_kvec_sq (hK : IsProjectionKernel μ K) (x : X) :
    ‖hK.kvec x‖ ^ 2 = (K x x).re := by
  rw [← hK.inner_kvec x x]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The diagonal of a projection kernel is nonnegative. -/
theorem re_apply_self_nonneg (hK : IsProjectionKernel μ K) (x : X) : 0 ≤ (K x x).re :=
  hK.norm_kvec_sq x ▸ sq_nonneg _

/-- The diagonal value `K(x, x)` of a projection kernel is its real part. -/
theorem ofReal_re_apply_self (hK : IsProjectionKernel μ K) (x : X) : ((K x x).re : ℂ) = K x x :=
  Complex.conj_eq_iff_re.1 (hK.conj_apply x x)

/-- `|K(x, y)|² ≤ K(x, x) K(y, y)` for a projection kernel. -/
theorem norm_sq_le (hK : IsProjectionKernel μ K) (x y : X) :
    ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  rw [← hK.norm_kvec_sq x, ← hK.norm_kvec_sq y, ← mul_pow, ← hK.inner_kvec x y]
  gcongr
  exact norm_inner_le_norm _ _

/-- The modulus of a projection kernel is symmetric. -/
theorem norm_apply_comm (hK : IsProjectionKernel μ K) (x y : X) : ‖K y x‖ = ‖K x y‖ := by
  rw [← hK.conj_apply x y, RCLike.norm_conj]

/-- `y ↦ |K(x, y)|²` is integrable. -/
theorem integrable_norm_sq_apply (hK : IsProjectionKernel μ K) (x : X) :
    Integrable (fun y ↦ ‖K x y‖ ^ 2) μ :=
  (hK.memLp x).integrable_norm_pow two_ne_zero

/-- `∫ |K(x, y)|² dμ(y) = K(x, x)` for a projection kernel. -/
theorem integral_norm_sq (hK : IsProjectionKernel μ K) (x : X) :
    ∫ y, ‖K x y‖ ^ 2 ∂μ = (K x x).re := by
  have h : ∫ y, ((‖K x y‖ ^ 2 : ℝ) : ℂ) ∂μ = K x x := by
    rw [← hK.integral_mul x x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    rw [← hK.conj_apply x y, Complex.mul_conj']
    norm_cast
  rw [← h, integral_complex_ofReal, Complex.ofReal_re]

/-- The diagonal of a projection kernel is measurable. -/
theorem measurable_re_apply_self (hK : IsProjectionKernel μ K) :
    Measurable fun x ↦ (K x x).re :=
  Complex.measurable_re.comp (hK.measurable.comp (measurable_id.prodMk measurable_id))

/-- For a projection kernel with a trace, `|K(x, y)|²` is integrable on the product. -/
theorem integrable_norm_sq [SFinite μ] (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    Integrable (fun p : X × X ↦ ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
  have hd : Integrable (fun x ↦ (K x x).re) μ := hn.1.re
  have h : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  refine (hd.mul_prod hd).mono' (h.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hK.norm_sq_le p.1 p.2

/-! ### A projection kernel of finite trace is a Gram kernel -/

/-- The span `H` of the functions `K(·, x)`. -/
private def range (hK : IsProjectionKernel μ K) : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.span ℂ (Set.range hK.kvec)

private theorem kvec_mem (hK : IsProjectionKernel μ K) (x : X) : hK.kvec x ∈ hK.range :=
  Submodule.subset_span (mem_range_self x)

/-- The reproducing property: `x ↦ ⟪K(·, x), h⟫` represents `h ∈ H`. -/
private theorem coeFn_ae_eq_inner (hK : IsProjectionKernel μ K) {h : Lp ℂ 2 μ}
    (hh : h ∈ hK.range) : h =ᵐ[μ] fun x ↦ inner ℂ (hK.kvec x) h := by
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨y, rfl⟩ := hh
    simpa only [hK.inner_kvec] using hK.coeFn_kvec y
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx, inner_zero_right, Pi.zero_apply]
  | add f g _ _ hf hg =>
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, inner_add_right]
  | smul c f _ hf =>
    filter_upwards [Lp.coeFn_smul c f, hf] with x h1 h2
    rw [h1, Pi.smul_apply, h2, inner_smul_right, smul_eq_mul]

private theorem measurable_inner (hK : IsProjectionKernel μ K) {h : Lp ℂ 2 μ}
    (hh : h ∈ hK.range) : Measurable fun x ↦ inner ℂ (hK.kvec x) h := by
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨y, rfl⟩ := hh
    simp only [hK.inner_kvec]
    exact hK.measurable.of_uncurry_right
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [inner_add_right]
    exact hf.add hg
  | smul c f _ hf =>
    simp only [inner_smul_right]
    exact hf.const_mul c

/-- An orthonormal system of the span `H` has at most `∫ K(x, x) dμ(x)` elements. -/
private theorem card_le_of_orthonormal (hK : IsProjectionKernel μ K)
    (hi : Integrable (fun x ↦ K x x) μ)
    {m : ℕ} {e : Fin m → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (hmem : ∀ i, e i ∈ hK.range) :
    (m : ℝ) ≤ (∫ x, K x x ∂μ).re := by
  have hint (i : Fin m) : Integrable (fun x ↦ ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2) μ :=
    ((Lp.memLp (e i)).integrable_norm_pow two_ne_zero).congr <| by
      filter_upwards [hK.coeFn_ae_eq_inner (hmem i)] with x hx
      rw [hx]
  have hone (i : Fin m) : ∫ x, ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2 ∂μ = 1 := by
    have h : ∫ x, ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2 ∂μ = ∫ x, ‖e i x‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hK.coeFn_ae_eq_inner (hmem i)] with x hx
      rw [hx]
    have h2 : ∫ x, ‖e i x‖ ^ 2 ∂μ = ‖e i‖ ^ 2 := by
      have := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) (e i) (e i))
      rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner (e i) (e i))] at this
      simp only [inner_self_eq_norm_sq] at this
      exact this.symm
    rw [h, h2, he.1 i, one_pow]
  have hbessel (x : X) : ∑ i, ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2 ≤ (K x x).re := by
    rw [← hK.norm_kvec_sq x]
    simp_rw [norm_inner_symm (hK.kvec x)]
    exact he.sum_inner_products_le _
  have h := integral_mono (integrable_finsetSum _ fun i _ ↦ hint i) hi.re hbessel
  rw [integral_finsetSum _ fun i _ ↦ hint i, integral_re hi] at h
  simpa [hone] using h

end IsProjectionKernel

/-- The Gram kernel `∑ φᵢ(x) conj (φᵢ(y))` of a finite orthonormal family of measurable functions
is a projection kernel. -/
theorem isProjectionKernel_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → X → ℂ} (hm : ∀ i, Measurable (φ i)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    IsProjectionKernel μ (finiteRankKernel φ) where
  measurable := measurable_finiteRankKernel hm
  memLp := memLp_finiteRankKernel hφ
  conj_apply := star_finiteRankKernel φ
  integral_mul := integral_finiteRankKernel_mul_finiteRankKernel hφ ho

/-- The trace of the Gram kernel of a finite orthonormal family is the number of functions. -/
theorem hasTrace_finiteRankKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → X → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    HasTrace μ (finiteRankKernel φ) (Fintype.card ι) :=
  ⟨integrable_finiteRankKernel_self hφ,
    integral_finiteRankKernel_self fun i ↦ by rw [ho]; simp⟩

/-- A projection kernel with integrable diagonal is the Gram kernel of a finite orthonormal family
of measurable functions. -/
private theorem IsProjectionKernel.exists_eq_finiteRankKernel (hK : IsProjectionKernel μ K)
    (hi : Integrable (fun x ↦ K x x) μ) :
    ∃ (m : ℕ) (φ : Fin m → X → ℂ), (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) ∧
      K = finiteRankKernel φ := by
  have hrank : Module.rank ℂ hK.range ≤ ⌊(∫ x, K x x ∂μ).re⌋₊ := by
    refine rank_le fun s hs ↦ ?_
    have hv : LinearIndependent ℂ fun i : Fin s.card ↦ (s.equivFin.symm i : hK.range) :=
      hs.comp _ s.equivFin.symm.injective
    exact Nat.le_floor <| hK.card_le_of_orthonormal hi
      ((InnerProductSpace.gramSchmidtNormed_orthonormal hv).comp_linearIsometry
        hK.range.subtypeₗᵢ) fun i ↦ Subtype.prop _
  have : FiniteDimensional ℂ hK.range :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  let e := stdOrthonormalBasis ℂ hK.range
  let φ : Fin (Module.finrank ℂ hK.range) → X → ℂ :=
    fun i x ↦ inner ℂ (hK.kvec x) (e i : Lp ℂ 2 μ)
  have hae (i) : (e i : Lp ℂ 2 μ) =ᵐ[μ] φ i := hK.coeFn_ae_eq_inner (e i).property
  have hm (i) : Measurable (φ i) := hK.measurable_inner (e i).property
  have hφ (i) : MemLp (φ i) 2 μ := (Lp.memLp (e i : Lp ℂ 2 μ)).ae_eq (hae i)
  have ho (i j) : ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0 := by
    have h : ∫ x, φ i x * star (φ j x) ∂μ =
        inner ℂ (e j : Lp ℂ 2 μ) (e i : Lp ℂ 2 μ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae i, hae j] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
    rw [h, ← Submodule.coe_inner, e.inner_eq_ite]
    simp only [eq_comm]
  have hker : K = finiteRankKernel φ := by
    ext x y
    have h := e.sum_inner_mul_inner ⟨_, hK.kvec_mem x⟩ ⟨_, hK.kvec_mem y⟩
    simp only [Submodule.coe_inner, hK.inner_kvec] at h
    rw [← h, finiteRankKernel_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← starRingEnd_apply, inner_conj_symm]
  exact ⟨_, φ, hm, hφ, ho, hker⟩

/-- A projection kernel with integrable diagonal has a trace which is a natural number. -/
theorem IsProjectionKernel.exists_hasTrace (hK : IsProjectionKernel μ K)
    (hi : Integrable (fun x ↦ K x x) μ) : ∃ n : ℕ, HasTrace μ K n := by
  obtain ⟨m, φ, -, hφ, ho, hker⟩ := hK.exists_eq_finiteRankKernel hi
  have h := hasTrace_finiteRankKernel hφ ho
  rw [← hker] at h
  exact ⟨_, h⟩

/-- A projection kernel with trace `n` is the Gram kernel of an orthonormal family of `n`
measurable functions; the identity holds at every point. -/
theorem IsProjectionKernel.exists_finiteRankKernel (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) :
    ∃ φ : Fin n → X → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) ∧
      K = finiteRankKernel φ := by
  obtain ⟨m, φ, hm, hφ, ho, hker⟩ := hK.exists_eq_finiteRankKernel hn.1
  have hcard : m = n := by
    have h := (hasTrace_finiteRankKernel hφ ho).2
    rw [← hker, hn.2, Fintype.card_fin] at h
    exact_mod_cast h.symm
  exact hcard ▸ ⟨φ, hm, hφ, ho, hker⟩

end AnalysisToolkit
