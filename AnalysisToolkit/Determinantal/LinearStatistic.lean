/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Determinantal.Process

/-!
# Linear statistics of the determinantal process of a projection kernel

For a projection kernel `K` of finite trace, the linear statistic `N(f) = ∑ f(xⱼ)` has mean
`∫ K(x, x) f(x) dμ` and variance `½ ∬ |f(x) - f(y)|² |K(x, y)|² dμ dμ`. The variance formula holds
for every almost everywhere strongly measurable `f` for which the right-hand side is finite: then
`∫ K(x, x) |f|² dμ` is finite too.

## Main definitions

* `AnalysisToolkit.linStat f x = ∑ j, f (x j)`, `AnalysisToolkit.countIn A x`.

## Main results

* `IsProjectionKernel.integrable_norm_sub_sq_iff`: for finite trace,
  `∬ |f(x) - f(y)|² |K(x, y)|² < ∞` if and only if `∫ K(x, x) |f(x)|² < ∞`.
* `lintegral_linStat_dppMeasure`, `integral_linStat_dppMeasure`: the mean.
* `covariance_linStat_dppMeasure`, `variance_linStat_dppMeasure`,
  `integral_norm_sq_linStat_sub_dppMeasure` (complex `f`).
* `variance_countIn_dppMeasure`: `Var N(A) = ∫_{A × Aᶜ} |K|²`; `covariance_countIn_dppMeasure`.

**Provenance.** `HarmonicEnsemble/Dpp/LinearStatistic.lean` of MR3550366 (same author, Apache-2.0),
on a general measure space, for unbounded functions, with the complex form added. The formula for
the covariance with `K(x, x)` and `f(x) g(y)` is Tau Ceti's
(`TauCeti.covariance_sum_apply_determinantalEnsemble`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {K : X → X → ℂ}

/-! ### Linear statistics -/

/-- The linear statistic `∑ j, f (x j)` of the configuration `x`. -/
def linStat {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : X → M) (x : ι → X) : M :=
  ∑ j, f (x j)

/-- The number of points of the configuration `x` in the set `A`, as a real number. -/
def countIn {ι : Type*} [Fintype ι] (A : Set X) (x : ι → X) : ℝ :=
  linStat (A.indicator fun _ ↦ (1 : ℝ)) x

/-- A linear statistic of a measurable function is measurable. -/
theorem measurable_linStat {ι M : Type*} [Fintype ι] [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] {f : X → M} (hf : Measurable f) :
    Measurable (linStat f : (ι → X) → M) :=
  Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)

/-- The number of points in a measurable set is measurable. -/
theorem measurable_countIn {ι : Type*} [Fintype ι] {A : Set X} (hA : MeasurableSet A) :
    Measurable (countIn A : (ι → X) → ℝ) :=
  measurable_linStat (measurable_const.indicator hA)

/-! ### Functions of finite variance -/

namespace IsProjectionKernel

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

/-- `x ↦ f(x) |K(x, y)|²` integrated on the product: if `∫ K(x, x) h(x) < ∞` with `h ≥ 0`, then
`h(x) |K(x, y)|²` is integrable on `X × X`. -/
private theorem integrable_fst_mul_norm_sq [SFinite μ] (hK : IsProjectionKernel μ K) {h : X → ℝ}
    (hm : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x)
    (hi : Integrable (fun x ↦ (K x x).re * h x) μ) :
    Integrable (fun p : X × X ↦ h p.1 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  refine (integrable_prod_iff (hm.comp_fst.mul (hKm.norm.pow_const 2).aestronglyMeasurable)).2
    ⟨.of_forall fun x ↦ (hK.integrable_norm_sq_apply x).const_mul (h x), ?_⟩
  refine hi.congr (.of_forall fun x ↦ ?_)
  have hnn (y : X) : ‖h x * ‖K x y‖ ^ 2‖ = h x * ‖K x y‖ ^ 2 :=
    Real.norm_of_nonneg (mul_nonneg (h0 _) (sq_nonneg _))
  change (K x x).re * h x = ∫ y, ‖h x * ‖K x y‖ ^ 2‖ ∂μ
  simp only [hnn]
  rw [integral_const_mul, hK.integral_norm_sq, mul_comm]

private theorem integrable_snd_mul_norm_sq [SFinite μ] (hK : IsProjectionKernel μ K) {h : X → ℝ}
    (hm : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x)
    (hi : Integrable (fun x ↦ (K x x).re * h x) μ) :
    Integrable (fun p : X × X ↦ h p.2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
  refine (hK.integrable_fst_mul_norm_sq hm h0 hi).swap.congr (.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, hK.norm_apply_comm]

/-- For a projection kernel (of any trace), `∫ K(x, x) |f(x)|² < ∞` implies
`∬ |f(x) - f(y)|² |K(x, y)|² < ∞`. -/
theorem integrable_norm_sub_sq [SFinite μ] (hK : IsProjectionKernel μ K)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x ↦ (K x x).re * ‖f x‖ ^ 2) μ) :
    Integrable (fun p : X × X ↦ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  have h1 := hK.integrable_fst_mul_norm_sq (hf.norm.pow 2) (fun _ ↦ sq_nonneg _) hi
  have h2 := hK.integrable_snd_mul_norm_sq (hf.norm.pow 2) (fun _ ↦ sq_nonneg _) hi
  refine ((h1.add h2).const_mul 2).mono' (((hf.comp_fst.sub hf.comp_snd).norm.pow 2).mul
    (hKm.norm.pow_const 2).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h : ‖f p.1 - f p.2‖ ^ 2 ≤ 2 * (‖f p.1‖ ^ 2 + ‖f p.2‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
  calc ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2
      ≤ 2 * (‖f p.1‖ ^ 2 + ‖f p.2‖ ^ 2) * ‖K p.1 p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 2 * (‖f p.1‖ ^ 2 * ‖K p.1 p.2‖ ^ 2 + ‖f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2) := by ring

/-- If `∬ |f(x) - f(y)|² |K(x, y)|² < ∞`, then `∫ |f(x)|² |K(x, y)|² dμ(x) < ∞` for almost every
`y`. -/
private theorem ae_integrable_norm_sq_mul_norm_sq [SFinite μ] (hK : IsProjectionKernel μ K)
    (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun p : X × X ↦ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ)) :
    ∀ᵐ y ∂μ, Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖K x y‖ ^ 2) μ := by
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  filter_upwards [hi.prod_left_ae] with y hy
  have hKy : AEStronglyMeasurable (fun x ↦ ‖K x y‖ ^ 2) μ :=
    ((hKm.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable
  have h0 : Integrable (fun x ↦ ‖K x y‖ ^ 2) μ :=
    (hK.memLp_left y).integrable_norm_pow two_ne_zero
  refine ((hy.add (h0.const_mul (‖f y‖ ^ 2))).const_mul 2).mono' ((hf.norm.pow 2).mul hKy)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖f x‖ ≤ ‖f x - f y‖ + ‖f y‖ := by
    simpa using norm_add_le (f x - f y) (f y)
  have h2 : ‖f x‖ ^ 2 ≤ 2 * (‖f x - f y‖ ^ 2 + ‖f y‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans add_sq_le
  calc ‖f x‖ ^ 2 * ‖K x y‖ ^ 2
      ≤ 2 * (‖f x - f y‖ ^ 2 + ‖f y‖ ^ 2) * ‖K x y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = 2 * (‖f x - f y‖ ^ 2 * ‖K x y‖ ^ 2 + ‖f y‖ ^ 2 * ‖K x y‖ ^ 2) := by ring

/-- A subspace of coefficient vectors which contains `(conj φᵢ(y))ᵢ` for almost every `y`, where
the `φᵢ` are orthonormal in `L²`, is the whole space. -/
private theorem eq_top_of_ae_star_mem {ι : Type*} [Finite ι] [DecidableEq ι] {φ : ι → X → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    (W : Submodule ℂ (ι → ℂ)) (hW : ∀ᵐ y ∂μ, (fun i ↦ star (φ i y)) ∈ W) : W = ⊤ := by
  have := Fintype.ofFinite ι
  by_contra hne
  obtain ⟨ψ, hψ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set c : ι → ℂ := fun i ↦ ψ (Pi.single i 1) with hc
  have hψc (w : ι → ℂ) : ψ w = ∑ i, w i * c i := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul, hc]
  have h0 : ∀ᵐ y ∂μ, ∑ i, φ i y * star (c i) = 0 := by
    filter_upwards [hW] with y hy
    have h : ψ (fun i ↦ star (φ i y)) = 0 := hker hy
    have h' := congrArg star h
    rw [hψc, star_sum, star_zero] at h'
    simpa only [star_mul', star_star] using h'
  refine hψ (LinearMap.ext fun w ↦ ?_)
  have hcj (j : ι) : star (c j) = 0 := by
    have hint (i : ι) : Integrable (fun x ↦ star (c i) * (φ i x * star (φ j x))) μ :=
      ((hφ i).integrable_mul (hφ j).star).const_mul _
    have h : ∫ x, ∑ i, star (c i) * (φ i x * star (φ j x)) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      calc ∑ i, star (c i) * (φ i x * star (φ j x))
          = (∑ i, φ i x * star (c i)) * star (φ j x) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hx, zero_mul]
    rw [integral_finsetSum _ fun i _ ↦ hint i] at h
    simpa only [integral_const_mul, ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h
  rw [hψc, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [star_eq_zero.1 (hcj i), mul_zero]

/-- For a projection kernel of finite trace, `∬ |f(x) - f(y)|² |K(x, y)|² < ∞` implies
`∫ K(x, x) |f(x)|² < ∞`. -/
theorem integrable_re_apply_self_mul_norm_sq [SFinite μ] (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun p : X × X ↦ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ)) :
    Integrable (fun x ↦ (K x x).re * ‖f x‖ ^ 2) μ := by
  obtain ⟨φ, hm, hφ, ho, hKφ⟩ := hK.exists_finiteRankKernel hn
  have hg : AEStronglyMeasurable (fun x ↦ (‖f x‖ : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.norm
  have hgm (w : Fin n → ℂ) :
      AEStronglyMeasurable (fun x ↦ (‖f x‖ : ℂ) * ∑ i, φ i x * w i) μ :=
    hg.mul (Finset.measurable_fun_sum _ fun i _ ↦ (hm i).mul_const _).aestronglyMeasurable
  -- The vectors `w` for which `|f|` times the function `∑ wᵢ φᵢ` is square integrable.
  let W : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {w | MemLp (fun x ↦ (‖f x‖ : ℂ) * ∑ i, φ i x * w i) 2 μ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦
        (MemLp.add ha hb).ae_eq <| .of_forall fun x ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      smul_mem' := fun c a ha ↦
        (MemLp.const_mul ha c).ae_eq <| .of_forall fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum] }
  -- `W` contains the coefficients of `K(·, y)` for almost every `y`.
  have hW : ∀ᵐ y ∂μ, (fun i ↦ star (φ i y)) ∈ W := by
    filter_upwards [hK.ae_integrable_norm_sq_mul_norm_sq hf hi] with y h
    refine (memLp_two_iff_integrable_sq_norm (hgm _)).2 (h.congr (.of_forall fun x ↦ ?_))
    simp only [hKφ, finiteRankKernel_def, norm_mul, Complex.norm_real, norm_norm, mul_pow]
  -- Hence `W` is everything, by orthonormality.
  have htop (w : Fin n → ℂ) : w ∈ W := by
    rw [eq_top_of_ae_star_mem hφ ho W hW]
    exact Submodule.mem_top
  have hφi (i : Fin n) : Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖φ i x‖ ^ 2) μ := by
    have h : MemLp (fun x ↦ (‖f x‖ : ℂ) * φ i x) 2 μ :=
      (htop (Pi.single i 1)).ae_eq <| .of_forall fun x ↦ by
        simp [Pi.single_apply]
    refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).congr
      (.of_forall fun x ↦ ?_)
    simp only [norm_mul, Complex.norm_real, norm_norm, mul_pow]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hφi i).congr (.of_forall fun x ↦ ?_)
  have h : (K x x).re = ∑ i, ‖φ i x‖ ^ 2 := by
    rw [hKφ, ← RCLike.re_to_complex, re_finiteRankKernel_self]
  -- Evaluate at `x` the two functions compared by `Integrable.congr`.
  change ∑ i, ‖f x‖ ^ 2 * ‖φ i x‖ ^ 2 = (K x x).re * ‖f x‖ ^ 2
  rw [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- For a projection kernel of finite trace, `∬ |f(x) - f(y)|² |K(x, y)|²` is finite if and only
if `∫ K(x, x) |f(x)|²` is finite. -/
theorem integrable_norm_sub_sq_iff [SFinite μ] (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    (hf : AEStronglyMeasurable f μ) :
    Integrable (fun p : X × X ↦ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) ↔
      Integrable (fun x ↦ (K x x).re * ‖f x‖ ^ 2) μ :=
  ⟨hK.integrable_re_apply_self_mul_norm_sq hn hf, hK.integrable_norm_sub_sq hf⟩

/-- The symmetrization of the covariance: for a projection kernel (of any trace) and real functions
`f, g` with `∫ K(x, x) f² < ∞`, `∫ K(x, x) g² < ∞`,
`½ ∬ (f(x) - f(y)) (g(x) - g(y)) |K(x, y)|² = ∫ K(x, x) f g - ∬ f(x) g(y) |K(x, y)|²`. -/
theorem half_integral_sub_mul_sub [SFinite μ] (hK : IsProjectionKernel μ K) {f g : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (K x x).re * g x ^ 2) μ) :
    1 / 2 * ∫ p : X × X, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ =
      ∫ x, (K x x).re * (f x * g x) ∂μ - ∫ x, ∫ y, f x * g y * ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  set ν := μ.prod μ with hν
  have hf1 := hK.integrable_fst_mul_norm_sq (hf.pow 2) (fun x ↦ sq_nonneg _) hf2
  have hf1' := hK.integrable_snd_mul_norm_sq (hf.pow 2) (fun x ↦ sq_nonneg _) hf2
  have hg1 := hK.integrable_fst_mul_norm_sq (hg.pow 2) (fun x ↦ sq_nonneg _) hg2
  have hg1' := hK.integrable_snd_mul_norm_sq (hg.pow 2) (fun x ↦ sq_nonneg _) hg2
  -- Every product `u v |K|²` with `u ∈ {f(x), f(y)}`, `v ∈ {g(x), g(y)}` is integrable.
  have hint {u v : X × X → ℝ} (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
      (hu2 : Integrable (fun p ↦ u p ^ 2 * ‖K p.1 p.2‖ ^ 2) ν)
      (hv2 : Integrable (fun p ↦ v p ^ 2 * ‖K p.1 p.2‖ ^ 2) ν) :
      Integrable (fun p ↦ u p * v p * ‖K p.1 p.2‖ ^ 2) ν := by
    refine (hu2.add hv2).mono' ((hu.mul hv).mul (hKm.norm.pow_const 2).aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖K p.1 p.2‖), Pi.add_apply,
      ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_le]
    constructor <;>
      linarith [sq_nonneg (u p - v p), sq_nonneg (u p + v p), sq_nonneg (u p), sq_nonneg (v p)]
  have h11 := hint hf.comp_fst hg.comp_fst hf1 hg1
  have h12 := hint hf.comp_fst hg.comp_snd hf1 hg1'
  have h21 := hint hf.comp_snd hg.comp_fst hf1' hg1
  have h22 := hint hf.comp_snd hg.comp_snd hf1' hg1'
  have hswap : ∫ p, f p.2 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    rw [hν, ← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, hK.norm_apply_comm]
  have hswap' : ∫ p, f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    rw [hν, ← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, hK.norm_apply_comm]
  have hdiag : ∫ p, f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ x, (K x x).re * (f x * g x) ∂μ := by
    rw [integral_prod _ h11]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    rw [integral_const_mul, hK.integral_norm_sq, mul_comm]
  have hexp : ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν - ∫ p, f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν -
        ∫ p, f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν + ∫ p, f p.2 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    have h1 : Integrable (fun p ↦ f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 -
        f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2) ν := h11.sub h12
    have h2 : Integrable (fun p ↦ f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 -
        f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 - f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2) ν := h1.sub h21
    rw [← integral_sub h11 h12, ← integral_sub h1 h21, ← integral_add h2 h22]
    exact integral_congr_ae (.of_forall fun p ↦ by ring)
  rw [hexp, hswap, hswap', hdiag, integral_prod _ h12]
  ring

end IsProjectionKernel

/-! ### The mean -/

variable [SigmaFinite μ]

/-- `𝔼 ∑ f(xⱼ) = ∫ K(x, x) f(x) dμ(x)` for a measurable `f ≥ 0`. -/
theorem lintegral_linStat_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, linStat f x ∂dppMeasure μ K n = ∫⁻ x, ENNReal.ofReal (K x x).re * f x ∂μ := by
  have hsum (x : Fin n → X) : linStat f x = ∑ a : Fin 1 ↪ Fin n, f ((x ∘ a) 0) :=
    (Fintype.sum_equiv Equiv.embeddingUnique _ _ fun _ ↦ rfl).symm
  simp_rw [hsum]
  rw [lintegral_sum_embedding_dppMeasure hK hn (f := fun y ↦ f (y 0))
    (hf.comp (measurable_pi_apply 0)),
    ← (measurePreserving_funUnique μ (Fin 1)).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Matrix.det_fin_one, mul_comm]
  rfl

/-- `∑ f(xⱼ)` is integrable and `𝔼 ∑ f(xⱼ) = ∫ K(x, x) f(x) dμ(x)` if `K(x, x) f(x)` is
integrable. -/
theorem integral_linStat_dppMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X → G}
    (hf : Integrable (fun x ↦ (K x x).re • f x) μ) :
    Integrable (linStat f) (dppMeasure μ K n) ∧
      ∫ x, linStat f x ∂dppMeasure μ K n = ∫ x, (K x x).re • f x ∂μ := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact ⟨integrable_finsetSum _ fun i _ ↦ integrable_apply_determinantalEnsemble hφ ho hf i,
    integral_sum_apply_determinantalEnsemble hφ ho hf⟩

/-! ### Covariance and variance -/

/-- A linear statistic of a real function with `∫ K(x, x) f² < ∞` is square integrable. -/
theorem memLp_linStat_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ) :
    MemLp (linStat f) 2 (dppMeasure μ K n) := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact memLp_sum_apply_determinantalEnsemble hφ ho hf hf2

/-- `Cov(∑ f(xⱼ), ∑ g(xⱼ)) = ½ ∬ (f(x) - f(y)) (g(x) - g(y)) |K(x, y)|² dμ dμ`. -/
theorem covariance_linStat_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (K x x).re * g x ^ 2) μ) :
    cov[linStat f, linStat g; dppMeasure μ K n] =
      1 / 2 * ∫ p : X × X, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
  rw [hK.half_integral_sub_mul_sub hf hg hf2 hg2]
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact covariance_sum_apply_determinantalEnsemble hφ ho hf hg hf2 hg2

/-- `Var(∑ f(xⱼ)) = ½ ∬ (f(x) - f(y))² |K(x, y)|² dμ dμ` for every real, a.e. strongly
measurable `f` for which the right-hand side is finite; then `∑ f(xⱼ)` is square integrable. -/
theorem variance_linStat_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun p : X × X ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ)) :
    MemLp (linStat f) 2 (dppMeasure μ K n) ∧
      variance (linStat f) (dppMeasure μ K n) =
        1 / 2 * ∫ p : X × X, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
  have hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ := by
    have h := hK.integrable_re_apply_self_mul_norm_sq hn hf
      (by simpa only [Real.norm_eq_abs, sq_abs] using hi)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hm := memLp_linStat_dppMeasure hK hn hf hf2
  refine ⟨hm, ?_⟩
  rw [← covariance_self hm.aemeasurable, covariance_linStat_dppMeasure hK hn hf hf hf2 hf2]
  simp only [sq]

/-- The variance of a complex linear statistic:
`𝔼 |∑ f(xⱼ) - 𝔼 ∑ f(xⱼ)|² = ½ ∬ |f(x) - f(y)|² |K(x, y)|² dμ dμ` for every a.e. strongly
measurable `f` for which the right-hand side is finite; then `∑ f(xⱼ)` is square integrable. -/
theorem integral_norm_sq_linStat_sub_dppMeasure (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun p : X × X ↦ ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ)) :
    MemLp (linStat f) 2 (dppMeasure μ K n) ∧
      ∫ x, ‖linStat f x - ∫ y, linStat f y ∂dppMeasure μ K n‖ ^ 2 ∂dppMeasure μ K n =
        1 / 2 * ∫ p : X × X, ‖f p.1 - f p.2‖ ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
  have := isProbabilityMeasure_dppMeasure hK hn
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  set u : X → ℝ := fun x ↦ (f x).re with hu
  set v : X → ℝ := fun x ↦ (f x).im with hv
  have hum : AEStronglyMeasurable u μ := Complex.continuous_re.comp_aestronglyMeasurable hf
  have hvm : AEStronglyMeasurable v μ := Complex.continuous_im.comp_aestronglyMeasurable hf
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  -- The integrals for the real and imaginary parts are finite.
  have hpart {w : X → ℝ} (hw : AEStronglyMeasurable w μ)
      (hle : ∀ x y, (w x - w y) ^ 2 ≤ ‖f x - f y‖ ^ 2) :
      Integrable (fun p : X × X ↦ (w p.1 - w p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine hi.mono' (((hw.comp_fst.sub hw.comp_snd).pow 2).mul
      (hKm.norm.pow_const 2).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hle _ _) (sq_nonneg _)
  have hiu := hpart hum fun x y ↦ by
    rw [hsq (f x - f y), Complex.sub_re]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hiv := hpart hvm fun x y ↦ by
    rw [hsq (f x - f y), Complex.sub_im]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hmu, hVu⟩ := variance_linStat_dppMeasure hK hn hum hiu
  obtain ⟨hmv, hVv⟩ := variance_linStat_dppMeasure hK hn hvm hiv
  have hre (x : Fin n → X) : (linStat f x).re = linStat u x := Complex.re_sum _ _
  have him (x : Fin n → X) : (linStat f x).im = linStat v x := Complex.im_sum _ _
  have hm : MemLp (linStat f) 2 (dppMeasure μ K n) := by
    refine memLp_re_im_iff.1 ⟨?_, ?_⟩
    · simpa only [RCLike.re_to_complex, hre] using hmu
    · simpa only [RCLike.im_to_complex, him] using hmv
  refine ⟨hm, ?_⟩
  have hi1 := hm.integrable one_le_two
  have hEre : (∫ y, linStat f y ∂dppMeasure μ K n).re = ∫ y, linStat u y ∂dppMeasure μ K n := by
    rw [← RCLike.re_to_complex, ← integral_re hi1]
    simp only [RCLike.re_to_complex, hre]
  have hEim : (∫ y, linStat f y ∂dppMeasure μ K n).im = ∫ y, linStat v y ∂dppMeasure μ K n := by
    rw [← RCLike.im_to_complex, ← integral_im hi1]
    simp only [RCLike.im_to_complex, him]
  have hu2 := (hmu.sub (memLp_const (∫ y, linStat u y ∂dppMeasure μ K n))).integrable_sq
  have hv2 := (hmv.sub (memLp_const (∫ y, linStat v y ∂dppMeasure μ K n))).integrable_sq
  simp only [Pi.sub_apply] at hu2 hv2
  simp only [hsq (_ - ∫ y, linStat f y ∂dppMeasure μ K n), Complex.sub_re, Complex.sub_im, hre,
    him, hEre, hEim]
  rw [integral_add hu2 hv2, ← variance_eq_integral hmu.aemeasurable,
    ← variance_eq_integral hmv.aemeasurable, hVu, hVv, ← mul_add, ← integral_add hiu hiv]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [hsq (f p.1 - f p.2), Complex.sub_re, Complex.sub_im, hu, hv, add_mul]

/-! ### The number of points in a set -/

omit [SigmaFinite μ] in
private theorem integrable_re_apply_self_mul_indicator_sq (hn : HasTrace μ K n) {A : Set X}
    (hA : MeasurableSet A) :
    Integrable (fun x ↦ (K x x).re * A.indicator (fun _ ↦ (1 : ℝ)) x ^ 2) μ := by
  have hd : Integrable (fun x ↦ (K x x).re) μ := hn.1.re
  refine (hd.indicator hA).congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- `𝔼 N(A) = ∫_A K(x, x) dμ(x)`. -/
theorem integral_countIn_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A : Set X} (hA : MeasurableSet A) :
    ∫ x, countIn A x ∂dppMeasure μ K n = ∫ x in A, (K x x).re ∂μ := by
  have hd : Integrable (fun x ↦ (K x x).re) μ := hn.1.re
  have h : (fun x ↦ (K x x).re • A.indicator (fun _ ↦ (1 : ℝ)) x) =
      A.indicator fun x ↦ (K x x).re := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← integral_indicator hA, ← h]
  exact (integral_linStat_dppMeasure hK hn (h ▸ hd.indicator hA)).2

/-- `Cov(N(A), N(B)) = -∫_{A × B} |K|²` for disjoint sets `A`, `B`: the number of points in
disjoint sets are negatively correlated. -/
theorem covariance_countIn_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    cov[countIn A, countIn B; dppMeasure μ K n] =
      -∫ p in A ×ˢ B, ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
  have hm {C : Set X} (hC : MeasurableSet C) :
      AEStronglyMeasurable (C.indicator fun _ ↦ (1 : ℝ)) μ :=
    (measurable_const.indicator hC).aestronglyMeasurable
  have h := covariance_linStat_dppMeasure hK hn (hm hA) (hm hB)
    (integrable_re_apply_self_mul_indicator_sq hn hA)
    (integrable_re_apply_self_mul_indicator_sq hn hB)
  refine h.trans ?_
  have hi := hK.integrable_norm_sq hn
  have hpt (p : X × X) :
      (A.indicator (fun _ ↦ (1 : ℝ)) p.1 - A.indicator (fun _ ↦ 1) p.2) *
          (B.indicator (fun _ ↦ 1) p.1 - B.indicator (fun _ ↦ 1) p.2) * ‖K p.1 p.2‖ ^ 2 =
        -((A ×ˢ B).indicator (fun p ↦ ‖K p.1 p.2‖ ^ 2) p +
          (B ×ˢ A).indicator (fun p ↦ ‖K p.1 p.2‖ ^ 2) p) := by
    have hAB {x : X} (hx : x ∈ A) : x ∉ B := Set.disjoint_left.1 hd hx
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> by_cases h3 : p.1 ∈ B <;>
      by_cases h4 : p.2 ∈ B <;>
      first
        | exact absurd h3 (hAB h1)
        | exact absurd h4 (hAB h2)
        | simp [h1, h2, h3, h4]
  have hswap : ∫ p in B ×ˢ A, ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ =
      ∫ p in A ×ˢ B, ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
    rw [← integral_indicator (hB.prod hA), ← integral_indicator (hA.prod hB),
      ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [h1, h2, hK.norm_apply_comm]
  simp_rw [hpt]
  rw [integral_neg, integral_add (hi.indicator (hA.prod hB)) (hi.indicator (hB.prod hA)),
    integral_indicator (hA.prod hB), integral_indicator (hB.prod hA), hswap]
  ring

/-- `Var N(A) = ∫_{A × Aᶜ} |K|²`. -/
theorem variance_countIn_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A : Set X} (hA : MeasurableSet A) :
    variance (countIn A) (dppMeasure μ K n) =
      ∫ p in A ×ˢ Aᶜ, ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
  set χ : X → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hχ
  have hm : AEStronglyMeasurable χ μ := (measurable_const.indicator hA).aestronglyMeasurable
  have h2 := integrable_re_apply_self_mul_indicator_sq hn hA
  have h := covariance_linStat_dppMeasure hK hn hm hm h2 h2
  rw [← covariance_self (measurable_countIn hA).aemeasurable]
  refine h.trans ?_
  have hi := hK.integrable_norm_sq hn
  have hpt (p : X × X) : (χ p.1 - χ p.2) * (χ p.1 - χ p.2) * ‖K p.1 p.2‖ ^ 2 =
      (A ×ˢ Aᶜ).indicator (fun p ↦ ‖K p.1 p.2‖ ^ 2) p +
        (Aᶜ ×ˢ A).indicator (fun p ↦ ‖K p.1 p.2‖ ^ 2) p := by
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [hχ, h1, h2]
  have hswap : ∫ p in Aᶜ ×ˢ A, ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ =
      ∫ p in A ×ˢ Aᶜ, ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
    rw [← integral_indicator (hA.compl.prod hA), ← integral_indicator (hA.prod hA.compl),
      ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2, hK.norm_apply_comm]
  simp_rw [hpt]
  rw [integral_add (hi.indicator (hA.prod hA.compl)) (hi.indicator (hA.compl.prod hA)),
    integral_indicator (hA.prod hA.compl), integral_indicator (hA.compl.prod hA), hswap]
  ring

end AnalysisToolkit
