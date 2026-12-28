/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Kernels.FiniteDimensional

/-!
# The off-diagonal decay of a reproducing kernel as a trace

For a finite-dimensional `V ⊆ L²(ν)` with reproducing kernel `K` and a bounded real function `f`,
`∬ (f x - f y)² ‖K x y‖²` is twice the trace of `T_{f²} - T_f²`, where `T_f` is the Toeplitz
operator of `V` with symbol `f`.

## Main results

* `AnalysisToolkit.IsReproducingKernel.integrable_sub_sq_mul_sq`: integrability.
* `AnalysisToolkit.IsReproducingKernel.integral_sub_sq_mul_sq`: the identity in an orthonormal
  basis.
* `AnalysisToolkit.IsReproducingKernel.integral_sub_sq_mul_sq_le`: if multiplication by `f` maps
  `W ≤ V` into `V` and `|f| ≤ B`, the double integral is at most `2 B² (dim V - dim W)`.

**Provenance.** `Hilbert/OffDiagonal.lean` of MR4348905 (copied there from MR3805019; same author,
Apache-2.0); scalars of `V` changed from `ℝ` to `RCLike 𝕜`.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

public section

namespace AnalysisToolkit

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {V W : Submodule 𝕜 (X → 𝕜)}
  {ν : Measure X} {K : X → X → 𝕜}

/-- A bounded real function times a product of two functions of `V` is integrable. -/
private theorem integrable_symbol (hV : IsL2Subspace V ν) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) {g h : X → 𝕜} (hg : g ∈ V)
    (hh : h ∈ V) : Integrable (fun x ↦ (f x : 𝕜) * (g x * conj (h x))) ν :=
  (hV.integrable_mul_conj hg hh).bdd_mul (c := B)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable hf)
    (hB.mono fun x hx ↦ by rwa [RCLike.norm_ofReal])

/-- If `|f| ≤ B` almost everywhere, then `|f²| ≤ B²` almost everywhere. -/
private lemma ae_abs_sq_le {f : X → ℝ} {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    ∀ᵐ x ∂ν, |f x ^ 2| ≤ B ^ 2 := by
  filter_upwards [hB] with x hx
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- The matrix of a real symbol is hermitian: the product of two opposite entries is the square
of the modulus. -/
private lemma integral_symbol_mul_swap (f : X → ℝ) (g h : X → 𝕜) :
    (∫ x, (f x : 𝕜) * (g x * conj (h x)) ∂ν) * (∫ x, (f x : 𝕜) * (h x * conj (g x)) ∂ν) =
      ((‖∫ x, (f x : 𝕜) * (g x * conj (h x)) ∂ν‖ ^ 2 : ℝ) : 𝕜) := by
  have : (∫ x, (f x : 𝕜) * (h x * conj (g x)) ∂ν) =
      conj (∫ x, (f x : 𝕜) * (g x * conj (h x)) ∂ν) := by
    simp only [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [map_mul, RCLike.conj_ofReal, RCLike.conj_conj]
    ring
  rw [this, RCLike.mul_conj, RCLike.ofReal_pow]

/-- The diagonal entries of the matrix of the symbol `f²`. -/
private lemma ofReal_integral_sq_mul_norm_sq (f : X → ℝ) (g : X → 𝕜) :
    ((∫ x, f x ^ 2 * ‖g x‖ ^ 2 ∂ν : ℝ) : 𝕜) =
      ∫ x, ((f x ^ 2 : ℝ) : 𝕜) * (g x * conj (g x)) ∂ν := by
  rw [← integral_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.mul_conj, RCLike.ofReal_mul, RCLike.ofReal_pow]

/-- The inner integral of `(f x - f y)² ‖K x y‖²`, in an orthonormal basis. -/
private theorem inner_integral (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → X → 𝕜} (he : IsL2ONB V ν e) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) (x : X) :
    Integrable (fun y ↦ (f x - f y) ^ 2 * ‖K x y‖ ^ 2) ν ∧
      ((∫ y, (f x - f y) ^ 2 * ‖K x y‖ ^ 2 ∂ν : ℝ) : 𝕜) = ∑ i, ∑ j,
        (((f x ^ 2 : ℝ) : 𝕜) * (e i x * conj (e j x)) * (if j = i then 1 else 0)
          - 2 * ((f x : 𝕜) * (e i x * conj (e j x))) *
              (∫ y, (f y : 𝕜) * (e j y * conj (e i y)) ∂ν)
          + e i x * conj (e j x) * ∫ y, ((f y ^ 2 : ℝ) : 𝕜) * (e j y * conj (e i y)) ∂ν) := by
  have h0 : ∀ i j, Integrable (fun y ↦ e j y * conj (e i y)) ν :=
    fun i j ↦ hV.integrable_mul_conj (he.mem j) (he.mem i)
  have h1 : ∀ i j, Integrable (fun y ↦ (f y : 𝕜) * (e j y * conj (e i y))) ν :=
    fun i j ↦ integrable_symbol hV hf hB (he.mem j) (he.mem i)
  have h2 : ∀ i j, Integrable (fun y ↦ ((f y ^ 2 : ℝ) : 𝕜) * (e j y * conj (e i y))) ν :=
    fun i j ↦ integrable_symbol hV (hf.pow 2) (ae_abs_sq_le hB) (he.mem j) (he.mem i)
  have hexp : (fun y ↦ (((f x - f y) ^ 2 * ‖K x y‖ ^ 2 : ℝ) : 𝕜)) = fun y ↦ ∑ i, ∑ j,
      (((f x ^ 2 : ℝ) : 𝕜) * (e i x * conj (e j x)) * (e j y * conj (e i y))
        - 2 * ((f x : 𝕜) * (e i x * conj (e j x))) * ((f y : 𝕜) * (e j y * conj (e i y)))
        + e i x * conj (e j x) * (((f y ^ 2 : ℝ) : 𝕜) * (e j y * conj (e i y)))) := by
    funext y
    rw [RCLike.ofReal_mul, RCLike.ofReal_pow (‖K x y‖), ← RCLike.mul_conj, hK.eq_sum he, map_sum,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, RCLike.conj_conj, map_sub, map_pow]
    ring
  have hterm : ∀ i j, Integrable (fun y ↦
      ((f x ^ 2 : ℝ) : 𝕜) * (e i x * conj (e j x)) * (e j y * conj (e i y))
        - 2 * ((f x : 𝕜) * (e i x * conj (e j x))) * ((f y : 𝕜) * (e j y * conj (e i y)))
        + e i x * conj (e j x) * (((f y ^ 2 : ℝ) : 𝕜) * (e j y * conj (e i y)))) ν := fun i j ↦
    (((h0 i j).const_mul _).sub ((h1 i j).const_mul _)).add ((h2 i j).const_mul _)
  have hsum : Integrable (fun y ↦ (((f x - f y) ^ 2 * ‖K x y‖ ^ 2 : ℝ) : 𝕜)) ν := by
    rw [hexp]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j
  refine ⟨by simpa only [RCLike.ofReal_re] using hsum.re, ?_⟩
  rw [← integral_ofReal, hexp,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    he.integral_mul_conj]
  · exact (h0 i j).const_mul _
  · exact (h1 i j).const_mul _
  · exact ((h0 i j).const_mul _).sub ((h1 i j).const_mul _)
  · exact (h2 i j).const_mul _

namespace IsReproducingKernel

/-- `(f x - f y)² ‖K x y‖²` is integrable in `y`, and its integral is integrable in `x`, when `f`
is bounded and a.e. strongly measurable. -/
theorem integrable_sub_sq_mul_sq (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K)
    {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    (∀ x, Integrable (fun y ↦ (f x - f y) ^ 2 * ‖K x y‖ ^ 2) ν) ∧
      Integrable (fun x ↦ ∫ y, (f x - f y) ^ 2 * ‖K x y‖ ^ 2 ∂ν) ν := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  refine ⟨fun x ↦ (inner_integral hV hK he hf hB x).1, ?_⟩
  have h : Integrable (fun x ↦ ((∫ y, (f x - f y) ^ 2 * ‖K x y‖ ^ 2 ∂ν : ℝ) : 𝕜)) ν := by
    simp only [fun x ↦ (inner_integral hV hK he hf hB x).2]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    refine (Integrable.sub ?_ ?_).add ?_
    · exact (integrable_symbol hV (hf.pow 2) (ae_abs_sq_le hB) (he.mem i) (he.mem j)).mul_const _
        |>.congr (ae_of_all _ fun x ↦ rfl)
    · exact ((integrable_symbol hV hf hB (he.mem i) (he.mem j)).const_mul 2).mul_const _
    · exact (hV.integrable_mul_conj (he.mem i) (he.mem j)).mul_const _
  simpa only [RCLike.ofReal_re] using h.re

/-- **The trace identity**: `∬ (f x - f y)² ‖K x y‖² = 2 (∑ᵢ ‖f eᵢ‖² - ∑ᵢⱼ |⟨f eᵢ, eⱼ⟩|²)` for an
orthonormal basis `e` of `V` and a bounded, a.e. strongly measurable real function `f`. -/
theorem integral_sub_sq_mul_sq (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → X → 𝕜} (he : IsL2ONB V ν e) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    ∫ x, ∫ y, (f x - f y) ^ 2 * ‖K x y‖ ^ 2 ∂ν ∂ν =
      2 * (∑ i, ∫ x, f x ^ 2 * ‖e i x‖ ^ 2 ∂ν
        - ∑ i, ∑ j, ‖∫ x, (f x : 𝕜) * (e i x * conj (e j x)) ∂ν‖ ^ 2) := by
  set a : ι → ι → 𝕜 := fun i j ↦ ∫ y, (f y : 𝕜) * (e i y * conj (e j y)) ∂ν
  set b : ι → ι → 𝕜 := fun i j ↦ ∫ y, ((f y ^ 2 : ℝ) : 𝕜) * (e i y * conj (e j y)) ∂ν
  have h0 : ∀ i j, Integrable (fun y ↦ e i y * conj (e j y)) ν :=
    fun i j ↦ hV.integrable_mul_conj (he.mem i) (he.mem j)
  have h1 : ∀ i j, Integrable (fun y ↦ (f y : 𝕜) * (e i y * conj (e j y))) ν :=
    fun i j ↦ integrable_symbol hV hf hB (he.mem i) (he.mem j)
  have h2 : ∀ i j, Integrable (fun y ↦ ((f y ^ 2 : ℝ) : 𝕜) * (e i y * conj (e j y))) ν :=
    fun i j ↦ integrable_symbol hV (hf.pow 2) (ae_abs_sq_le hB) (he.mem i) (he.mem j)
  have hterm : ∀ i j, Integrable (fun x ↦
      ((f x ^ 2 : ℝ) : 𝕜) * (e i x * conj (e j x)) * (if j = i then 1 else 0)
        - 2 * ((f x : 𝕜) * (e i x * conj (e j x))) * a j i + e i x * conj (e j x) * b j i) ν :=
    fun i j ↦ ((((h2 i j).mul_const _).sub (((h1 i j).const_mul 2).mul_const _)).add
      ((h0 i j).mul_const _))
  have haa : ∀ i j, a i j * a j i = ((‖a i j‖ ^ 2 : ℝ) : 𝕜) :=
    fun i j ↦ integral_symbol_mul_swap f (e i) (e j)
  have hval : ∀ i j, ∫ x, (((f x ^ 2 : ℝ) : 𝕜) * (e i x * conj (e j x)) * (if j = i then 1 else 0)
        - 2 * ((f x : 𝕜) * (e i x * conj (e j x))) * a j i + e i x * conj (e j x) * b j i) ∂ν =
      (if j = i then 2 * b i i else 0) - 2 * ((‖a i j‖ ^ 2 : ℝ) : 𝕜) := by
    intro i j
    rw [integral_add, integral_sub, integral_mul_const, integral_mul_const, integral_mul_const,
      integral_const_mul, he.integral_mul_conj, ← haa]
    -- `a` and `b` are the local names of the matrices of `f` and `f ^ 2`.
    · change b i j * _ - 2 * a i j * a j i + _ * b j i = _
      by_cases h : j = i
      · subst h
        simp only [ite_eq_left]
        ring
      · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
        ring
    · exact (h2 i j).mul_const _
    · exact ((h1 i j).const_mul 2).mul_const _
    · exact ((h2 i j).mul_const _).sub (((h1 i j).const_mul 2).mul_const _)
    · exact (h0 i j).mul_const _
  have hbi : ∀ i, ((∫ x, f x ^ 2 * ‖e i x‖ ^ 2 ∂ν : ℝ) : 𝕜) = b i i :=
    fun i ↦ ofReal_integral_sq_mul_norm_sq f (e i)
  have key : ((∫ x, ∫ y, (f x - f y) ^ 2 * ‖K x y‖ ^ 2 ∂ν ∂ν : ℝ) : 𝕜) =
      ((2 * (∑ i, ∫ x, f x ^ 2 * ‖e i x‖ ^ 2 ∂ν - ∑ i, ∑ j, ‖a i j‖ ^ 2) : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    simp only [fun x ↦ (inner_integral hV hK he hf hB x).2]
    -- Write the integrand with the local names `a` and `b` of the matrices.
    change ∫ x, ∑ i, ∑ j, (((f x ^ 2 : ℝ) : 𝕜) * (e i x * conj (e j x)) * (if j = i then 1 else 0)
        - 2 * ((f x : 𝕜) * (e i x * conj (e j x))) * a j i + e i x * conj (e j x) * b j i) ∂ν = _
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j,
      RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_sum, RCLike.ofReal_sum, mul_sub,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hterm i j,
      Finset.sum_congr rfl fun j _ ↦ hval i j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      RCLike.ofReal_sum, Finset.mul_sum, hbi]
    simp [RCLike.ofReal_ofNat]
  exact_mod_cast key

/-- If multiplication by the a.e. strongly measurable real function `f` maps `W ≤ V` into `V` and
`|f| ≤ B`, then
`∬ (f x - f y)² ‖K x y‖² ≤ 2 B² (dim V - dim W)`. -/
theorem integral_sub_sq_mul_sq_le (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K)
    (hW : W ≤ V) {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B)
    (hfW : ∀ g ∈ W, (fun x ↦ (f x : 𝕜) * g x) ∈ V) :
    ∫ x, ∫ y, (f x - f y) ^ 2 * ‖K x y‖ ^ 2 ∂ν ∂ν ≤
      2 * B ^ 2 * (Module.finrank 𝕜 V - Module.finrank 𝕜 W) := by
  have := hV.finiteDimensional
  obtain ⟨e, he, heW⟩ := hV.exists_isL2ONB_sum hW
  have hle : Module.finrank 𝕜 W ≤ Module.finrank 𝕜 V := Submodule.finrank_mono hW
  have hnorm : ∀ g ∈ V, ∫ x, ‖g x‖ ^ 2 ∂ν = ∑ j, ‖∫ x, g x * conj (e j x) ∂ν‖ ^ 2 :=
    fun g hg ↦ he.integral_norm_sq hV hg
  have hsq : ∀ i, ∫ x, f x ^ 2 * ‖e i x‖ ^ 2 ∂ν = ∫ x, ‖(f x : 𝕜) * e i x‖ ^ 2 ∂ν := fun i ↦ by
    simp only [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  have hin : ∀ i, ∫ x, f x ^ 2 * ‖e (Sum.inl i) x‖ ^ 2 ∂ν -
      ∑ j, ‖∫ x, (f x : 𝕜) * (e (Sum.inl i) x * conj (e j x)) ∂ν‖ ^ 2 = 0 := fun i ↦ by
    have h := hnorm _ (hfW _ (heW.mem i))
    simp only [Function.comp_apply, mul_assoc] at h
    rw [hsq, h, sub_self]
  have hout : ∀ i, ∫ x, f x ^ 2 * ‖e (Sum.inr i) x‖ ^ 2 ∂ν -
      ∑ j, ‖∫ x, (f x : 𝕜) * (e (Sum.inr i) x * conj (e j x)) ∂ν‖ ^ 2 ≤ B ^ 2 := fun i ↦ by
    refine (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
    have hi : Integrable (fun x ↦ ‖e (Sum.inr i) x‖ ^ 2) ν :=
      (hV.memLp _ (he.mem _)).integrable_norm_pow two_ne_zero
    calc ∫ x, f x ^ 2 * ‖e (Sum.inr i) x‖ ^ 2 ∂ν ≤ ∫ x, B ^ 2 * ‖e (Sum.inr i) x‖ ^ 2 ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
            (hi.const_mul _) ?_
          filter_upwards [hB] with x hx
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = B ^ 2 := by rw [integral_const_mul, he.integral_norm_sq_eq_one, mul_one]
  rw [hK.integral_sub_sq_mul_sq hV he hf hB, ← Finset.sum_sub_distrib, Fintype.sum_sum_type]
  simp only [hin, Finset.sum_const_zero, zero_add]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hout i) zero_le_two).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hle]
  ring

end IsReproducingKernel

end AnalysisToolkit
