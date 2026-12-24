/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Frames and Riesz sequences in an inner product space

Scalars are `𝕜` with `RCLike 𝕜`; the inner product is conjugate linear in the first variable, so the
coefficients of `v` in the family `x` are `inner 𝕜 (x i) v`.

## Main definitions

* `AnalysisToolkit.IsFrame 𝕜 x A B`: `A ‖v‖² ≤ ∑' i, ‖⟪xᵢ, v⟫‖² ≤ B ‖v‖²` with `0 < A`.
* `AnalysisToolkit.IsFrameOperator 𝕜 x T`: `T v = ∑' i, ⟪xᵢ, v⟫ xᵢ`. For a finite family `T` is
  `TauCeti.frameOperator 𝕜 x` (`IsFrameOperator.coe_eq_frameOperator`).

## Main results

* `IsFrame.exists_isFrameOperator`: the frame operator of a frame of a Hilbert space exists and is
  bijective.
* `IsFrameOperator.exists_inner_dual_eq`, `IsFrame.norm_sq_dual_le`,
  `IsFrame.hasSum_inner_mul_inner`: the canonical dual frame `T yᵢ = xᵢ`.
* `IsFrame.hasSum_inner_dual_smul`, `IsFrame.hasSum_inner_smul_dual`: the reconstruction of a vector
  as a norm convergent series.
* `exists_dual_frame`: a dual frame of a finite family which satisfies the lower inequality.
* `sum_norm_inner_sq_le_iff`: the Bessel inequality and the upper inequality of the synthesis.
* `exists_dual_basis`, `sum_inner_smul_eq_starProjection`: the dual basis of a finite Riesz
  sequence.

**Provenance.** `SamplingPolynomials/Frames.lean` of MR3887776 (same author, Apache-2.0), with the
canonical dual frame of `Hilbert/Kernel.lean` of MR3805019 and MR4348905; scalars `ℂ` or `ℝ`
replaced by `RCLike 𝕜`. The transport plans of the source are not included.
-/

public section

open Set
open scoped ENNReal ComplexConjugate

namespace AnalysisToolkit

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ι : Type*}

variable (𝕜) in
/-- The family `x` is a frame with bounds `A` and `B`: `0 < A`, the series `∑ ‖⟪xᵢ, v⟫‖²`
converges and lies between `A ‖v‖²` and `B ‖v‖²` for every `v`. -/
structure IsFrame (x : ι → H) (A B : ℝ) : Prop where
  pos : 0 < A
  summable : ∀ v, Summable fun i ↦ ‖inner 𝕜 (x i) v‖ ^ 2
  le_tsum : ∀ v, A * ‖v‖ ^ 2 ≤ ∑' i, ‖inner 𝕜 (x i) v‖ ^ 2
  tsum_le : ∀ v, ∑' i, ‖inner 𝕜 (x i) v‖ ^ 2 ≤ B * ‖v‖ ^ 2

variable (𝕜) in
/-- `T` is the frame operator of `x`: `T v = ∑ ⟪xᵢ, v⟫ xᵢ`, as an unconditionally convergent
series. -/
@[expose] def IsFrameOperator (x : ι → H) (T : H →L[𝕜] H) : Prop :=
  ∀ v, HasSum (fun i ↦ inner 𝕜 (x i) v • x i) (T v)

/-- For a finite family the frame operator is `TauCeti.frameOperator`. -/
theorem IsFrameOperator.coe_eq_frameOperator [Fintype ι] {x : ι → H} {T : H →L[𝕜] H}
    (hT : IsFrameOperator 𝕜 x T) : (T : H →ₗ[𝕜] H) = TauCeti.frameOperator 𝕜 x := by
  refine LinearMap.ext fun v ↦ ?_
  rw [TauCeti.frameOperator_apply]
  exact (hT v).unique (hasSum_fintype _)

/-- `⟪v, T v⟫ = ∑ ‖⟪xᵢ, v⟫‖²` for the frame operator `T`. -/
theorem IsFrameOperator.hasSum_norm_sq {x : ι → H} {T : H →L[𝕜] H} (hT : IsFrameOperator 𝕜 x T)
    (v : H) : HasSum (fun i ↦ ((‖inner 𝕜 (x i) v‖ ^ 2 : ℝ) : 𝕜)) (inner 𝕜 v (T v)) := by
  have h := (hT v).mapL (innerSL 𝕜 v)
  simp only [innerSL_apply_apply, inner_smul_right] at h
  refine h.congr_fun fun i ↦ ?_
  rw [← inner_conj_symm v (x i), RCLike.mul_conj, RCLike.ofReal_pow]

/-- The frame operator is symmetric. -/
theorem IsFrameOperator.inner_map_left {x : ι → H} {T : H →L[𝕜] H} (hT : IsFrameOperator 𝕜 x T)
    (u v : H) : inner 𝕜 (T u) v = inner 𝕜 u (T v) := by
  have h1 := (hT u).mapL (innerSL 𝕜 v)
  have h2 := (hT v).mapL (innerSL 𝕜 u)
  simp only [innerSL_apply_apply, inner_smul_right] at h1 h2
  have h3 := h1.star
  simp only [star_mul', RCLike.star_def, inner_conj_symm] at h3
  exact h3.unique (by simpa only [mul_comm] using h2)

/-- The frame operator of a frame of a Hilbert space exists and is bijective. -/
theorem IsFrame.exists_isFrameOperator [CompleteSpace H] {x : ι → H} {A B : ℝ}
    (hx : IsFrame 𝕜 x A B) :
    ∃ T : H →L[𝕜] H, IsFrameOperator 𝕜 x T ∧ Function.Bijective T := by
  classical
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : ∀ v, Memℓp (fun i ↦ inner 𝕜 (x i) v) 2 := fun v ↦
    memℓp_gen (by simpa using hx.summable v)
  let L : H →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
    { toFun := fun v ↦ ⟨fun i ↦ inner 𝕜 (x i) v, hmem v⟩
      map_add' := fun u v ↦ by ext i; exact inner_add_right _ _ _
      map_smul' := fun c v ↦ by ext i; exact inner_smul_right _ _ _ }
  have hL : ∀ v, ‖L v‖ ^ 2 = ∑' i, ‖inner 𝕜 (x i) v‖ ^ 2 := fun v ↦ by
    have := lp.norm_rpow_eq_tsum h2 (L v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    exact this
  have hb : ∀ v, ‖L v‖ ≤ √(max B 0) * ‖v‖ := fun v ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hL, mul_pow, Real.sq_sqrt (le_max_right _ _)]
    exact (hx.tsum_le v).trans (by gcongr; exact le_max_left _ _)
  let U := L.mkContinuous _ hb
  let T : H →L[𝕜] H := U.adjoint ∘L U
  have hT : IsFrameOperator 𝕜 x T := fun v ↦ by
    have h1 : ∀ (i) (c : 𝕜), U.adjoint (lp.single 2 i c) = c • x i := fun i c ↦ by
      refine ext_inner_right 𝕜 fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, inner_smul_left,
        RCLike.inner_apply']
      rfl
    have := (lp.hasSum_single ENNReal.ofNat_ne_top (U v)).mapL U.adjoint
    simp only [h1] at this
    exact this
  have hlow : ∀ v, A * ‖v‖ ^ 2 ≤ ‖inner 𝕜 v (T v)‖ := fun v ↦ by
    have : inner 𝕜 v (T v) = ((‖U v‖ ^ 2 : ℝ) : 𝕜) := by
      rw [show T v = U.adjoint (U v) from rfl, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [this, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), show ‖U v‖ ^ 2 = _ from hL v]
    exact hx.le_tsum v
  have hbelow : ∀ v, ‖v‖ ≤ A⁻¹ * ‖T v‖ := fun v ↦ by
    rw [inv_mul_eq_div, le_div_iff₀' hx.pos]
    rcases (norm_nonneg v).eq_or_lt' with h0 | h0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h0
      rw [mul_assoc, ← sq, mul_comm ‖T v‖]
      exact (hlow v).trans (norm_inner_le_norm _ _)
  have hanti : AntilipschitzWith A⁻¹.toNNReal T :=
    T.antilipschitz_of_bound fun v ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hx.pos.le)]
      exact hbelow v
  refine ⟨T, hT, hanti.injective, ?_⟩
  have hclosed : IsClosed (T.range : Set H) := hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  have htop : T.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h0 := hlow w
    rw [Submodule.mem_orthogonal'] at hw
    rw [hw (T w) (LinearMap.mem_range_self _ w), norm_zero] at h0
    have : ‖w‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hx.pos) (sq_nonneg _)
    simpa using this
  exact LinearMap.range_eq_top.1 htop

/-- If `T` is the frame operator of `x` and `y` is the dual family, `T yᵢ = xᵢ`, then
`⟪xᵢ, yᵢ⟫` is a real number of `[0, 1]`. -/
theorem IsFrameOperator.exists_inner_dual_eq {x y : ι → H} {T : H →L[𝕜] H}
    (hT : IsFrameOperator 𝕜 x T) (hy : ∀ i, T (y i) = x i) (i : ι) :
    ∃ r : ℝ, inner 𝕜 (x i) (y i) = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  have h := hT.hasSum_norm_sq (y i)
  rw [hy] at h
  have hs : Summable fun j ↦ ‖inner 𝕜 (x j) (y i)‖ ^ 2 := (RCLike.summable_ofReal 𝕜).1 h.summable
  set r := ∑' j, ‖inner 𝕜 (x j) (y i)‖ ^ 2
  have h1 : inner 𝕜 (y i) (x i) = (r : 𝕜) := h.unique ((RCLike.hasSum_ofReal 𝕜).2 hs.hasSum)
  have h2 : inner 𝕜 (x i) (y i) = (r : 𝕜) := by
    rw [← inner_conj_symm, h1, RCLike.conj_ofReal]
  have h3 : r ^ 2 ≤ r := by
    have := hs.le_tsum i fun j _ ↦ sq_nonneg _
    rwa [h2, RCLike.norm_ofReal, sq_abs] at this
  exact ⟨r, h2, (sq_nonneg r).trans h3, by nlinarith⟩

/-- The vectors of the dual frame satisfy `‖yᵢ‖² ≤ 1 / A`. -/
theorem IsFrame.norm_sq_dual_le {x y : ι → H} {A B : ℝ} (hx : IsFrame 𝕜 x A B)
    {T : H →L[𝕜] H} (hT : IsFrameOperator 𝕜 x T) (hy : ∀ i, T (y i) = x i) (i : ι) :
    ‖y i‖ ^ 2 ≤ A⁻¹ := by
  obtain ⟨r, h2, -, h4⟩ := hT.exists_inner_dual_eq hy i
  have h := hT.hasSum_norm_sq (y i)
  rw [hy, ← inner_conj_symm, h2, RCLike.conj_ofReal, RCLike.hasSum_ofReal] at h
  have h5 := hx.le_tsum (y i)
  rw [h.tsum_eq] at h5
  rw [inv_eq_one_div, le_div_iff₀' hx.pos]
  exact h5.trans h4

/-- The reconstruction formula `⟪u, v⟫ = ∑ ⟪u, xᵢ⟫ ⟪yᵢ, v⟫` for the dual frame `T yᵢ = xᵢ`. -/
theorem IsFrame.hasSum_inner_mul_inner [CompleteSpace H] {x y : ι → H} {A B : ℝ}
    (hx : IsFrame 𝕜 x A B) {T : H →L[𝕜] H} (hT : IsFrameOperator 𝕜 x T)
    (hy : ∀ i, T (y i) = x i) (u v : H) :
    HasSum (fun i ↦ inner 𝕜 u (x i) * inner 𝕜 (y i) v) (inner 𝕜 u v) := by
  obtain ⟨S, hS, hbij⟩ := hx.exists_isFrameOperator
  obtain rfl : S = T := ContinuousLinearMap.ext fun w ↦ (hS w).unique (hT w)
  obtain ⟨w, rfl⟩ := hbij.2 v
  have h := (hT w).mapL (innerSL 𝕜 u)
  simp only [innerSL_apply_apply, inner_smul_right] at h
  refine h.congr_fun fun i ↦ ?_
  rw [← hT.inner_map_left, hy, mul_comm]

/-- The reconstruction formula `v = ∑ ⟪yᵢ, v⟫ xᵢ` for the dual frame `T yᵢ = xᵢ`, as an
unconditionally convergent series. -/
theorem IsFrame.hasSum_inner_dual_smul [CompleteSpace H] {x y : ι → H} {A B : ℝ}
    (hx : IsFrame 𝕜 x A B) {T : H →L[𝕜] H} (hT : IsFrameOperator 𝕜 x T)
    (hy : ∀ i, T (y i) = x i) (v : H) : HasSum (fun i ↦ inner 𝕜 (y i) v • x i) v := by
  obtain ⟨S, hS, hbij⟩ := hx.exists_isFrameOperator
  obtain rfl : S = T := ContinuousLinearMap.ext fun w ↦ (hS w).unique (hT w)
  obtain ⟨w, rfl⟩ := hbij.2 v
  refine (hT w).congr_fun fun i ↦ ?_
  rw [← hT.inner_map_left, hy]

/-- The reconstruction formula `v = ∑ ⟪xᵢ, v⟫ yᵢ` for the dual frame `T yᵢ = xᵢ`, as an
unconditionally convergent series. -/
theorem IsFrame.hasSum_inner_smul_dual [CompleteSpace H] {x y : ι → H} {A B : ℝ}
    (hx : IsFrame 𝕜 x A B) {T : H →L[𝕜] H} (hT : IsFrameOperator 𝕜 x T)
    (hy : ∀ i, T (y i) = x i) (v : H) : HasSum (fun i ↦ inner 𝕜 (x i) v • y i) v := by
  obtain ⟨S, hS, hbij⟩ := hx.exists_isFrameOperator
  obtain rfl : S = T := ContinuousLinearMap.ext fun w ↦ (hS w).unique (hT w)
  let e : H ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have h := (hT v).mapL (e.symm : H →L[𝕜] H)
  have he : ∀ w, e.symm (S w) = w := fun w ↦ e.symm_apply_apply w
  simpa [← hy, he] using h

/-- **A dual frame of a finite family.** If `A ‖v‖² ≤ ∑ ‖⟪xᵢ, v⟫‖²` for all `v`, with `0 < A`,
there are `yᵢ` with `‖yᵢ‖² ≤ 1 / A`, with `⟪xᵢ, yᵢ⟫` a real number of `[0, 1]` and with
`v = ∑ ⟪xᵢ, v⟫ yᵢ` for all `v`. The space is then finite-dimensional. -/
theorem exists_dual_frame [Fintype ι] {x : ι → H} {A : ℝ} (hA : 0 < A)
    (h : ∀ v, A * ‖v‖ ^ 2 ≤ ∑ i, ‖inner 𝕜 (x i) v‖ ^ 2) :
    ∃ y : ι → H, (∀ i, ‖y i‖ ^ 2 ≤ A⁻¹) ∧
      (∀ i, ∃ r : ℝ, inner 𝕜 (x i) (y i) = r ∧ 0 ≤ r ∧ r ≤ 1) ∧
        ∀ v, ∑ i, inner 𝕜 (x i) v • y i = v := by
  have h0 : ∀ u, (∀ i, inner 𝕜 (x i) u = 0) → u = 0 := fun u hu ↦ by
    have h1 := h u
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [hu i, norm_zero, zero_pow two_ne_zero]] at h1
    have h2 : ‖u‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hA) (sq_nonneg _)
    simpa using h2
  let S : H →ₗ[𝕜] (ι → 𝕜) := LinearMap.pi fun i ↦ innerₛₗ 𝕜 (x i)
  have : FiniteDimensional 𝕜 H := FiniteDimensional.of_injective S
    ((injective_iff_map_eq_zero S).2 fun u hu ↦ h0 u fun i ↦ congrFun hu i)
  let T : H →L[𝕜] H := ∑ i, (innerSL 𝕜 (x i)).smulRight (x i)
  have hT : ∀ v, T v = ∑ i, inner 𝕜 (x i) v • x i := fun v ↦ by simp [T]
  have hTf : IsFrameOperator 𝕜 x T := fun v ↦ by
    rw [hT]
    exact hasSum_fintype _
  have hinj : Function.Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ h0 v ?_
    have h1 := (hTf.hasSum_norm_sq v).unique (hasSum_fintype _)
    rw [show T v = 0 from hv, inner_zero_right, ← RCLike.ofReal_sum, eq_comm,
      RCLike.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h1
    exact fun i ↦ by simpa using h1 i (Finset.mem_univ i)
  have hsurj : ∀ v, ∃ w, T w = v := LinearMap.injective_iff_surjective.1 hinj
  choose y hy using fun i ↦ hsurj (x i)
  have hF : IsFrame 𝕜 x A (∑ i, ‖x i‖ ^ 2) := by
    refine ⟨hA, fun v ↦ Summable.of_finite, fun v ↦ ?_, fun v ↦ ?_⟩ <;> rw [tsum_fintype]
    · exact h v
    · rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]
      gcongr
      exact norm_inner_le_norm _ _
  refine ⟨y, fun i ↦ hF.norm_sq_dual_le hTf hy i, fun i ↦ hTf.exists_inner_dual_eq hy i,
    fun v ↦ hinj ?_⟩
  change T (∑ i, inner 𝕜 (x i) v • y i) = T v
  simp only [map_sum, map_smul, hy, hT v]

/-- For a finite family, Bessel's inequality with constant `B` is equivalent to the upper
inequality `‖∑ aᵢ xᵢ‖² ≤ B ∑ ‖aᵢ‖²` of the synthesis. -/
theorem sum_norm_inner_sq_le_iff [Fintype ι] {x : ι → H} {B : ℝ} (hB : 0 ≤ B) :
    (∀ v, ∑ i, ‖inner 𝕜 (x i) v‖ ^ 2 ≤ B * ‖v‖ ^ 2) ↔
      ∀ a : ι → 𝕜, ‖∑ i, a i • x i‖ ^ 2 ≤ B * ∑ i, ‖a i‖ ^ 2 := by
  have key : ∀ p q : ℝ, 0 ≤ q → p ^ 2 ≤ q * p → p ≤ q := fun p q hq h ↦ by
    by_contra! hlt
    nlinarith
  constructor
  · intro h a
    set s := ∑ i, a i • x i with hs
    have h1 : ‖s‖ ^ 2 ≤ √(∑ i, ‖a i‖ ^ 2) * √(∑ i, ‖inner 𝕜 (x i) s‖ ^ 2) := by
      calc ‖s‖ ^ 2 = ‖∑ i, a i * inner 𝕜 s (x i)‖ := by
            have h0 : inner 𝕜 s s = ∑ i, a i * inner 𝕜 s (x i) := by
              conv_lhs => rw [hs, inner_sum]
              simp only [inner_smul_right, ← hs]
            rw [← h0, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
        _ ≤ ∑ i, ‖a i‖ * ‖inner 𝕜 (x i) s‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [norm_mul, norm_inner_symm]
        _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : √(∑ i, ‖inner 𝕜 (x i) s‖ ^ 2) ≤ √B * ‖s‖ := by
      refine (Real.sqrt_le_sqrt (h s)).trans_eq ?_
      rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _)]
    have h3 : ‖s‖ ≤ √(∑ i, ‖a i‖ ^ 2) * √B :=
      key _ _ (by positivity) (h1.trans (by rw [mul_assoc]; gcongr))
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
  · intro h v
    set S := ∑ i, ‖inner 𝕜 (x i) v‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (S : 𝕜) = inner 𝕜 (∑ i, inner 𝕜 (x i) v • x i) v := by
      rw [sum_inner, hS, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_mul, RCLike.ofReal_pow]
    have h2 : S ≤ ‖∑ i, inner 𝕜 (x i) v • x i‖ * ‖v‖ := by
      have := norm_inner_le_norm (𝕜 := 𝕜) (∑ i, inner 𝕜 (x i) v • x i) v
      rwa [← h1, RCLike.norm_ofReal, abs_of_nonneg hS0] at this
    have h3 := h fun i ↦ inner 𝕜 (x i) v
    rw [← hS] at h3
    have h4 : S ^ 2 ≤ B * ‖v‖ ^ 2 * S :=
      calc S ^ 2 ≤ (‖∑ i, inner 𝕜 (x i) v • x i‖ * ‖v‖) ^ 2 := by gcongr
        _ ≤ B * S * ‖v‖ ^ 2 := by rw [mul_pow]; gcongr
        _ = _ := by ring
    exact key _ _ (by positivity) h4

/-- **The dual basis of a finite Riesz sequence.** If `A ∑ ‖aᵢ‖² ≤ ‖∑ aᵢ xᵢ‖²` for all `a`, with
`0 < A`, there are `yᵢ` in the span of the `xᵢ`, biorthogonal to them, and with
`‖∑ aᵢ yᵢ‖² ≤ A⁻¹ ∑ ‖aᵢ‖²`. -/
theorem exists_dual_basis [Fintype ι] [DecidableEq ι] {x : ι → H} {A : ℝ} (hA : 0 < A)
    (h : ∀ a : ι → 𝕜, A * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, a i • x i‖ ^ 2) :
    ∃ y : ι → H, (∀ i, y i ∈ Submodule.span 𝕜 (range x)) ∧
      (∀ i j, inner 𝕜 (y i) (x j) = if i = j then 1 else 0) ∧
        ∀ a : ι → 𝕜, ‖∑ i, a i • y i‖ ^ 2 ≤ A⁻¹ * ∑ i, ‖a i‖ ^ 2 := by
  let L : (ι → 𝕜) →ₗ[𝕜] H := Fintype.linearCombination 𝕜 x
  have hL : ∀ a, L a = ∑ i, a i • x i := fun a ↦ Fintype.linearCombination_apply 𝕜 x a
  let G : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) := LinearMap.pi fun i ↦ (innerₛₗ 𝕜 (x i)).comp L
  have hG : ∀ a i, G a i = inner 𝕜 (x i) (L a) := fun a i ↦ rfl
  have hin : ∀ a u, inner 𝕜 (L a) u = ∑ i, conj (a i) * inner 𝕜 (x i) u := fun a u ↦ by
    simp only [hL, sum_inner, inner_smul_left]
  have hzero : ∀ a, G a = 0 → a = 0 := fun a ha ↦ by
    have h1 : inner 𝕜 (L a) (L a) = (0 : 𝕜) := by
      rw [hin]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← hG, ha, Pi.zero_apply, mul_zero]
    have h2 := h a
    rw [← hL, inner_self_eq_zero.1 h1, norm_zero, zero_pow two_ne_zero] at h2
    have h3 : ∑ i, ‖a i‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h2 hA) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h3
    funext i
    simpa using h3 i (Finset.mem_univ i)
  have hsurj : Function.Surjective G :=
    LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero G).2 hzero)
  choose c hc using fun i : ι ↦ hsurj (Pi.single i 1)
  have hxy : ∀ i j, inner 𝕜 (x j) (L (c i)) = if i = j then (1 : 𝕜) else 0 := fun i j ↦ by
    rw [← hG, hc, Pi.single_apply]
    simp only [eq_comm]
  refine ⟨fun i ↦ L (c i), fun i ↦ ?_, fun i j ↦ ?_, fun a ↦ ?_⟩
  · change L (c i) ∈ _
    rw [hL]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · rw [← inner_conj_symm, hxy]
    split_ifs <;> simp
  · set b : ι → 𝕜 := ∑ i, a i • c i with hb
    have hs : ∑ i, a i • L (c i) = L b := by simp only [hb, map_sum, map_smul]
    rw [hs]
    have h1 : ∀ j, inner 𝕜 (x j) (L b) = a j := fun j ↦ by
      rw [← hs, inner_sum]
      simp only [inner_smul_right, hxy]
      simp
    set S := ∑ i, ‖a i‖ ^ 2
    set R := ∑ i, ‖b i‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : ‖L b‖ ^ 2 ≤ √R * √S := by
      have h3 : ‖L b‖ ^ 2 = ‖∑ i, conj (b i) * a i‖ := by
        have h0 := hin b (L b)
        simp only [h1] at h0
        rw [← h0, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      rw [h3]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, RCLike.norm_conj]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h4 : (‖L b‖ ^ 2) ^ 2 ≤ R * S := by
      calc _ ≤ (√R * √S) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hS]
    have h5 : A * R ≤ ‖L b‖ ^ 2 := by rw [hL]; exact h b
    rw [inv_mul_eq_div, le_div_iff₀' hA]
    by_contra! hlt
    have h6 : 0 < ‖L b‖ ^ 2 := pos_of_mul_pos_right (hS.trans_lt hlt) hA.le
    have h7 : A * (R * S) ≤ ‖L b‖ ^ 2 * S := by
      rw [← mul_assoc]
      gcongr
    nlinarith [mul_lt_mul_of_pos_left hlt h6]

/-- If `y` is a family in the span of `x` which is biorthogonal to it, `u ↦ ∑ ⟪yᵢ, u⟫ xᵢ` is the
orthogonal projection onto the span of `x`. -/
theorem sum_inner_smul_eq_starProjection [Fintype ι] [DecidableEq ι] {x y : ι → H}
    [(Submodule.span 𝕜 (range x)).HasOrthogonalProjection]
    (hy : ∀ i, y i ∈ Submodule.span 𝕜 (range x))
    (hxy : ∀ i j, inner 𝕜 (y i) (x j) = if i = j then (1 : 𝕜) else 0) (u : H) :
    ∑ i, inner 𝕜 (y i) u • x i = (Submodule.span 𝕜 (range x)).starProjection u := by
  set V := Submodule.span 𝕜 (range x)
  have h1 : ∀ v ∈ V, ∑ i, inner 𝕜 (y i) v • x i = v := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; simp [hxy]
    | zero => simp
    | add v w _ _ hv hw => simp only [inner_add_right, add_smul, Finset.sum_add_distrib, hv, hw]
    | smul c v _ hv => simp only [inner_smul_right, mul_smul, ← Finset.smul_sum, hv]
  conv_rhs => rw [← h1 _ (V.starProjection_apply_mem u)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have h2 := V.sub_starProjection_mem_orthogonal u
  rw [Submodule.mem_orthogonal] at h2
  have h3 := h2 (y i) (hy i)
  rwa [inner_sub_right, sub_eq_zero] at h3

end AnalysisToolkit
