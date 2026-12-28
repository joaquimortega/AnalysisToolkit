/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Comparison of dimensions

The two inequalities in Hilbert space behind the necessary density conditions for sampling and
interpolation (J. Ramanathan, T. Steger, *Incompleteness of sparse coherent states*, Appl. Comput.
Harmon. Anal. **2** (1995)).

In the applications `H` is a space of functions with a reproducing kernel, the `k i`, `i ∈ S`,
are the (normalized) kernels at the points of a sequence in a large set, and `W`, or the span of the
`e γ`, `γ ∈ J`, is the space of functions concentrated on that set, whose dimension is known from
the trace of a concentration operator or from an explicit basis. The inequalities compare the number
of points with that dimension.

* `card_mul_one_sub_le_card_of_biorthogonal`, `sum_one_sub_le_finrank_of_biorthogonal`: the side
  of interpolation. If the `k i` have a bounded biorthogonal system and are close to `W`, then there
  are not more of them than `dim W`, up to the error.
* `card_mul_one_sub_sq_le_card_of_forall_orthogonal`,
  `finrank_mul_one_sub_sq_le_card_of_forall_orthogonal`: the side of sampling. If the orthonormal
  vectors `e γ`, or the unit vectors of a subspace, are almost in the span of the `k i`, then there
  are not fewer `k i` than vectors `e γ`, or than the dimension of the subspace, up to the error.

**Provenance.** `DensitiesHarmonicMeasure/HilbertLemmas.lean` of MR2277823 (also in MR2312468;
same author, Apache-2.0), over any `RCLike` field; the interpolation inequality for any
finite-dimensional subspace `W`, as in `BeurlingDensity/Comparison/TraceAux.lean` of MR1655834,
with the direct proof of MR2277823.
-/

public section

open Set
open scoped InnerProductSpace

namespace AnalysisToolkit

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The orthogonal projection onto the span of the `k i`, `i ∈ S`, expanded in a biorthogonal
system of that span. -/
private theorem starProjection_span_eq_sum_of_biorthogonal [DecidableEq ι] {S : Finset ι}
    {k F : ι → H} [FiniteDimensional 𝕜 (Submodule.span 𝕜 (range fun i : S ↦ k i))]
    (hkf : ∀ i ∈ S, ∀ j ∈ S,
      ⟪k i, (Submodule.span 𝕜 (range fun i : S ↦ k i)).starProjection (F j)⟫_𝕜 =
        if i = j then 1 else 0) (g : H) :
    (Submodule.span 𝕜 (range fun i : S ↦ k i)).starProjection g =
      ∑ i ∈ S, ⟪k i, g⟫_𝕜 • (Submodule.span 𝕜 (range fun i : S ↦ k i)).starProjection (F i) := by
  set V : Submodule 𝕜 H := Submodule.span 𝕜 (range fun i : S ↦ k i)
  have hkV : ∀ i ∈ S, k i ∈ V := fun i hi ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  set d := V.starProjection g - ∑ i ∈ S, ⟪k i, g⟫_𝕜 • V.starProjection (F i) with hd
  have hdV : d ∈ V := sub_mem (V.starProjection_apply_mem g)
    (sum_mem fun i _ ↦ V.smul_mem _ (V.starProjection_apply_mem _))
  have hdk : ∀ j ∈ S, ⟪k j, d⟫_𝕜 = 0 := by
    intro j hj
    have hkg : ⟪k j, V.starProjection g⟫_𝕜 = ⟪k j, g⟫_𝕜 := by
      rw [← V.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (hkV j hj)]
    rw [hd, inner_sub_right, hkg, inner_sum]
    have : ∑ i ∈ S, ⟪k j, ⟪k i, g⟫_𝕜 • V.starProjection (F i)⟫_𝕜 = ⟪k j, g⟫_𝕜 := by
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [inner_smul_right, hkf j hj j hj, ite_eq_left rfl, mul_one]
      · intro i hi hij
        rw [inner_smul_right, hkf j hj i hi, ite_eq_right hij.symm, mul_zero]
    rw [this, sub_self]
  have hdo : d ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hdk j j.property
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have : d = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hdV hdo)
  exact sub_eq_zero.1 this

/-- Comparison of dimensions on the side of interpolation: if the `k i`, `i ∈ S`, have a
biorthogonal system `F` bounded by `C`, then `∑_{i ∈ S} (1 - C dist (k i, W)) ≤ dim W` for every
finite-dimensional subspace `W`; here `dist (k i, W) = ‖k i - W.starProjection (k i)‖`.

For an interpolating sequence the `F i` are the solutions of the problems `⟪k j, F i⟫ = δ_{ij}`. -/
theorem sum_one_sub_le_finrank_of_biorthogonal [DecidableEq ι] (W : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 W] {S : Finset ι} {k F : ι → H} {C : ℝ} (hF : ∀ i ∈ S, ‖F i‖ ≤ C)
    (hkF : ∀ i ∈ S, ∀ j ∈ S, ⟪k i, F j⟫_𝕜 = if i = j then 1 else 0) :
    ∑ i ∈ S, (1 - C * ‖k i - W.starProjection (k i)‖) ≤ Module.finrank 𝕜 W := by
  let V : Submodule 𝕜 H := Submodule.span 𝕜 (range fun i : S ↦ k i)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
  have hkV : ∀ i ∈ S, k i ∈ V := fun i hi ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  -- The biorthogonal system inside the span of the `k i`.
  let f : ι → H := fun j ↦ V.starProjection (F j)
  have hfC : ∀ i ∈ S, ‖f i‖ ≤ C := fun i hi ↦
    (V.norm_starProjection_apply_le _).trans (hF i hi)
  have hkf : ∀ i ∈ S, ∀ j ∈ S, ⟪k i, f j⟫_𝕜 = if i = j then 1 else 0 := fun i hi j hj ↦ by
    rw [← V.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hkV i hi), hkF i hi j hj]
  have hP : ∀ g : H, V.starProjection g = ∑ i ∈ S, ⟪k i, g⟫_𝕜 • f i :=
    starProjection_span_eq_sum_of_biorthogonal hkf
  -- The trace of `P_V P_W` on `V`, from below and from above.
  let w := stdOrthonormalBasis 𝕜 W
  have hPW : ∀ x y : H, ⟪x, W.starProjection y⟫_𝕜 = ∑ m, ⟪x, (w m : H)⟫_𝕜 * ⟪(w m : H), y⟫_𝕜 := by
    intro x y
    have h : W.starProjection y = ∑ m, ⟪(w m : H), y⟫_𝕜 • (w m : H) := by
      simp [w.starProjection_eq_sum_rankOne]
    rw [h, inner_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [inner_smul_right, mul_comm]
  have h1 : ∀ i ∈ S, 1 - C * ‖k i - W.starProjection (k i)‖
      ≤ RCLike.re (∑ m, ⟪k i, (w m : H)⟫_𝕜 * ⟪(w m : H), f i⟫_𝕜) := by
    intro i hi
    have hsplit : ⟪k i - W.starProjection (k i), f i⟫_𝕜
        = 1 - ⟪k i, W.starProjection (f i)⟫_𝕜 := by
      rw [inner_sub_left, hkf i hi i hi, ite_eq_left rfl, W.inner_starProjection_left_eq_right]
    have hb : ‖⟪k i - W.starProjection (k i), f i⟫_𝕜‖ ≤ C * ‖k i - W.starProjection (k i)‖ := by
      rw [mul_comm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hfC i hi) (norm_nonneg _))
    have := (RCLike.re_le_norm _).trans hb
    rw [hsplit, map_sub, RCLike.one_re, hPW] at this
    linarith
  have h2 : ∀ m, RCLike.re (∑ i ∈ S, ⟪k i, (w m : H)⟫_𝕜 * ⟪(w m : H), f i⟫_𝕜) ≤ 1 := by
    intro m
    have hw : ‖(w m : H)‖ = 1 := w.orthonormal.1 m
    have heq : ∑ i ∈ S, ⟪k i, (w m : H)⟫_𝕜 * ⟪(w m : H), f i⟫_𝕜
        = ⟪(w m : H), V.starProjection (w m)⟫_𝕜 := by
      rw [hP (w m), inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (inner_smul_right _ _ _).symm
    rw [heq]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simpa [hw] using V.norm_starProjection_apply_le (w m : H)
  calc ∑ i ∈ S, (1 - C * ‖k i - W.starProjection (k i)‖)
      ≤ ∑ i ∈ S, RCLike.re (∑ m, ⟪k i, (w m : H)⟫_𝕜 * ⟪(w m : H), f i⟫_𝕜) := Finset.sum_le_sum h1
    _ = ∑ m, RCLike.re (∑ i ∈ S, ⟪k i, (w m : H)⟫_𝕜 * ⟪(w m : H), f i⟫_𝕜) := by
      simp_rw [map_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _m : Fin (Module.finrank 𝕜 W), (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ h2 m
    _ = Module.finrank 𝕜 W := by simp

/-- Comparison of dimensions on the side of interpolation: if the `k i`, `i ∈ S`, have a
biorthogonal system bounded by `C` and are at distance at most `ε` from linear combinations of the
vectors `e γ`, `γ ∈ J`, then `#S (1 - C ε) ≤ #J`. For orthonormal `e γ` the natural coefficients
are `c γ = ⟪e γ, k i⟫`. -/
theorem card_mul_one_sub_le_card_of_biorthogonal [DecidableEq ι] (e : κ → H) {S : Finset ι}
    {J : Finset κ} {k F : ι → H} {C ε : ℝ} (hF : ∀ i ∈ S, ‖F i‖ ≤ C)
    (hkF : ∀ i ∈ S, ∀ j ∈ S, ⟪k i, F j⟫_𝕜 = if i = j then 1 else 0)
    (hε : ∀ i ∈ S, ∃ c : κ → 𝕜, ‖k i - ∑ γ ∈ J, c γ • e γ‖ ≤ ε) :
    (S.card : ℝ) * (1 - C * ε) ≤ J.card := by
  classical
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (J.image e : Set H)
  have heW : ∀ γ ∈ J, e γ ∈ W := fun γ hγ ↦
    Submodule.subset_span (Finset.mem_image_of_mem e hγ)
  have hdim : Module.finrank 𝕜 W ≤ J.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h : ∀ i ∈ S, 1 - C * ε ≤ 1 - C * ‖k i - W.starProjection (k i)‖ := by
    intro i hi
    have hC : 0 ≤ C := (norm_nonneg _).trans (hF i hi)
    have hmin : ‖k i - W.starProjection (k i)‖ ≤ ε := by
      obtain ⟨c, hc⟩ := hε i hi
      refine le_trans ?_ hc
      rw [W.starProjection_minimal]
      have hmem : ∑ γ ∈ J, c γ • e γ ∈ W :=
        sum_mem fun γ hγ ↦ W.smul_mem _ (heW γ hγ)
      exact ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨_, hmem⟩ : W)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hmin hC) 1
  calc (S.card : ℝ) * (1 - C * ε) = ∑ _i ∈ S, (1 - C * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (1 - C * ‖k i - W.starProjection (k i)‖) := Finset.sum_le_sum h
    _ ≤ Module.finrank 𝕜 W := sum_one_sub_le_finrank_of_biorthogonal W hF hkF
    _ ≤ J.card := by exact_mod_cast hdim

/-- Comparison of dimensions on the side of sampling: if every `g` with `‖g‖ ≤ 1` orthogonal to the
`k i`, `i ∈ S`, satisfies `|⟪e γ, g⟫| ≤ ε` for `γ ∈ J`, where the `e γ`, `γ ∈ J`, are
orthonormal, then `#J (1 - ε²) ≤ #S`.

For a sampling sequence the hypothesis says that a function which vanishes at the points in the
large set has small coefficients on the concentrated functions `e γ`. -/
theorem card_mul_one_sub_sq_le_card_of_forall_orthogonal {e : κ → H} {J : Finset κ}
    (he : Orthonormal 𝕜 fun γ : J ↦ e γ) {S : Finset ι} {k : ι → H} {ε : ℝ}
    (h : ∀ γ ∈ J, ∀ g : H, ‖g‖ ≤ 1 → (∀ i ∈ S, ⟪k i, g⟫_𝕜 = 0) → ‖⟪e γ, g⟫_𝕜‖ ≤ ε) :
    (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card := by
  classical
  let V : Submodule 𝕜 H := Submodule.span 𝕜 (S.image k : Set H)
  have hkV : ∀ i ∈ S, k i ∈ V := fun i hi ↦
    Submodule.subset_span (Finset.mem_image_of_mem k hi)
  let v := stdOrthonormalBasis 𝕜 V
  have hdim : Module.finrank 𝕜 V ≤ S.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h1 : ∀ γ ∈ J, 1 - ε ^ 2 ≤ ‖V.starProjection (e γ)‖ ^ 2 := by
    intro γ hγ
    set q := e γ - V.starProjection (e γ) with hq
    have hqV : q ∈ Vᗮ := V.sub_starProjection_mem_orthogonal _
    have hqε : ‖q‖ ≤ ε := by
      rcases eq_or_ne q 0 with h0 | h0
      · have := h γ hγ 0 (by simp) (by simp)
        simpa [h0] using this
      have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hg := h γ hγ ((‖q‖ : 𝕜)⁻¹ • q) (by simp [norm_smul, hn]) fun i hi ↦ by
        rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (hkV i hi) hqV, mul_zero]
      have heq : ⟪e γ, q⟫_𝕜 = (‖q‖ : 𝕜) ^ 2 := by
        have h2 : e γ = V.starProjection (e γ) + q := by rw [hq]; abel
        conv_lhs => rw [h2]
        rw [inner_add_left,
          Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem _) hqV, zero_add]
        exact inner_self_eq_norm_sq_to_K q
      rw [inner_smul_right, heq] at hg
      simpa [sq, hn] using hg
    have hpy := V.norm_sq_eq_add_norm_sq_starProjection (e γ)
    rw [he.1 ⟨γ, hγ⟩, Submodule.starProjection_orthogonal_val] at hpy
    have : ‖q‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqε 2
    rw [← hq] at hpy
    linarith
  have h2 : ∀ x : H, ‖V.starProjection x‖ ^ 2 = ∑ m, ‖⟪x, (v m : H)⟫_𝕜‖ ^ 2 := by
    intro x
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← v.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]
  calc (J.card : ℝ) * (1 - ε ^ 2) = ∑ _γ ∈ J, (1 - ε ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ J, ‖V.starProjection (e γ)‖ ^ 2 := Finset.sum_le_sum h1
    _ = ∑ m, ∑ γ ∈ J, ‖⟪e γ, (v m : H)⟫_𝕜‖ ^ 2 := by
      simp_rw [h2]
      rw [Finset.sum_comm]
    _ ≤ ∑ m, ‖(v m : H)‖ ^ 2 := Finset.sum_le_sum fun m _ ↦ by
      rw [← Finset.sum_coe_sort J fun γ ↦ ‖⟪e γ, (v m : H)⟫_𝕜‖ ^ 2]
      exact he.sum_inner_products_le _
    _ = Module.finrank 𝕜 V := by
      have : ∀ m, ‖(v m : H)‖ = 1 := fun m ↦ v.orthonormal.1 m
      simp [this]
    _ ≤ S.card := by exact_mod_cast hdim

/-- Comparison of dimensions on the side of sampling, for a finite-dimensional subspace `W`: if
every `g` with `‖g‖ ≤ 1` orthogonal to the `k i`, `i ∈ S`, satisfies `|⟪w, g⟫| ≤ ε` for the unit
vectors `w` of `W`, then `dim W (1 - ε²) ≤ #S`. -/
theorem finrank_mul_one_sub_sq_le_card_of_forall_orthogonal (W : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 W] {S : Finset ι} {k : ι → H} {ε : ℝ}
    (h : ∀ w ∈ W, ‖w‖ = 1 → ∀ g : H, ‖g‖ ≤ 1 → (∀ i ∈ S, ⟪k i, g⟫_𝕜 = 0) → ‖⟪w, g⟫_𝕜‖ ≤ ε) :
    (Module.finrank 𝕜 W : ℝ) * (1 - ε ^ 2) ≤ S.card := by
  let w := stdOrthonormalBasis 𝕜 W
  have ho : Orthonormal 𝕜 fun m ↦ (w m : H) := w.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  simpa using card_mul_one_sub_sq_le_card_of_forall_orthogonal (J := Finset.univ)
    (ho.comp _ Subtype.val_injective) (S := S) (k := k) (ε := ε)
    fun m _ g hg hk ↦ h _ (w m).property (ho.1 m) g hg hk

end AnalysisToolkit
