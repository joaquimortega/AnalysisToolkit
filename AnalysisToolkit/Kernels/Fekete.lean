/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Kernels.Lagrange

/-!
# Fekete points of a finite dimensional space of functions

Let `V` be a finite dimensional space of functions on a set `X` with values in a normed field. A
family of points `x : ι → X` is a family of Fekete points of `V` if it maximizes the modulus of the
determinant `det (b i (y k))` among all families `y`, where `b` is a basis of `V` indexed by `ι`.
This does not depend on the basis. A weight needs no separate definition: take the space of the
functions multiplied by the weight (if the weight has zeros, this space may have smaller
dimension).

## Main definitions

* `AnalysisToolkit.IsFekete V x`: the points `x` are Fekete points of `V`.

## Main results

* `AnalysisToolkit.exists_isFekete_of_continuous`: Fekete points exist for spaces of continuous
  functions on a compact space, over any normed field.
* `AnalysisToolkit.exists_isFekete`: over `ℝ` or `ℂ` it is enough that the products `s * conj t` of
  elements of `V` are continuous. This includes sections of line bundles written in unit frames,
  which need not be measurable.
* `AnalysisToolkit.IsFekete.det_ne_zero`, `AnalysisToolkit.IsFekete.injective`: the determinant does
  not vanish at Fekete points, so they are distinct.
* `AnalysisToolkit.IsFekete.exists_lagrange`: the Lagrange functions belong to `V`, are dual to the
  points, have modulus at most `1` and interpolate.
* `AnalysisToolkit.IsFekete.norm_apply_le`: `‖f y‖ ≤ card ι * max ‖f (x j)‖` for `f` in `V`.
* `AnalysisToolkit.IsFekete.one_le_mul_dist`: separation of Fekete points from a Bernstein
  inequality.

**Provenance.** `FeketeManifolds/Abstract/Fekete.lean` of MR3459956, `BeurlingLandau/Fekete.lean` of
MR2956935 and `FeketeSphere/Fekete.lean` of MR2726443 (same author, Apache-2.0); stated here over
a normed field for tuples of points; compactness is used for existence only, `X` may be empty, and
the separation theorem needs a pseudometric only.
-/

@[expose] public noncomputable section

open Module Set
open scoped ComplexConjugate Matrix

namespace AnalysisToolkit

variable {𝕜 X ι : Type*} [NormedField 𝕜] [Fintype ι] [DecidableEq ι] {V : Submodule 𝕜 (X → 𝕜)}
  {x : ι → X}

/-- `x` is a family of Fekete points of the space of functions `V`: for some basis `b` of `V`, the
points `x` maximize `‖det (b i (y k))‖` among all families of points `y`. The property does not
depend on the basis (`isFekete_iff`). In particular `ι` has `dim V` elements
(`IsFekete.card_eq`). -/
def IsFekete (V : Submodule 𝕜 (X → 𝕜)) (x : ι → X) : Prop :=
  ∃ b : Basis ι 𝕜 V, ∀ y : ι → X, ‖(Matrix.of fun i k ↦ (b i : X → 𝕜) (y k)).det‖ ≤
    ‖(Matrix.of fun i k ↦ (b i : X → 𝕜) (x k)).det‖

/-- Fekete points can be tested with any basis. -/
theorem isFekete_iff (b : Basis ι 𝕜 V) :
    IsFekete V x ↔ ∀ y : ι → X, ‖(Matrix.of fun i k ↦ (b i : X → 𝕜) (y k)).det‖ ≤
      ‖(Matrix.of fun i k ↦ (b i : X → 𝕜) (x k)).det‖ := by
  refine ⟨fun ⟨b₀, h⟩ y ↦ ?_, fun h ↦ ⟨b, h⟩⟩
  rw [det_eval_basis_eq_mul b₀ b, det_eval_basis_eq_mul b₀ b, norm_mul, norm_mul]
  gcongr
  exact h y

/-- There are `dim V` Fekete points. -/
theorem IsFekete.card_eq (h : IsFekete V x) : Fintype.card ι = finrank 𝕜 V := by
  obtain ⟨b, -⟩ := h
  exact (finrank_eq_card_basis b).symm

/-- Fekete points may be reindexed. With `exists_isFekete`, whose points are indexed by
`Fin (finrank 𝕜 V)`, this gives Fekete points with any index type of this size. -/
theorem IsFekete.comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (h : IsFekete V x)
    (e : κ ≃ ι) : IsFekete V (x ∘ e) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.reindex e.symm, fun y ↦ ?_⟩
  have key (z : ι → X) : (Matrix.of fun i k ↦ ((b.reindex e.symm) i : X → 𝕜) ((z ∘ e) k)).det =
      (Matrix.of fun i k ↦ (b i : X → 𝕜) (z k)).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i k
    simp
  have := hb (y ∘ e.symm)
  rw [key x, ← show (y ∘ e.symm) ∘ e = y by ext; simp, key]
  exact this

/-- The determinant of any basis does not vanish at Fekete points. -/
theorem IsFekete.det_ne_zero (h : IsFekete V x) (b : Basis ι 𝕜 V) :
    (Matrix.of fun i k ↦ (b i : X → 𝕜) (x k)).det ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_det_ne_zero_of_basis b
  exact norm_pos_iff.1 ((norm_pos_iff.2 hy).trans_le ((isFekete_iff b).1 h y))

/-- Fekete points are distinct. -/
theorem IsFekete.injective (h : IsFekete V x) : Function.Injective x := by
  have ⟨b, _⟩ := h
  intro j k hjk
  by_contra hne
  exact h.det_ne_zero b (Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hjk])

/-- The Lagrange functions of Fekete points have modulus at most `1` everywhere. -/
theorem IsFekete.norm_lagrangeFunction_le (h : IsFekete V x) (b : Basis ι 𝕜 V) (j : ι) (y : X) :
    ‖lagrangeFunction (fun i ↦ (b i : X → 𝕜)) x j y‖ ≤ 1 := by
  rw [lagrangeFunction, norm_div, div_le_one (norm_pos_iff.2 (h.det_ne_zero b))]
  exact (isFekete_iff b).1 h _

/-- The Lagrange functions of Fekete points: there are `l j ∈ V` with `l j (x k) = δⱼₖ` and
`‖l j y‖ ≤ 1`, and every `f ∈ V` is `∑ j, f (x j) * l j`. -/
theorem IsFekete.exists_lagrange (h : IsFekete V x) :
    ∃ l : ι → X → 𝕜, (∀ j, l j ∈ V) ∧ (∀ j k, l j (x k) = if j = k then 1 else 0) ∧
      (∀ j y, ‖l j y‖ ≤ 1) ∧ ∀ f ∈ V, ∀ y, f y = ∑ j, f (x j) * l j y := by
  have ⟨b, _⟩ := h
  have hb := h.det_ne_zero b
  refine ⟨lagrangeFunction (fun i ↦ (b i : X → 𝕜)) x,
    lagrangeFunction_mem (fun i ↦ (b i).property) x, lagrangeFunction_apply hb,
    h.norm_lagrangeFunction_le b, fun f hf y ↦ (sum_mul_lagrangeFunction hb ?_ y).symm⟩
  have hf' : f = ∑ i, b.repr ⟨f, hf⟩ i • (b i : X → 𝕜) := by
    have := congrArg V.subtype (b.sum_repr ⟨f, hf⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    exact this.symm
  rw [hf']
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

/-- An element of `V` bounded by `C` at Fekete points is bounded by `card ι * C` everywhere: the
interpolation operator at Fekete points has norm at most `dim V`. -/
theorem IsFekete.norm_apply_le (h : IsFekete V x) {f : X → 𝕜} (hf : f ∈ V) {C : ℝ}
    (hC : ∀ j, ‖f (x j)‖ ≤ C) (y : X) : ‖f y‖ ≤ Fintype.card ι * C := by
  obtain ⟨l, -, -, hle, hsum⟩ := h.exists_lagrange
  rw [hsum f hf y, ← nsmul_eq_mul]
  refine (norm_sum_le_of_le _ fun j _ ↦ ?_).trans_eq (Finset.sum_const C)
  rw [norm_mul, ← mul_one C]
  exact mul_le_mul (hC j) (hle j y) (norm_nonneg _) ((norm_nonneg _).trans (hC j))

section Separation

variable [PseudoMetricSpace X]

/-- **Separation of Fekete points.** Suppose that the elements of `V` bounded by `1` are
`K`-Lipschitz. Then `1 ≤ K * dist (x j) (x k)` for two different Fekete points. In particular no two
different indices exist if `K ≤ 0`. -/
theorem IsFekete.one_le_mul_dist (h : IsFekete V x) {K : ℝ}
    (hV : ∀ f ∈ V, (∀ y, ‖f y‖ ≤ 1) → ∀ y z, ‖f y - f z‖ ≤ K * dist y z) {j k : ι}
    (hjk : j ≠ k) : 1 ≤ K * dist (x j) (x k) := by
  obtain ⟨l, hmem, hdelta, hle, -⟩ := h.exists_lagrange
  simpa [hdelta, hjk] using hV (l j) (hmem j) (hle j) (x j) (x k)

/-- Different Fekete points are at distance at least `K⁻¹` if the elements of `V` bounded by `1` are
`K`-Lipschitz. This says nothing for `K ≤ 0`; see `IsFekete.one_le_mul_dist`. -/
theorem IsFekete.inv_le_dist (h : IsFekete V x) {K : ℝ}
    (hV : ∀ f ∈ V, (∀ y, ‖f y‖ ≤ 1) → ∀ y z, ‖f y - f z‖ ≤ K * dist y z) {j k : ι}
    (hjk : j ≠ k) : K⁻¹ ≤ dist (x j) (x k) := by
  rcases le_or_gt K 0 with hK | hK
  · exact (inv_nonpos.2 hK).trans dist_nonneg
  · exact (inv_le_iff_one_le_mul₀' hK).2 (h.one_le_mul_dist hV hjk)

end Separation

section Existence

variable [TopologicalSpace X] [CompactSpace X]

omit [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X] in
/-- Tuples of `dim V` points exist, also if `X` is empty. -/
private lemma nonempty_fin_finrank_fun (V : Submodule 𝕜 (X → 𝕜)) :
    Nonempty (Fin (finrank 𝕜 V) → X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : finrank 𝕜 V = 0 := finrank_zero_of_subsingleton
    rw [this]
    exact ⟨Fin.elim0⟩
  · infer_instance

/-- Fekete points exist for a finite dimensional space of continuous functions on a compact
space. -/
theorem exists_isFekete_of_continuous (V : Submodule 𝕜 (X → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ s ∈ V, Continuous s) : ∃ x : Fin (finrank 𝕜 V) → X, IsFekete V x := by
  set b := finBasis 𝕜 V
  have hne := nonempty_fin_finrank_fun (X := X) V
  have hcont : Continuous fun y : Fin (finrank 𝕜 V) → X ↦
      ‖(Matrix.of fun i k ↦ (b i : X → 𝕜) (y k)).det‖ :=
    (Continuous.matrix_det (continuous_matrix fun i j ↦
      (hV _ (b i).property).comp (continuous_apply j))).norm
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  exact ⟨x, b, fun y ↦ hx (mem_univ y)⟩

/-- **Existence of Fekete points** on a compact space, when the products `s * conj t` of elements of
`V` are continuous. The functions of `V` themselves need not be continuous. -/
theorem exists_isFekete {𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (X → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ s ∈ V, ∀ t ∈ V, Continuous fun y ↦ s y * conj (t y)) :
    ∃ x : Fin (finrank 𝕜 V) → X, IsFekete V x := by
  set b := finBasis 𝕜 V
  set M : (Fin (finrank 𝕜 V) → X) → Matrix (Fin (finrank 𝕜 V)) (Fin (finrank 𝕜 V)) 𝕜 :=
    fun y ↦ Matrix.of fun i k ↦ (b i : X → 𝕜) (y k)
  have hne := nonempty_fin_finrank_fun (X := X) V
  have hcont : Continuous fun y ↦ ‖(M y).det‖ := by
    have h : (fun y ↦ ‖(M y).det‖) = fun y ↦ √‖(M y * (M y)ᴴ).det‖ := by
      funext y
      rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star,
        Real.sqrt_mul_self (norm_nonneg _)]
    rw [h]
    refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).norm.sqrt
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
      ← starRingEnd_apply]
    exact continuous_finsetSum _ fun k _ ↦
      (hV _ (b i).property _ (b j).property).comp (continuous_apply k)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  exact ⟨x, b, fun y ↦ hx (mem_univ y)⟩

end Existence

end AnalysisToolkit
