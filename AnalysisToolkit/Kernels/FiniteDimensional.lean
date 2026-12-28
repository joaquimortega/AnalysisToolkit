/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Kernels.Frames

/-!
# Finite-dimensional spaces of functions with a reproducing kernel

`V` is a finite-dimensional space of functions `X → 𝕜`, `RCLike 𝕜`, which embeds in `L²(ν)`.

**Convention.** `K` is the reproducing kernel of `V` in `L²(ν)` if `f x = ∫ y, K x y * f y ∂ν` for
`f ∈ V`, and `y ↦ conj (K x y)` belongs to `V` for every `x`. Then `K y x = conj (K x y)`, the
function `x ↦ K x y` belongs to `V`, and `K x y = ∑ i, e i x * conj (e i y)` for every orthonormal
basis `e` of `V`. For `𝕜 = ℝ` the kernel is symmetric and `K x ∈ V`
(`IsReproducingKernel.mem_apply`, `IsReproducingKernel.symm`).

For `𝕜 = ℂ` a measurable reproducing kernel is a projection kernel in the sense of
`AnalysisToolkit.IsProjectionKernel` (`AnalysisToolkit.Determinantal.ProjectionKernel`):
`IsReproducingKernel.isProjectionKernel`, in `AnalysisToolkit.Kernels.Projection`.

## Main definitions

* `AnalysisToolkit.IsL2Subspace V ν`: `V` is finite-dimensional, its functions are in `L²(ν)`, and
  a function of `V` which vanishes almost everywhere is zero.
* `AnalysisToolkit.IsL2ONB V ν e`: `e` is an orthonormal basis of `V` for the product of `L²(ν)`.
* `AnalysisToolkit.IsReproducingKernel V ν K`.

## Main results

Existence and uniqueness of the kernel, the extremal property of `K x x`, `∫ K x x = dim V`,
comparison of the kernels of two spaces, a dual frame and the dual basis of a Riesz
sequence in `V`.

**Provenance.** `Hilbert/Kernel.lean` of MR4348905 (copied there from MR3805019; same author,
Apache-2.0); scalars `ℝ` replaced by `RCLike 𝕜`, and the dual frame is now deduced from
`AnalysisToolkit.exists_dual_frame`.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

@[expose] public section

namespace AnalysisToolkit

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X]

/-- `V` is a finite-dimensional space of functions which is a subspace of `L²(ν)`: its functions
are square integrable, and a function of `V` that vanishes almost everywhere is zero. -/
structure IsL2Subspace (V : Submodule 𝕜 (X → 𝕜)) (ν : Measure X) : Prop where
  finiteDimensional : FiniteDimensional 𝕜 V
  memLp : ∀ f ∈ V, MemLp f 2 ν
  eq_zero : ∀ f ∈ V, f =ᵐ[ν] 0 → f = 0

/-- `e` is an orthonormal basis of `V` for the scalar product `∫ f * conj g ∂ν`: its elements are
in `V`, they are orthonormal, and every `f ∈ V` is `∑ i, (∫ f * conj (e i)) e i` at every point. It
is meant together with `IsL2Subspace V ν`: this structure alone does not say that the functions are
in `L²(ν)`. -/
structure IsL2ONB (V : Submodule 𝕜 (X → 𝕜)) (ν : Measure X) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : ι → X → 𝕜) : Prop where
  mem : ∀ i, e i ∈ V
  integral_mul_conj : ∀ i j, ∫ x, e i x * conj (e j x) ∂ν = if i = j then 1 else 0
  span : ∀ f ∈ V, ∀ x, f x = ∑ i, (∫ y, f y * conj (e i y) ∂ν) * e i x

/-- `K` is the reproducing kernel of `V` in `L²(ν)`: `y ↦ conj (K x y)` belongs to `V` and
`f x = ∫ y, K x y * f y ∂ν` for every `f ∈ V`. It is meant together with `IsL2Subspace V ν`: this
structure alone does not say that the functions of `V` are in `L²(ν)`. -/
structure IsReproducingKernel (V : Submodule 𝕜 (X → 𝕜)) (ν : Measure X) (K : X → X → 𝕜) :
    Prop where
  mem_conj : ∀ x, (fun y ↦ conj (K x y)) ∈ V
  integral_eq : ∀ f ∈ V, ∀ x, ∫ y, K x y * f y ∂ν = f x

variable {V W : Submodule 𝕜 (X → 𝕜)} {ν ν' : Measure X} {K K' : X → X → 𝕜}

namespace IsL2Subspace

/-- The product of a function of `V` and the conjugate of a function of `V` is integrable. -/
theorem integrable_mul_conj (hV : IsL2Subspace V ν) {f g : X → 𝕜} (hf : f ∈ V) (hg : g ∈ V) :
    Integrable (fun x ↦ f x * conj (g x)) ν :=
  (hV.memLp f hf).integrable_mul (hV.memLp g hg).star

/-- A subspace of a subspace of `L²(ν)` is a subspace of `L²(ν)`. -/
theorem mono (hW : IsL2Subspace W ν) (h : V ≤ W) : IsL2Subspace V ν := by
  have := hW.finiteDimensional
  exact ⟨Submodule.finiteDimensional_of_le h, fun f hf ↦ hW.memLp f (h hf),
    fun f hf ↦ hW.eq_zero f (h hf)⟩

/-- The norm of a nonzero function of `V` is positive. -/
theorem integral_norm_sq_pos (hV : IsL2Subspace V ν) {f : X → 𝕜} (hf : f ∈ V) (h0 : f ≠ 0) :
    0 < ∫ x, ‖f x‖ ^ 2 ∂ν := by
  refine (integral_nonneg fun x ↦ sq_nonneg ‖f x‖).lt_of_ne fun h ↦ h0 (hV.eq_zero f hf ?_)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖f x‖)
    ((hV.memLp f hf).integrable_norm_pow two_ne_zero)).1 h.symm
  filter_upwards [hae] with x hx
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-! ### The model of `V` inside `L²(ν)` -/

/-- The linear map that sends a function of `V` to its class in `L²(ν)`. -/
private noncomputable def toLpMap (hV : IsL2Subspace V ν) : V →ₗ[𝕜] Lp 𝕜 2 ν where
  toFun f := (hV.memLp f f.property).toLp f
  map_add' f g := MemLp.toLp_add (hV.memLp f f.property) (hV.memLp g g.property)
  map_smul' c f := MemLp.toLp_const_smul c (hV.memLp f f.property)

/-- The map to `L²(ν)` is injective on `V`. -/
private theorem toLpMap_injective (hV : IsL2Subspace V ν) : Function.Injective hV.toLpMap := by
  intro f g h
  have hae := (MemLp.toLp_eq_toLp_iff (hV.memLp f f.property) (hV.memLp g g.property)).1 h
  refine Subtype.ext (sub_eq_zero.1 (hV.eq_zero _ (V.sub_mem f.property g.property) ?_))
  filter_upwards [hae] with x hx
  simp [hx]

/-- The inner product space of the classes in `L²(ν)` of the functions of `V`. -/
private noncomputable abbrev Model (hV : IsL2Subspace V ν) : Submodule 𝕜 (Lp 𝕜 2 ν) :=
  LinearMap.range hV.toLpMap

/-- `V` is linearly isomorphic to its image in `L²(ν)`. -/
private noncomputable def model (hV : IsL2Subspace V ν) : V ≃ₗ[𝕜] hV.Model :=
  LinearEquiv.ofInjective hV.toLpMap hV.toLpMap_injective

/-- The image of `V` in `L²(ν)` is finite-dimensional. -/
private theorem finiteDimensional_model (hV : IsL2Subspace V ν) :
    FiniteDimensional 𝕜 hV.Model :=
  have := hV.finiteDimensional
  hV.model.finiteDimensional

/-- The scalar product in the model space, through the functions. -/
private theorem inner_model (hV : IsL2Subspace V ν) (F G : hV.Model) :
    inner 𝕜 F G = ∫ x, (hV.model.symm G : X → 𝕜) x * conj ((hV.model.symm F : X → 𝕜) x) ∂ν := by
  have key : ∀ f g : V, inner 𝕜 (hV.model f) (hV.model g)
      = ∫ x, (g : X → 𝕜) x * conj ((f : X → 𝕜) x) ∂ν := fun f g ↦ by
    -- `hV.model f` is by definition the class of `f` in `L²(ν)`
    change inner 𝕜 (MemLp.toLp _ (hV.memLp f f.property))
      (MemLp.toLp _ (hV.memLp g g.property)) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hV.memLp f f.property).coeFn_toLp, (hV.memLp g g.property).coeFn_toLp]
      with x hx hy
    rw [hx, hy, RCLike.inner_apply]
  rw [← key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The square of the norm in the model space. -/
private theorem norm_sq_model (hV : IsL2Subspace V ν) (F : hV.Model) :
    ‖F‖ ^ 2 = ∫ x, ‖(hV.model.symm F : X → 𝕜) x‖ ^ 2 ∂ν := by
  have h : ((‖F‖ ^ 2 : ℝ) : 𝕜) = ((∫ x, ‖(hV.model.symm F : X → 𝕜) x‖ ^ 2 ∂ν : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, inner_model, ← integral_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [RCLike.mul_conj])
  exact_mod_cast h

/-- The coordinates of a sum in the model space, as functions. -/
private theorem model_symm_sum (hV : IsL2Subspace V ν) {ι : Type*} (s : Finset ι)
    (c : ι → 𝕜) (F : ι → hV.Model) (x : X) :
    (hV.model.symm (∑ i ∈ s, c i • F i) : X → 𝕜) x
      = ∑ i ∈ s, c i * (hV.model.symm (F i) : X → 𝕜) x := by
  simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Orthonormal bases -/

/-- An orthonormal basis of the model space gives an orthonormal basis of `V`. -/
private theorem isL2ONB_model (hV : IsL2Subspace V ν) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 hV.Model) :
    IsL2ONB V ν (fun i ↦ (hV.model.symm (b i) : X → 𝕜)) where
  mem i := (hV.model.symm (b i)).property
  integral_mul_conj i j := by
    rw [← inner_model, orthonormal_iff_ite.1 b.orthonormal]
    simp only [eq_comm]
  span f hf x := by
    have h := congrArg (fun F ↦ (hV.model.symm F : X → 𝕜) x) (b.sum_repr' (hV.model ⟨f, hf⟩))
    simp only [model_symm_sum, LinearEquiv.symm_apply_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_model, LinearEquiv.symm_apply_apply]

/-- `V` has an orthonormal basis with `dim V` elements. -/
theorem exists_isL2ONB (hV : IsL2Subspace V ν) :
    ∃ e : Fin (Module.finrank 𝕜 V) → X → 𝕜, IsL2ONB V ν e := by
  have := hV.finiteDimensional_model
  have hn : Module.finrank 𝕜 hV.Model = Module.finrank 𝕜 V := hV.model.finrank_eq.symm
  exact ⟨_, hV.isL2ONB_model ((stdOrthonormalBasis 𝕜 hV.Model).reindex (finCongr hn))⟩

/-- There is an orthonormal basis of `W` whose first elements are an orthonormal basis of
`V ≤ W`. -/
theorem exists_isL2ONB_sum (hW : IsL2Subspace W ν) (h : V ≤ W) :
    ∃ e : Fin (Module.finrank 𝕜 V) ⊕ Fin (Module.finrank 𝕜 W - Module.finrank 𝕜 V) → X → 𝕜,
      IsL2ONB W ν e ∧ IsL2ONB V ν (e ∘ Sum.inl) := by
  have hV := hW.mono h
  have := hW.finiteDimensional
  have := hW.finiteDimensional_model
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  have hle : Module.finrank 𝕜 V ≤ Module.finrank 𝕜 W := Submodule.finrank_mono h
  have hcard : Module.finrank 𝕜 hW.Model = Fintype.card
      (Fin (Module.finrank 𝕜 V) ⊕ Fin (Module.finrank 𝕜 W - Module.finrank 𝕜 V)) := by
    rw [← hW.model.finrank_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    lia
  let w : Fin (Module.finrank 𝕜 V) ⊕ Fin (Module.finrank 𝕜 W - Module.finrank 𝕜 V) → hW.Model :=
    Sum.elim (fun i ↦ hW.model ⟨e i, h (he.mem i)⟩) 0
  have hw : Orthonormal 𝕜 ((range Sum.inl).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [domRestrict_apply, w, Sum.elim_inl, inner_model, LinearEquiv.symm_apply_apply,
      he.integral_mul_conj]
    simp [Subtype.ext_iff, eq_comm]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨_, hW.isL2ONB_model b, ?_⟩
  have hbe : (fun i ↦ (hW.model.symm (b i) : X → 𝕜)) ∘ Sum.inl = e := by
    funext i
    simp [hb _ (mem_range_self i), w]
  rw [hbe]
  exact he

/-! ### Dual frames and dual bases -/

/-- **A dual frame.** If the functions `v a` of `V` satisfy the lower frame inequality with
constant `A > 0`, there are `g a ∈ V` with `f = ∑ ⟨f, v a⟩ g a` for `f ∈ V`, with
`‖g a‖² ≤ 1 / A` and `⟨g a, v a⟩` a real number of `[0, 1]`. -/
theorem exists_dual_frame (hV : IsL2Subspace V ν) {ι : Type*} [Fintype ι]
    {v : ι → X → 𝕜} (hv : ∀ a, v a ∈ V) {A : ℝ} (hA : 0 < A)
    (h : ∀ f ∈ V, A * ∫ x, ‖f x‖ ^ 2 ∂ν ≤ ∑ a, ‖∫ x, f x * conj (v a x) ∂ν‖ ^ 2) :
    ∃ g : ι → X → 𝕜, (∀ a, g a ∈ V) ∧ (∀ a, ∫ x, ‖g a x‖ ^ 2 ∂ν ≤ A⁻¹) ∧
      (∀ a, ∃ r : ℝ, ∫ x, g a x * conj (v a x) ∂ν = r ∧ 0 ≤ r ∧ r ≤ 1) ∧
        ∀ f ∈ V, ∀ x, f x = ∑ a, (∫ y, f y * conj (v a y) ∂ν) * g a x := by
  have := hV.finiteDimensional_model
  set w : ι → hV.Model := fun a ↦ hV.model ⟨v a, hv a⟩ with hwdef
  have hinner : ∀ (F : hV.Model) a,
      inner 𝕜 (w a) F = ∫ x, (hV.model.symm F : X → 𝕜) x * conj (v a x) ∂ν := fun F a ↦ by
    rw [inner_model, hwdef, LinearEquiv.symm_apply_apply]
  obtain ⟨g, hg1, hg2, hg3⟩ := AnalysisToolkit.exists_dual_frame (𝕜 := 𝕜) (x := w) hA fun F ↦ by
    simp only [hinner, norm_sq_model]
    exact h _ (hV.model.symm F).property
  refine ⟨fun a ↦ (hV.model.symm (g a) : X → 𝕜), fun a ↦ (hV.model.symm (g a)).property,
    fun a ↦ (hV.norm_sq_model (g a)).symm.trans_le (hg1 a), fun a ↦ ?_, fun f hf x ↦ ?_⟩
  · simp only [← hinner]
    exact hg2 a
  · have h1 := congrArg (fun F ↦ (hV.model.symm F : X → 𝕜) x) (hg3 (hV.model ⟨f, hf⟩))
    simp only [model_symm_sum, hinner, LinearEquiv.symm_apply_apply] at h1
    exact h1.symm

/-- **The dual basis of a Riesz sequence** of functions of `V`. If `A ∑ ‖c a‖² ≤ ‖∑ c a v a‖²` for
all `c`, with `0 < A`, there are `g a` in the span of the `v a`, biorthogonal to them, with
`‖∑ c a g a‖² ≤ A⁻¹ ∑ ‖c a‖²`. -/
theorem exists_dual_basis (hV : IsL2Subspace V ν) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → X → 𝕜} (hv : ∀ a, v a ∈ V) {A : ℝ} (hA : 0 < A)
    (h : ∀ c : ι → 𝕜, A * ∑ a, ‖c a‖ ^ 2 ≤ ∫ x, ‖∑ a, c a * v a x‖ ^ 2 ∂ν) :
    ∃ g : ι → X → 𝕜, (∀ a, g a ∈ Submodule.span 𝕜 (range v)) ∧
      (∀ a b, ∫ x, v b x * conj (g a x) ∂ν = if a = b then 1 else 0) ∧
        ∀ c : ι → 𝕜, ∫ x, ‖∑ a, c a * g a x‖ ^ 2 ∂ν ≤ A⁻¹ * ∑ a, ‖c a‖ ^ 2 := by
  set w : ι → hV.Model := fun a ↦ hV.model ⟨v a, hv a⟩ with hwdef
  have hw : ∀ a, (hV.model.symm (w a) : X → 𝕜) = v a := fun a ↦ by simp [hwdef]
  have hsum : ∀ c : ι → 𝕜, ‖∑ a, c a • w a‖ ^ 2 = ∫ x, ‖∑ a, c a * v a x‖ ^ 2 ∂ν := fun c ↦ by
    simp only [norm_sq_model, model_symm_sum, hw]
  obtain ⟨g, hg1, hg2, hg3⟩ := AnalysisToolkit.exists_dual_basis (𝕜 := 𝕜) (x := w) hA
    fun c ↦ by rw [hsum]; exact h c
  refine ⟨fun a ↦ (hV.model.symm (g a) : X → 𝕜), fun a ↦ ?_, fun a b ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 (hg1 a)
    refine (Submodule.mem_span_range_iff_exists_fun 𝕜).2 ⟨c, funext fun x ↦ ?_⟩
    simp only [← hc, model_symm_sum, hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · simpa only [inner_model, hw] using hg2 a b
  · simpa only [norm_sq_model, model_symm_sum] using hg3 c

end IsL2Subspace

/-! ### Identities in an orthonormal basis -/

namespace IsL2ONB

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → X → 𝕜}

/-- The elements of an orthonormal basis have norm one in `L²(ν)`. -/
theorem integral_norm_sq_eq_one (he : IsL2ONB V ν e) (i : ι) : ∫ x, ‖e i x‖ ^ 2 ∂ν = 1 := by
  have h : ((∫ x, ‖e i x‖ ^ 2 ∂ν : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
    have h0 := he.integral_mul_conj i i
    simp only [RCLike.mul_conj, ← RCLike.ofReal_pow, integral_ofReal, ite_eq_left] at h0
    rw [h0, RCLike.ofReal_one]
  exact_mod_cast h

/-- **Parseval's identity**: `∫ ‖f‖² = ∑ ‖∫ f conj (e i)‖²` for `f ∈ V`. -/
theorem integral_norm_sq (he : IsL2ONB V ν e) (hV : IsL2Subspace V ν) {f : X → 𝕜} (hf : f ∈ V) :
    ∫ x, ‖f x‖ ^ 2 ∂ν = ∑ i, ‖∫ x, f x * conj (e i x) ∂ν‖ ^ 2 := by
  set c := fun i ↦ ∫ y, f y * conj (e i y) ∂ν
  have h : ((∫ y, ‖f y‖ ^ 2 ∂ν : ℝ) : 𝕜) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : 𝕜) := by
    have h1 : (fun y ↦ ((‖f y‖ ^ 2 : ℝ) : 𝕜))
        = fun y ↦ ∑ i, conj (c i) * (f y * conj (e i y)) := by
      funext y
      rw [RCLike.ofReal_pow, ← RCLike.mul_conj]
      conv_lhs => arg 2; rw [he.span f hf y]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      ring
    rw [← integral_ofReal, h1,
      integral_finsetSum _ fun i _ ↦ (hV.integrable_mul_conj hf (he.mem i)).const_mul _,
      RCLike.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, RCLike.ofReal_pow, ← RCLike.conj_mul]
  exact_mod_cast h

/-- The reproducing kernel of `V` given by an orthonormal basis: `K x y = ∑ eᵢ x conj (eᵢ y)`. -/
theorem isReproducingKernel (he : IsL2ONB V ν e) (hV : IsL2Subspace V ν) :
    IsReproducingKernel V ν fun x y ↦ ∑ i, e i x * conj (e i y) := by
  refine ⟨fun x ↦ ?_, fun f hf x ↦ ?_⟩
  · have : (fun y ↦ conj (∑ i, e i x * conj (e i y))) = ∑ i, conj (e i x) • e i := by
      funext y; simp
    rw [this]
    exact V.sum_mem fun i _ ↦ V.smul_mem _ (he.mem i)
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum]
    · rw [he.span f hf x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← integral_const_mul]
      congr 1 with y
      ring
    · intro i _
      simp only [mul_assoc]
      refine ((hV.integrable_mul_conj hf (he.mem i)).congr (ae_of_all _ fun y ↦ ?_)).const_mul _
      exact mul_comm _ _

end IsL2ONB

/-! ### The reproducing kernel -/

namespace IsReproducingKernel

/-- The kernel in terms of an orthonormal basis: `K x y = ∑ eᵢ x conj (eᵢ y)`. -/
theorem eq_sum (hK : IsReproducingKernel V ν K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → X → 𝕜} (he : IsL2ONB V ν e) (x y : X) : K x y = ∑ i, e i x * conj (e i y) := by
  have h := he.span _ (hK.mem_conj x) y
  have hc : ∀ i, ∫ z, conj (K x z) * conj (e i z) ∂ν = conj (e i x) := fun i ↦ by
    simp only [← map_mul, integral_conj, hK.integral_eq _ (he.mem i)]
  simp only [hc] at h
  have h' := congrArg conj h
  simp only [RCLike.conj_conj, map_sum, map_mul] at h'
  exact h'

/-- The reproducing kernel is Hermitian: `K y x = conj (K x y)`. -/
theorem conj_symm (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) (x y : X) :
    conj (K x y) = K y x := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  rw [hK.eq_sum he, hK.eq_sum he, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, RCLike.conj_conj, mul_comm]

/-- A real reproducing kernel is symmetric. -/
theorem symm {V : Submodule ℝ (X → ℝ)} {K : X → X → ℝ} (hV : IsL2Subspace V ν)
    (hK : IsReproducingKernel V ν K) (x y : X) : K x y = K y x := by
  simpa using hK.conj_symm hV x y

/-- `x ↦ K x y` belongs to `V`. -/
theorem mem_left (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) (y : X) :
    (fun x ↦ K x y) ∈ V := by
  have : (fun x ↦ K x y) = fun x ↦ conj (K y x) := funext fun x ↦ (hK.conj_symm hV y x).symm
  exact this ▸ hK.mem_conj y

/-- For a real reproducing kernel, `K x` belongs to `V`. -/
theorem mem_apply {V : Submodule ℝ (X → ℝ)} {K : X → X → ℝ} (hK : IsReproducingKernel V ν K)
    (x : X) : K x ∈ V := by
  simpa using hK.mem_conj x

/-- A finite-dimensional subspace of `L²(ν)` has a reproducing kernel. -/
theorem _root_.AnalysisToolkit.IsL2Subspace.exists_isReproducingKernel (hV : IsL2Subspace V ν) :
    ∃ K, IsReproducingKernel V ν K := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  exact ⟨_, he.isReproducingKernel hV⟩

/-- The reproducing kernel is unique. -/
theorem unique (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K)
    (hK' : IsReproducingKernel V ν K') : K = K' := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  funext x y
  rw [hK.eq_sum he, hK'.eq_sum he]

/-- `K x x` is the square of the norm of `K x`, hence a nonnegative real number. -/
theorem diag_eq (hK : IsReproducingKernel V ν K) (x : X) :
    K x x = ((∫ y, ‖K x y‖ ^ 2 ∂ν : ℝ) : 𝕜) := by
  have h := hK.integral_eq _ (hK.mem_conj x) x
  simp only [RCLike.mul_conj, ← RCLike.ofReal_pow, integral_ofReal] at h
  simpa using (congrArg conj h).symm

/-- `K x x` is real. -/
theorem ofReal_re_diag (hK : IsReproducingKernel V ν K) (x : X) :
    (RCLike.re (K x x) : 𝕜) = K x x := by
  rw [hK.diag_eq, RCLike.ofReal_re]

/-- `re (K x x)` is the integral of `‖K x y‖²`. -/
theorem re_diag (hK : IsReproducingKernel V ν K) (x : X) :
    RCLike.re (K x x) = ∫ y, ‖K x y‖ ^ 2 ∂ν := by
  rw [hK.diag_eq, RCLike.ofReal_re]

/-- `K x x` is nonnegative. -/
theorem re_diag_nonneg (hK : IsReproducingKernel V ν K) (x : X) : 0 ≤ RCLike.re (K x x) := by
  rw [hK.re_diag]
  exact integral_nonneg fun y ↦ sq_nonneg _

/-- `K x x = ∑ ‖eᵢ x‖²` for an orthonormal basis `e`. -/
theorem re_diag_eq_sum (hK : IsReproducingKernel V ν K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → X → 𝕜} (he : IsL2ONB V ν e) (x : X) :
    RCLike.re (K x x) = ∑ i, ‖e i x‖ ^ 2 := by
  simp only [hK.eq_sum he, map_sum, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The extremal property of the kernel, the inequality: `‖f x‖² ≤ K x x ‖f‖²`. -/
theorem norm_apply_sq_le (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) {f : X → 𝕜}
    (hf : f ∈ V) (x : X) : ‖f x‖ ^ 2 ≤ RCLike.re (K x x) * ∫ y, ‖f y‖ ^ 2 ∂ν := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  set c := fun i ↦ ∫ y, f y * conj (e i y) ∂ν
  have hpars : ∫ y, ‖f y‖ ^ 2 ∂ν = ∑ i, ‖c i‖ ^ 2 := he.integral_norm_sq hV hf
  have h1 : ‖f x‖ ≤ √(∑ i, ‖e i x‖ ^ 2) * √(∑ i, ‖c i‖ ^ 2) := by
    rw [he.span f hf x]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hK.re_diag_eq_sum he, hpars]

/-- `‖K x y‖² ≤ K x x * K y y`. -/
theorem norm_sq_le (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) (x y : X) :
    ‖K x y‖ ^ 2 ≤ RCLike.re (K x x) * RCLike.re (K y y) := by
  have h := hK.norm_apply_sq_le hV (hK.mem_left hV y) x
  have h2 : ∫ z, ‖K z y‖ ^ 2 ∂ν = RCLike.re (K y y) := by
    rw [hK.re_diag]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [← hK.conj_symm hV y z,
      RCLike.norm_conj])
  rwa [h2] at h

/-- `K x x` is positive if some function of `V` does not vanish at `x`. -/
theorem re_diag_pos (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) {f : X → 𝕜}
    (hf : f ∈ V) {x : X} (hx : f x ≠ 0) : 0 < RCLike.re (K x x) := by
  refine (hK.re_diag_nonneg x).lt_of_ne fun h ↦ ?_
  have := hK.norm_apply_sq_le hV hf x
  rw [← h, zero_mul] at this
  exact (pow_pos (norm_pos_iff.2 hx) 2).not_ge this

/-- The extremal property of the kernel: if `V ≠ ⊥`, `K x x` is the maximum of `‖f x‖² / ‖f‖²`
over the nonzero `f ∈ V`. -/
theorem isGreatest_re_diag (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K)
    (hne : V ≠ ⊥) (x : X) :
    IsGreatest {t : ℝ | ∃ f ∈ V, f ≠ 0 ∧ t = ‖f x‖ ^ 2 / ∫ y, ‖f y‖ ^ 2 ∂ν}
      (RCLike.re (K x x)) := by
  rcases (hK.re_diag_nonneg x).eq_or_lt with h0 | hx
  · have hz : ∀ f ∈ V, f x = 0 := fun f hf ↦ by
      by_contra hfx
      exact (hK.re_diag_pos hV hf hfx).ne h0
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff V).1 hne
    refine ⟨⟨f, hf, hf0, by simp [hz f hf, ← h0]⟩, ?_⟩
    rintro t ⟨g, hg, -, rfl⟩
    simp [hz g hg, ← h0]
  refine ⟨⟨fun y ↦ K y x, hK.mem_left hV x, fun h ↦ ?_, ?_⟩, ?_⟩
  · simp [show K x x = 0 from congrFun h x] at hx
  · have h2 : ∫ y, ‖K y x‖ ^ 2 ∂ν = RCLike.re (K x x) := by
      rw [hK.re_diag]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [← hK.conj_symm hV x z,
        RCLike.norm_conj])
    have h3 : ‖K x x‖ = RCLike.re (K x x) := by
      conv_lhs => rw [← hK.ofReal_re_diag x]
      rw [RCLike.norm_ofReal, abs_of_pos hx]
    rw [h2, h3, sq, mul_div_cancel_right₀ _ hx.ne']
  · rintro t ⟨f, hf, h0, rfl⟩
    rw [div_le_iff₀ (hV.integral_norm_sq_pos hf h0)]
    exact hK.norm_apply_sq_le hV hf x

/-- `x ↦ K x x` is integrable. -/
theorem integrable_re_diag (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) :
    Integrable (fun x ↦ RCLike.re (K x x)) ν := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  simp only [hK.re_diag_eq_sum he]
  exact integrable_finsetSum _ fun i _ ↦ (hV.memLp _ (he.mem i)).integrable_norm_pow two_ne_zero

/-- The integral of `K x x` is the dimension of `V`. -/
theorem integral_re_diag (hV : IsL2Subspace V ν) (hK : IsReproducingKernel V ν K) :
    ∫ x, RCLike.re (K x x) ∂ν = Module.finrank 𝕜 V := by
  obtain ⟨e, he⟩ := hV.exists_isL2ONB
  simp only [hK.re_diag_eq_sum he]
  rw [integral_finsetSum _ fun i _ ↦ (hV.memLp _ (he.mem i)).integrable_norm_pow two_ne_zero]
  simp [he.integral_norm_sq_eq_one]

/-- Comparison of kernels: a larger space with a smaller norm has a larger kernel on the diagonal.
If `V ≤ W` and `‖f‖²_{ν'} ≤ C ‖f‖²_ν` on `V`, then `K_V x x ≤ C K_W x x`. -/
theorem re_diag_le_mul (hV : IsL2Subspace V ν) (hW : IsL2Subspace W ν')
    (hK : IsReproducingKernel V ν K) (hK' : IsReproducingKernel W ν' K') (h : V ≤ W) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ f ∈ V, ∫ x, ‖f x‖ ^ 2 ∂ν' ≤ C * ∫ x, ‖f x‖ ^ 2 ∂ν) (x : X) :
    RCLike.re (K x x) ≤ C * RCLike.re (K' x x) := by
  rcases (hK.re_diag_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC0 (hK'.re_diag_nonneg x)
  refine le_of_mul_le_mul_right ?_ h0
  have hmem := hK.mem_left hV x
  have h2 : ∫ y, ‖K y x‖ ^ 2 ∂ν = RCLike.re (K x x) := by
    rw [hK.re_diag]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [← hK.conj_symm hV x z,
      RCLike.norm_conj])
  have h3 : ‖K x x‖ = RCLike.re (K x x) := by
    conv_lhs => rw [← hK.ofReal_re_diag x]
    rw [RCLike.norm_ofReal, abs_of_pos h0]
  calc RCLike.re (K x x) * RCLike.re (K x x) = ‖K x x‖ ^ 2 := by rw [h3, sq]
    _ ≤ RCLike.re (K' x x) * ∫ y, ‖K y x‖ ^ 2 ∂ν' := hK'.norm_apply_sq_le hW (h hmem) x
    _ ≤ RCLike.re (K' x x) * (C * ∫ y, ‖K y x‖ ^ 2 ∂ν) :=
      mul_le_mul_of_nonneg_left (hC _ hmem) (hK'.re_diag_nonneg x)
    _ = C * RCLike.re (K' x x) * RCLike.re (K x x) := by rw [h2]; ring

end IsReproducingKernel

/-- On a compact space with a finite measure that is positive on the open sets, a finite-dimensional
space of continuous functions, seen as a space of functions, is a subspace of `L²`. -/
theorem isL2Subspace_map_coeFn [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] (V : Submodule 𝕜 C(X, 𝕜))
    [FiniteDimensional 𝕜 V] : IsL2Subspace (V.map (FunLike.coeLinearMap 𝕜 C(X, 𝕜))) ν := by
  refine ⟨inferInstance, fun f hf ↦ ?_, fun f hf h ↦ ?_⟩
  · obtain ⟨Q, -, rfl⟩ := Submodule.mem_map.1 hf
    exact (map_continuous Q).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Q, -, rfl⟩ := Submodule.mem_map.1 hf
    exact (Continuous.ae_eq_iff_eq _ (map_continuous Q) continuous_const).1 h

end AnalysisToolkit
