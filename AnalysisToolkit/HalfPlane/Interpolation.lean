/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.PseudoHyperbolic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Interpolation by bounded holomorphic functions in the upper half-plane

A family `Z : ι → ℂ` of points of the upper half-plane is interpolating for `H^∞` if for each
bounded family `w` of complex numbers there is a bounded holomorphic function `f` in the upper
half-plane with `f(z_j) = w_j` for all `j`.

## Main definitions

* `IsHInftyInterpolating Z`: the property above.
* `hInftyInterpConst Z`, in `ℝ≥0∞`: the constant of interpolation `M(Z)`, the smallest `C` such that
  every problem with `|w_j| ≤ 1` has a solution with `|f| ≤ C`.

## Main results

* `exists_interpolation_of_hInftyInterpConst_ne_top`: the constant is attained.
* `hInftyInterpConst_lt_top_iff`: `M(Z) < ∞` if and only if `Z` is interpolating.
* `IsHInftyInterpolating.injective`: the points of an interpolating family are distinct.

The characterization by the points of `Z` is in `AnalysisToolkit.HalfPlane.InterpolationTheorem`.

**Provenance.** `InterpolationConstant/{Defs, HalfPlane, Constant}.lean` of MR2036925 (same author,
Apache-2.0). Changes: no assumption that the points are distinct; the normal families argument is
stated for an open set.
-/

@[expose] public noncomputable section

open Complex Filter Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped BoundedContinuousFunction ENNReal Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ}

/-- `Z` is an interpolating family for the bounded holomorphic functions of the upper half-plane:
for each bounded family `w` of complex numbers the problem `f(z_j) = w_j` has a bounded holomorphic
solution `f`. -/
def IsHInftyInterpolating (Z : ι → ℂ) : Prop :=
  ∀ w : ι → ℂ, (∃ K : ℝ, ∀ j, ‖w j‖ ≤ K) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∃ C : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) ∧ ∀ j, f (Z j) = w j

/-- The constant of interpolation `M(Z)`: the smallest `C` such that every problem `f(z_j) = w_j`
with `|w_j| ≤ 1` has a holomorphic solution with `|f| ≤ C` in the upper half-plane; `∞` if there is
no such `C`. -/
def hInftyInterpConst (Z : ι → ℂ) : ℝ≥0∞ :=
  sInf {C | ∀ w : ι → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ₑ ≤ C) ∧ ∀ j, f (Z j) = w j}

/-- The points of an interpolating family are distinct. -/
theorem IsHInftyInterpolating.injective (h : IsHInftyInterpolating Z) : Function.Injective Z := by
  classical
  intro j k hjk
  by_contra hne
  obtain ⟨f, -, -, hf⟩ := h (fun i ↦ if i = j then 1 else 0) ⟨1, fun i ↦ by
    split_ifs <;> simp⟩
  have h1 := hf j
  rw [hjk, hf k] at h1
  simp [Ne.symm hne] at h1

/-- `M(Z) ≤ C` if every problem `f(z_j) = w_j` with `|w_j| ≤ 1` has a holomorphic solution with
`|f| ≤ C` in the upper half-plane. -/
theorem hInftyInterpConst_le {C : ℝ≥0∞} (h : ∀ w : ι → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ₑ ≤ C) ∧ ∀ j, f (Z j) = w j) : hInftyInterpConst Z ≤ C :=
  sInf_le h

/-- `1 ≤ M(Z)` for a nonempty family of points of the upper half-plane. -/
theorem one_le_hInftyInterpConst [Nonempty ι] (hZ : ∀ j, 0 < (Z j).im) :
    1 ≤ hInftyInterpConst Z := by
  refine le_sInf fun C hC ↦ ?_
  obtain ⟨f, -, h2, h3⟩ := hC (fun _ ↦ 1) (by simp)
  simpa [h3] using h2 _ (hZ (Classical.arbitrary ι))

/-- Montel's theorem for a uniformly bounded sequence: holomorphic functions `f n` on an open set
with `|f n| ≤ C` have a subsequence that converges locally uniformly to a holomorphic function
bounded by `C`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_norm_le {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℕ → ℂ → ℂ} {C : ℝ} (hf : ∀ n, DifferentiableOn ℂ (f n) Ω)
    (hC : ∀ n, ∀ z ∈ Ω, ‖f n z‖ ≤ C) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ F Ω ∧ (∀ z ∈ Ω, ‖F z‖ ≤ C) ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) F atTop Ω := by
  obtain ⟨φ, g, h1, h2, h3⟩ := TauCeti.montel hΩ hf
    (TauCeti.isLocallyBoundedOn_def.2 fun K hK _ ↦ ⟨C, fun n z hz ↦ hC n z (hK hz)⟩)
  exact ⟨g, φ, h1, h2, fun z hz ↦ le_of_tendsto (h3.tendsto_at hz).norm
    (.of_forall fun n ↦ hC _ z hz), h3⟩

/-- The case `K = 1` of `exists_interpolation_of_hInftyInterpConst_ne_top`, by normal families. -/
private theorem exists_interpolation_of_norm_le_one (hZ : ∀ j, 0 < (Z j).im)
    (hM : hInftyInterpConst Z ≠ ∞) {w : ι → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (hInftyInterpConst Z).toReal) ∧ ∀ j, f (Z j) = w j := by
  have : ∀ n : ℕ, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (hInftyInterpConst Z).toReal + 1 / (n + 1)) ∧
      ∀ j, f (Z j) = w j := by
    intro n
    have hlt : hInftyInterpConst Z < hInftyInterpConst Z + ENNReal.ofReal (1 / (n + 1)) :=
      ENNReal.lt_add_right hM
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / (n + 1))).ne'
    obtain ⟨C, hC, hCl⟩ := sInf_lt_iff.1 hlt
    obtain ⟨f, h1, h2, h3⟩ := hC w hw
    refine ⟨f, h1, fun z hz ↦ ?_, h3⟩
    have := ENNReal.toReal_mono (by finiteness) ((h2 z hz).trans hCl.le)
    rwa [toReal_eNorm, ENNReal.toReal_add hM (by finiteness),
      ENNReal.toReal_ofReal (by positivity)] at this
  choose f h1 h2 h3 using this
  obtain ⟨F, φ, hφ, hF, -, hlim⟩ := exists_subseq_tendstoLocallyUniformlyOn_of_norm_le
    isOpen_upperHalfPlaneSet (C := (hInftyInterpConst Z).toReal + 1) h1
    fun n z hz ↦ (h2 n z hz).trans (by
      gcongr
      exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity))
  refine ⟨F, hF, fun z hz ↦ ?_, fun j ↦ ?_⟩
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using le_of_tendsto_of_tendsto' (hlim.tendsto_at hz).norm (this.const_add _)
      fun n ↦ h2 _ z hz
  · refine tendsto_nhds_unique (hlim.tendsto_at (hZ j)) ?_
    simp [h3]

/-- An interpolating family has a finite constant of interpolation (open mapping theorem applied to
the restriction map on bounded holomorphic functions). -/
private theorem hInftyInterpConst_lt_top_of_isHInftyInterpolating (hZ : ∀ j, 0 < (Z j).im)
    (h : IsHInftyInterpolating Z) : hInftyInterpConst Z < ∞ := by
  let U : TopologicalSpace.Opens ℂ := ⟨upperHalfPlaneSet, isOpen_upperHalfPlaneSet⟩
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let z : C(ι, U) := ⟨fun j ↦ ⟨Z j, hZ j⟩, continuous_of_discreteTopology⟩
  let T : TauCeti.boundedHolomorphicFunctions ℂ U →L[ℂ] ι →ᵇ ℂ :=
    (LinearMap.mkContinuous
      { toFun := fun f ↦ (f : U →ᵇ ℂ).compContinuous z
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 (fun f ↦ by
          rw [one_mul]
          exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun j ↦
            BoundedContinuousFunction.norm_coe_le_norm (f : U →ᵇ ℂ) _))
  have hs : Function.Surjective T := by
    intro w
    obtain ⟨f, hf, ⟨C, hC⟩, hw⟩ := h w ⟨‖w‖, w.norm_coe_le_norm⟩
    exact ⟨TauCeti.BoundedHolomorphicFunctions.of U f hf C hC,
      BoundedContinuousFunction.ext fun j ↦
        (TauCeti.BoundedHolomorphicFunctions.of_apply f hf C hC (z j)).trans (hw j)⟩
  obtain ⟨C, hC, hp⟩ := T.exists_preimage_norm_le hs
  refine lt_of_le_of_lt (hInftyInterpConst_le (C := ENNReal.ofReal C) fun w hw ↦ ?_)
    ENNReal.ofReal_lt_top
  let w' : ι →ᵇ ℂ := .ofNormedAddCommGroup w continuous_of_discreteTopology 1 hw
  obtain ⟨F, hF, hn⟩ := hp w'
  have hw' : ‖w'‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 hw
  refine ⟨TauCeti.BoundedHolomorphicFunctions.extend F,
    TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend F, fun ζ _ ↦ ?_, fun j ↦ ?_⟩
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le F ζ).trans
        (hn.trans (mul_le_of_le_one_right hC.le hw')))
  · have := congrArg (fun q : ι →ᵇ ℂ ↦ q j) hF
    exact (TauCeti.BoundedHolomorphicFunctions.extend_apply F (z j)).trans this

/-- The constant of interpolation is attained: if `M(Z) < ∞`, every problem `f(z_j) = w_j` with
`|w_j| ≤ K` has a holomorphic solution with `|f| ≤ M(Z) K` in the upper half-plane. -/
theorem exists_interpolation_of_hInftyInterpConst_ne_top (hZ : ∀ j, 0 < (Z j).im)
    (hM : hInftyInterpConst Z ≠ ∞) {w : ι → ℂ} {K : ℝ} (hw : ∀ j, ‖w j‖ ≤ K) (hK : 0 ≤ K) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (hInftyInterpConst Z).toReal * K) ∧
      ∀ j, f (Z j) = w j := by
  rcases hK.eq_or_lt with rfl | hK'
  · exact ⟨0, differentiableOn_const 0, by simp, fun j ↦ (norm_le_zero_iff.1 (hw j)).symm⟩
  have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK'.ne'
  have hnK : ‖(K : ℂ)‖ = K := by rw [norm_real, Real.norm_of_nonneg hK]
  have hv : ∀ j, ‖w j / K‖ ≤ 1 := fun j ↦ by
    rw [norm_div, hnK]
    exact div_le_one_of_le₀ (hw j) hK
  obtain ⟨f, hf, hfC, hfZ⟩ := exists_interpolation_of_norm_le_one hZ hM hv
  refine ⟨fun z ↦ K * f z, hf.const_mul _, fun z hz ↦ ?_, fun j ↦ ?_⟩
  · rw [norm_mul, hnK, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfC z hz) hK
  · simp only [hfZ, mul_div_cancel₀ _ hKc]

/-- `M(Z) < ∞` if and only if `Z` is an interpolating family for the bounded holomorphic functions
of the upper half-plane (open mapping theorem). -/
theorem hInftyInterpConst_lt_top_iff (hZ : ∀ j, 0 < (Z j).im) :
    hInftyInterpConst Z < ∞ ↔ IsHInftyInterpolating Z := by
  refine ⟨fun h w ⟨K, hK⟩ ↦ ?_, hInftyInterpConst_lt_top_of_isHInftyInterpolating hZ⟩
  obtain ⟨f, hf, hfC, hfZ⟩ := exists_interpolation_of_hInftyInterpConst_ne_top hZ h.ne
    (fun j ↦ (hK j).trans (le_max_left K 0)) (le_max_right K 0)
  exact ⟨f, hf, ⟨_, hfC⟩, hfZ⟩

end AnalysisToolkit
