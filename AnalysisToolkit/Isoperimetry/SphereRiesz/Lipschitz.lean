/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Isoperimetry.SphereRiesz.Defs
public import AnalysisToolkit.Isoperimetry.SphereRiesz.Compactness
import AnalysisToolkit.Isoperimetry.SphereRiesz.Density
import AnalysisToolkit.Sphere.Euclidean.Geodesic

/-!
# Riesz's inequality on the sphere for Lipschitz functions

By two-point symmetrization and the theorem of Arzelà and Ascoli: among the pairs of equimeasurable
Lipschitz functions that do not decrease the functional, the one nearest to the pair of the
rearrangements is that pair.

## Main results

* `integral_mul_mul_le_of_lipschitzWith`: the inequality for Lipschitz functions.

**Provenance.** `ConcStab/Riesz/Main.lean` of MR4895872 (same author, Apache-2.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace AnalysisToolkit.SphereRiesz

variable {d : ℕ}

/-- A rearrangement with nonnegative real values decreases with the distance to the pole. -/
theorem anti_of_isSymmRearrangement {e : Sph d} {f : Sph d → ℝ≥0∞} {f' : Sph d → ℝ}
    (hfs : IsSymmRearrangement e f fun x ↦ ENNReal.ofReal (f' x)) (hfs0 : ∀ x, 0 ≤ f' x) :
    ∀ x y, dist x e ≤ dist y e → f' y ≤ f' x :=
  fun x y h ↦ (ENNReal.ofReal_le_ofReal_iff (hfs0 x)).1 (hfs.anti x y h)

/-- A nonnegative function is measurable if its values in `ℝ≥0∞` are. -/
theorem measurable_of_ofReal {α : Type*} [MeasurableSpace α] {a : α → ℝ}
    (h : Measurable fun x ↦ ENNReal.ofReal (a x)) (h0 : ∀ x, 0 ≤ a x) : Measurable a := by
  simpa only [ENNReal.toReal_ofReal (h0 _)] using h.ennreal_toReal

/-- The superlevel sets of two nonnegative real functions, from those of the functions with values
in `ℝ≥0∞`. -/
theorem superlevel_of_ofReal {f g : Sph d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : ∀ t, normSphereMeasure d {x | t < ENNReal.ofReal (f x)} =
      normSphereMeasure d {x | t < ENNReal.ofReal (g x)}) (t : ℝ) :
    normSphereMeasure d {x | t < f x} = normSphereMeasure d {x | t < g x} := by
  rcases lt_or_ge t 0 with ht | ht
  · have : ∀ a : Sph d → ℝ, (∀ x, 0 ≤ a x) → {x | t < a x} = univ := fun a ha ↦
      eq_univ_of_forall fun x ↦ ht.trans_le (ha x)
    rw [this f hf0, this g hg0]
  · have : ∀ a : Sph d → ℝ, {x | ENNReal.ofReal t < ENNReal.ofReal (a x)} = {x | t < a x} :=
      fun a ↦ by
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
    simpa only [this] using h (ENNReal.ofReal t)

/-- An antitone kernel of the distance is a bounded measurable function of the two points. -/
theorem exists_kernel {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∃ (W : Sph d × Sph d → ℝ) (C : ℝ), Measurable W ∧ (∀ z, ‖W z‖ ≤ C) ∧
      ∀ a b : Sph d → ℝ, Measurable a → Measurable b → (∃ A, ∀ x, ‖a x‖ ≤ A) →
        (∃ B, ∀ x, ‖b x‖ ≤ B) →
        ∫ x, ∫ y, a x * b y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d =
          pairing W a b := by
  set ψ : ℝ → ℝ := fun t ↦ φ (max t 0) with hψ
  have hψa : Antitone ψ := fun a b hab ↦
    hφ (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hWm : Measurable fun z : Sph d × Sph d ↦ ψ (dist z.1 z.2) :=
    hψa.measurable.comp measurable_dist
  have hWb : ∀ z : Sph d × Sph d, ‖ψ (dist z.1 z.2)‖ ≤ max ‖ψ 2‖ ‖ψ 0‖ := fun z ↦
    abs_le_max_abs_abs (hψa (sphere_dist_le_two z.1 z.2)) (hψa dist_nonneg)
  refine ⟨_, _, hWm, hWb, fun a b ha hb ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have h : ∀ x y : Sph d, φ (dist x y) = ψ (dist x y) := fun x y ↦ by
    simp only [hψ, max_eq_left dist_nonneg]
  simp only [h]
  exact integral_integral (integrable_pairing hWm ha hb hWb hA hB)

/-- A nonnegative Lipschitz function belongs to its class. -/
private theorem mem_lawClass_self {f : Sph d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hf0 : ∀ x, 0 ≤ f x) :
    BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩ ∈
      lawClass K (.mkOfCompact ⟨f, hf.continuous⟩) := by
  refine ⟨hf, fun x ↦ ⟨hf0 x, ?_⟩, fun _ ↦ rfl⟩
  exact (le_abs_self _).trans
    ((BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩).norm_coe_le_norm x)

/-- The members of the class of `f` have the superlevel sets of a rearrangement of `f`. -/
private theorem superlevel_of_mem_lawClass {e : Sph d} {f f' : Sph d → ℝ} {K : ℝ≥0}
    {h : Sph d →ᵇ ℝ} {hc : Continuous f}
    (hh : h ∈ lawClass K (.mkOfCompact ⟨f, hc⟩)) (hf : LipschitzWith K f)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (f' x))
    (hf0 : ∀ x, 0 ≤ f x) (hfs0 : ∀ x, 0 ≤ f' x) (t : ℝ) :
    normSphereMeasure d {x | t < f' x} = normSphereMeasure d {x | t < h x} := by
  have hm := hf.continuous.measurable
  rw [superlevel_of_ofReal hfs0 hf0 hfs.measure_eq]
  exact ((map_eq_iff_superlevel h.continuous.measurable hm).1
    (map_eq_of_integral_comp h.continuous.measurable hm hh.2.2) t).symm

/-- The classes are invariant under polarization. -/
private theorem exists_spherePolarize_mem_lawClass (v : Sph d) {K : ℝ≥0} {f h : Sph d →ᵇ ℝ}
    (hh : h ∈ lawClass K f) :
    ∃ h' ∈ lawClass K f, ⇑h' = spherePolarize v h := by
  have hL := lipschitzWith_spherePolarize v hh.1
  refine ⟨.mkOfCompact ⟨_, hL.continuous⟩, ⟨hL, fun x ↦ ?_, fun φ ↦ ?_⟩, rfl⟩
  · change spherePolarize v h x ∈ Icc 0 ‖f‖
    unfold spherePolarize
    split_ifs
    · rcases max_choice (h x) (h (sphereReflect v x)) with e | e <;> rw [e] <;> exact hh.2.1 _
    · rcases min_choice (h x) (h (sphereReflect v x)) with e | e <;> rw [e] <;> exact hh.2.1 _
  · have hm := h.continuous.measurable
    have hm' := hL.continuous.measurable
    have hmap := (map_eq_iff_superlevel hm' hm).2 (measure_lt_spherePolarize v hm)
    have h1 := integral_map (μ := normSphereMeasure d) hm'.aemeasurable
      (φ.continuous.aestronglyMeasurable)
    have h2 := integral_map (μ := normSphereMeasure d) hm.aemeasurable
      (φ.continuous.aestronglyMeasurable)
    rw [hmap, h2] at h1
    exact h1.symm.trans (hh.2.2 φ)

/-- Among the pairs of the classes of `f` and `g` that do not decrease the bilinear form, one that
is nearest to the pair of the rearrangements is that pair. -/
private theorem exists_lawClass_ae_eq (hd : 1 ≤ d) {e : Sph d} {f g f' g' : Sph d → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (f' x))
    (hgs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (g x)) fun x ↦ ENNReal.ofReal (g' x))
    (hfs0 : ∀ x, 0 ≤ f' x) (hgs0 : ∀ x, 0 ≤ g' x) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0))
    {W : Sph d × Sph d → ℝ} {C : ℝ} (hWm : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ C)
    (hW : ∀ a b : Sph d → ℝ, Measurable a → Measurable b → (∃ A, ∀ x, ‖a x‖ ≤ A) →
      (∃ B, ∀ x, ‖b x‖ ≤ B) →
      ∫ x, ∫ y, a x * b y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d =
        pairing W a b) :
    ∃ h k : Sph d →ᵇ ℝ, pairing W f g ≤ pairing W h k ∧ h =ᵐ[normSphereMeasure d] f' ∧
      k =ᵐ[normSphereMeasure d] g' := by
  have hfa := anti_of_isSymmRearrangement hfs hfs0
  have hga := anti_of_isSymmRearrangement hgs hgs0
  obtain ⟨hfsm, _, hfb⟩ := measurable_and_bounded_of_anti hfa
  obtain ⟨hgsm, _, hgb⟩ := measurable_and_bounded_of_anti hga
  set f0 : Sph d →ᵇ ℝ := .mkOfCompact ⟨f, hf.continuous⟩
  set g0 : Sph d →ᵇ ℝ := .mkOfCompact ⟨g, hg.continuous⟩
  set T := (lawClass K f0 ×ˢ lawClass K g0) ∩ {p | pairing W f0 g0 ≤ pairing W p.1 p.2}
  have hTc : IsCompact T := ((isCompact_lawClass K f0).prod (isCompact_lawClass K g0)).inter_right
    (isClosed_le continuous_const (continuous_pairing hWm hWb))
  set D : (Sph d →ᵇ ℝ) × (Sph d →ᵇ ℝ) → ℝ := fun p ↦
    (∫ x, (p.1 x - f' x) ^ 2 ∂normSphereMeasure d) +
      ∫ x, (p.2 x - g' x) ^ 2 ∂normSphereMeasure d with hD
  have hDc : Continuous D :=
    ((continuous_integral_sub_sq hfsm hfb).comp continuous_fst).add
      ((continuous_integral_sub_sq hgsm hgb).comp continuous_snd)
  obtain ⟨⟨h, k⟩, ⟨⟨hh, hk⟩, hJ⟩, hmin⟩ :=
    hTc.exists_isMinOn ⟨(f0, g0), ⟨mem_lawClass_self hf hf0, mem_lawClass_self hg hg0⟩,
      show pairing W f0 g0 ≤ pairing W f0 g0 from le_refl _⟩ hDc.continuousOn
  have hhs := superlevel_of_mem_lawClass hh hf hfs hf0 hfs0
  have hks := superlevel_of_mem_lawClass hk hg hgs hg0 hgs0
  -- a minimizer is the pair of the rearrangements
  refine ⟨h, k, hJ, ?_⟩
  by_contra hne
  obtain ⟨v, -, hlt⟩ : ∃ v : Sph d,
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) ∧
      (∫ x, (spherePolarize v h x - f' x) ^ 2 ∂normSphereMeasure d) +
        (∫ x, (spherePolarize v k x - g' x) ^ 2 ∂normSphereMeasure d) < D (h, k) := by
    rcases not_and_or.1 hne with hne | hne
    · obtain ⟨v, hv, hlt⟩ := exists_integral_sub_sq_spherePolarize_lt hd h.continuous hfa hhs hne
      exact ⟨v, hv, add_lt_add_of_lt_of_le hlt
        (integral_sub_sq_spherePolarize_le hv k.continuous hga)⟩
    · obtain ⟨v, hv, hlt⟩ := exists_integral_sub_sq_spherePolarize_lt hd k.continuous hga hks hne
      exact ⟨v, hv, add_lt_add_of_le_of_lt
        (integral_sub_sq_spherePolarize_le hv h.continuous hfa) hlt⟩
  obtain ⟨h', hh', e1⟩ := exists_spherePolarize_mem_lawClass v hh
  obtain ⟨k', hk', e2⟩ := exists_spherePolarize_mem_lawClass v hk
  have hJ' : pairing W h k ≤ pairing W h' k' := by
    have h2 := integral_le_integral_spherePolarize v h.continuous k.continuous hφ
    rw [← e1, ← e2, hW _ _ h.continuous.measurable k.continuous.measurable
        ⟨_, h.norm_coe_le_norm⟩ ⟨_, k.norm_coe_le_norm⟩,
      hW _ _ h'.continuous.measurable k'.continuous.measurable
        ⟨_, h'.norm_coe_le_norm⟩ ⟨_, k'.norm_coe_le_norm⟩] at h2
    exact h2
  have hmem : (h', k') ∈ T := ⟨⟨hh', hk'⟩, le_trans hJ hJ'⟩
  have := isMinOn_iff.1 hmin _ hmem
  refine hlt.not_ge (this.trans_eq ?_)
  simp only [hD, e1, e2]

/-- The Riesz inequality for Lipschitz functions and a kernel with real values. -/
theorem integral_mul_mul_le_of_lipschitzWith (hd : 1 ≤ d) {e : Sph d} {f g f' g' : Sph d → ℝ} {K :
    NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (f' x))
    (hgs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (g x)) fun x ↦ ENNReal.ofReal (g' x))
    (hfs0 : ∀ x, 0 ≤ f' x) (hgs0 : ∀ x, 0 ≤ g' x)
    {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∫ x, ∫ y, f x * g y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d ≤
      ∫ x, ∫ y, f' x * g' y * φ (dist x y) ∂normSphereMeasure d ∂normSphereMeasure d := by
  have hfa := anti_of_isSymmRearrangement hfs hfs0
  have hga := anti_of_isSymmRearrangement hgs hgs0
  obtain ⟨hfsm, _, hfb⟩ := measurable_and_bounded_of_anti hfa
  obtain ⟨hgsm, _, hgb⟩ := measurable_and_bounded_of_anti hga
  obtain ⟨W, C, hWm, hWb, hW⟩ := exists_kernel (d := d) hφ
  obtain ⟨h, k, hJ, hae₁, hae₂⟩ :=
    exists_lawClass_ae_eq hd hf hg hf0 hg0 hfs hgs hfs0 hgs0 hφ hWm hWb hW
  have hfb' := hf.continuous.bounded_above_of_compact_support (.of_compactSpace f)
  have hgb' := hg.continuous.bounded_above_of_compact_support (.of_compactSpace g)
  rw [hW f g hf.continuous.measurable hg.continuous.measurable hfb' hgb',
    hW f' g' hfsm hgsm ⟨_, hfb⟩ ⟨_, hgb⟩]
  refine le_trans hJ (le_of_eq (integral_congr_ae ?_))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hae₁,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hae₂] with z h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]

end AnalysisToolkit.SphereRiesz
