/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The separable equation `g' = -h(g) / (c g)`

It is the equation satisfied by the smallest possible distribution function in a comparison theorem
for functions with `Δu ≥ -c`, `h` being an isoperimetric profile. The equation is separable: `∫ y /
h(y) dy` between two values of a solution is the time between them, divided by `c`. Since this
primitive increases strictly, a solution decreases, it is determined by one value, and it is
obtained by inverting the primitive.

## Main definitions

* `AnalysisToolkit.RiemannianManifold.massInterval v`: the real numbers `x` with `0 < x < v`, for
  `v ∈ [0, ∞]`.
* `AnalysisToolkit.RiemannianManifold.IsRegularProfile v h`: `h` is continuous and positive on
  `massInterval v`, and `h(v) = 0` if `v` is finite.
* `AnalysisToolkit.RiemannianManifold.IsProfileSolution h c g s`: `g' = -h(g) / (c g)` on `s`.

## Main results

* `AnalysisToolkit.RiemannianManifold.IsProfileSolution.integral_eq`, `.strictAntiOn`, `.eqOn`,
  `.surjOn`.
* `AnalysisToolkit.RiemannianManifold.exists_isProfileSolution`: existence of the solution of the
  backward problem on `[s, t]`.
* `AnalysisToolkit.RiemannianManifold.IsRegularProfile.exists_le_integral_div`: if
  `h x ≤ C (v - x)` near `v`, the integral of `y / h(y)` diverges at `v`.

**Provenance.** MR4929479, `Monotonicity/ODE.lean`. The regularity of `h` is now the predicate
`IsRegularProfile`, which asks for continuity only; the two lemmas on the primitive are
renamed, and a lemma on the derivative of an inverse function is separated from the existence proof.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

/-- The real numbers `x` with `0 < x < V`, for `V ∈ [0, ∞]` (in the applications the total volume).
-/
def massInterval (V : ℝ≥0∞) : Set ℝ := {x | 0 < x ∧ ENNReal.ofReal x < V}

/-- `h` is a regular profile on `(0, v)`, `v ∈ [0, ∞]`: it is continuous and positive there, and
`h v.toReal = 0` if `v` is finite. These are the hypotheses on an isoperimetric profile, `v` being
the total volume. -/
structure IsRegularProfile (v : ℝ≥0∞) (h : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn h (massInterval v)
  pos : ∀ x ∈ massInterval v, 0 < h x
  eq_zero : v ≠ ⊤ → h v.toReal = 0

/-! ### The differential equation -/

/-- `g` solves on `s` the differential equation `g' = -h(g) / (c g)`: at every `t ∈ s` it has this
derivative within `s`, so that at the end points of an interval the derivative is one-sided. With
the convention `x / 0 = 0` the constant `0` is a solution, and for `c = 0` the solutions on an
interval are the constants; the results below assume values in `massInterval v`. -/
def IsProfileSolution (h : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt g (-(h (g t) / (c * g t))) s t

variable {h : ℝ → ℝ} {c : ℝ} {V : ℝ≥0∞}

/-- The interval `(0, V)` is order connected. -/
lemma ordConnected_massInterval (V : ℝ≥0∞) : (massInterval V).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ⟨hx.1.trans_le hz.1, ?_⟩⟩
  exact (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy.2

/-- The interval `(0, V)` is open. -/
lemma isOpen_massInterval (V : ℝ≥0∞) : IsOpen (massInterval V) :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)

/-- The weight `y / h(y)` is continuous on `(0, V)`. -/
lemma continuousOn_id_div (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) :
    ContinuousOn (fun y ↦ y / h y) (massInterval V) :=
  continuousOn_id.div hh fun x hx ↦ (hpos x hx).ne'

/-- The weight `y / h(y)` is integrable between two points of `(0, V)`. -/
private lemma intervalIntegrable_id_div (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a b : ℝ} (ha : a ∈ massInterval V)
    (hb : b ∈ massInterval V) : IntervalIntegrable (fun y ↦ y / h y) volume a b :=
  ((continuousOn_id_div hh hpos).mono
    ((ordConnected_massInterval _).uIcc_subset ha hb)).intervalIntegrable

/-- The derivative of `z ↦ ∫_a^z y / h(y) dy` is the weight. -/
lemma hasDerivAt_integral_id_div (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a x : ℝ} (ha : a ∈ massInterval V)
    (hx : x ∈ massInterval V) : HasDerivAt (fun z ↦ ∫ y in a..z, y / h y) (x / h x) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_id_div hh hpos ha hx)
    ((continuousOn_id_div hh hpos).stronglyMeasurableAtFilter (isOpen_massInterval _) x hx)
    ((continuousOn_id_div hh hpos).continuousAt ((isOpen_massInterval _).mem_nhds hx))

/-- The primitive of the weight `y / h(y)` increases strictly on `(0, V)`. -/
private lemma strictMonoOn_primitive (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a : ℝ} (ha : a ∈ massInterval V) :
    StrictMonoOn (fun z ↦ ∫ y in a..z, y / h y) (massInterval V) := by
  intro x hx z hz hxz
  have hsub : Icc x z ⊆ massInterval V := (ordConnected_massInterval _).out hx hz
  have hint := intervalIntegrable_id_div hh hpos hx hz
  have h1 : 0 < ∫ y in x..z, y / h y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun y hy ↦ by
        have hy' := hsub (Ioo_subset_Icc_self hy)
        exact div_pos hy'.1 (hpos y hy')) hxz
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_id_div hh hpos ha hx) hint
  dsimp only
  linarith

/-- The integral `∫ y / h(y) dy` between two values of a solution of the equation is the time
between them, divided by `c`. For `c = 0` both sides are `0`, by the convention `x / 0 = 0`. -/
theorem IsProfileSolution.integral_eq (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : IsProfileSolution h c g S) (hgV : ∀ t ∈ S, g t ∈ massInterval V) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) : ∫ y in (g t)..(g s), y / h y = (t - s) / c := by
  have hsub : uIcc s t ⊆ S := hS.uIcc_subset hs ht
  have hder : ∀ r ∈ uIcc s t, HasDerivWithinAt
      (fun r ↦ (∫ y in (g t)..(g r), y / h y) + r / c) 0 (uIcc s t) r := by
    intro r hr
    have hgr := hgV r (hsub hr)
    have h1 := (hasDerivAt_integral_id_div hh hpos (hgV t ht) hgr).comp_hasDerivWithinAt r
      ((hg r (hsub hr)).mono hsub)
    refine (h1.add ((hasDerivWithinAt_id r _).div_const c)).congr_deriv ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have := (hpos _ hgr).ne'
    have := hgr.1.ne'
    field_simp
    ring
  have hconst := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
    (fun _ _ ↦ by simp) right_mem_uIcc left_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, intervalIntegral.integral_same, zero_add] at hconst
  rw [sub_div]
  linarith

/-- A solution of the equation is strictly decreasing. -/
theorem IsProfileSolution.strictAntiOn (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : IsProfileSolution h c g S) (hgV : ∀ t ∈ S, g t ∈ massInterval V) : StrictAntiOn g S := by
  intro s hs t ht hst
  have h1 := hg.integral_eq hh hpos hS hgV hs ht
  have h2 : 0 < (t - s) / c := div_pos (sub_pos.2 hst) hc
  by_contra hle
  push Not at hle
  have h3 : 0 ≤ ∫ y in (g s)..(g t), y / h y :=
    intervalIntegral.integral_nonneg hle fun y hy ↦ by
      have hy' := (ordConnected_massInterval _).out (hgV s hs) (hgV t ht) hy
      exact (div_pos hy'.1 (hpos y hy')).le
  rw [intervalIntegral.integral_symm] at h1
  linarith

/-- **Uniqueness** of the solution with a given value at one point. -/
theorem IsProfileSolution.eqOn (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g₁ g₂ : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg₁ : IsProfileSolution h c g₁ S) (hg₂ : IsProfileSolution h c g₂ S)
    (hV₁ : ∀ t ∈ S, g₁ t ∈ massInterval V) (hV₂ : ∀ t ∈ S, g₂ t ∈ massInterval V) {t : ℝ}
    (ht : t ∈ S) (h12 : g₁ t = g₂ t) : EqOn g₁ g₂ S := by
  intro r hr
  have h1 := hg₁.integral_eq hh hpos hS hV₁ hr ht
  have h2 := hg₂.integral_eq hh hpos hS hV₂ hr ht
  rw [← h2, ← h12] at h1
  exact (strictMonoOn_primitive hh hpos (hV₁ t ht)).injOn (hV₁ r hr) (hV₂ r hr) h1

/-- A strictly increasing function on `[a, b]` with nonzero derivative has on `(Φ a, Φ b)` an
inverse with the inverse derivative. -/
private lemma exists_inverse_hasDerivAt {Φ Φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : StrictMonoOn Φ (Icc a b)) (hder : ∀ x ∈ Icc a b, HasDerivAt Φ (Φ' x) x)
    (hne : ∀ x ∈ Icc a b, Φ' x ≠ 0) :
    ∃ Ψ : ℝ → ℝ, (∀ x ∈ Icc a b, Ψ (Φ x) = x) ∧
      ∀ y ∈ Ioo (Φ a) (Φ b), Ψ y ∈ Icc a b ∧ Φ (Ψ y) = y ∧ HasDerivAt Ψ (Φ' (Ψ y))⁻¹ y := by
  have hcont : ContinuousOn Φ (Icc a b) := fun x hx ↦
    (hder x hx).continuousAt.continuousWithinAt
  set Ψ : ℝ → ℝ := Function.invFunOn Φ (Icc a b)
  set W : Set ℝ := Ioo (Φ a) (Φ b)
  have himg : ∀ y ∈ W, y ∈ Φ '' Icc a b := fun y hy ↦
    intermediate_value_Icc hab hcont (Ioo_subset_Icc_self hy)
  have hΨmem : ∀ y ∈ W, Ψ y ∈ Icc a b := fun y hy ↦ Function.invFunOn_mem (himg y hy)
  have hΦΨ : ∀ y ∈ W, Φ (Ψ y) = y := fun y hy ↦ Function.invFunOn_eq (himg y hy)
  have hΨΦ : ∀ x ∈ Icc a b, Ψ (Φ x) = x := fun x hx ↦ hmono.injOn.leftInvOn_invFunOn hx
  have hΨmono : StrictMonoOn Ψ W := fun y hy z hz hyz ↦ by
    refine (hmono.lt_iff_lt (hΨmem y hy) (hΨmem z hz)).1 ?_
    rwa [hΦΨ y hy, hΦΨ z hz]
  refine ⟨Ψ, hΨΦ, fun y hy ↦ ⟨hΨmem y hy, hΦΨ y hy, ?_⟩⟩
  have hy1 : Ψ y ∈ Ioo a b := by
    refine ⟨(hmono.lt_iff_lt (left_mem_Icc.2 hab) (hΨmem y hy)).1 ?_,
      (hmono.lt_iff_lt (hΨmem y hy) (right_mem_Icc.2 hab)).1 ?_⟩
    · rw [hΦΨ y hy]; exact hy.1
    · rw [hΦΨ y hy]; exact hy.2
  have hym := Ioo_subset_Icc_self hy1
  have hWn : W ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy
  have hΨc : ContinuousAt Ψ y := by
    refine hΨmono.continuousAt_of_image_mem_nhds hWn ?_
    refine mem_of_superset (isOpen_Ioo.mem_nhds hy1) fun x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self hx
    exact ⟨Φ x, ⟨hmono (left_mem_Icc.2 hab) hxI hx.1, hmono hxI (right_mem_Icc.2 hab) hx.2⟩,
      hΨΦ x hxI⟩
  exact (hder _ hym).of_local_left_inverse hΨc (hne _ hym) (mem_of_superset hWn hΦΨ)

/-- If `Ψ` is a right inverse of the primitive of `y / h(y)` on `W`, with the derivative of the
inverse, then `r ↦ Ψ ((t - r) / c)` solves the equation. -/
private theorem isProfileSolution_comp_inverse (hc : 0 < c)
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {Ψ : ℝ → ℝ} {W : Set ℝ} {s t : ℝ}
    (hW : ∀ r ∈ Icc s t, (t - r) / c ∈ W) (hmem : ∀ y ∈ W, Ψ y ∈ massInterval V)
    (hΨ : ∀ y ∈ W, HasDerivAt Ψ (Ψ y / h (Ψ y))⁻¹ y) :
    IsProfileSolution h c (fun r ↦ Ψ ((t - r) / c)) (Icc s t) := by
  intro r hr
  have hyW := hW r hr
  have hinner : HasDerivAt (fun r ↦ (t - r) / c) (-1 / c) r :=
    ((hasDerivAt_id r).const_sub t).div_const c
  refine ((hΨ _ hyW).comp r hinner).hasDerivWithinAt.congr_deriv ?_
  have hm := hmem _ hyW
  have := (hpos _ hm).ne'
  have := hm.1.ne'
  have := hc.ne'
  field_simp

/-- **Existence** of the solution of the backward problem on `[s, t]` with `g(t) = a`, if the values
up to some `b < V` are enough for the time `t - s`. -/
theorem exists_isProfileSolution (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a b s t : ℝ} (ha : a ∈ massInterval V)
    (hb : b ∈ massInterval V) (htime : (t - s) / c ≤ ∫ y in a..b, y / h y) :
    ∃ g : ℝ → ℝ, g t = a ∧ IsProfileSolution h c g (Icc s t) ∧
      ∀ r ∈ Icc s t, a ≤ g r ∧ g r ≤ b := by
  rcases lt_or_ge t s with hts | hts
  · exact ⟨fun _ ↦ a, rfl, by simp [IsProfileSolution, Icc_eq_empty hts.not_ge],
      by simp [Icc_eq_empty hts.not_ge]⟩
  have hab : a ≤ b := by
    refine ((strictMonoOn_primitive hh hpos ha).le_iff_le ha hb).1 ?_
    rw [intervalIntegral.integral_same]
    exact (div_nonneg (sub_nonneg.2 hts) hc.le).trans htime
  have hJ : IsOpen (massInterval V) := isOpen_massInterval V
  obtain ⟨a', ha'a, ha'⟩ : ∃ a' < a, a' ∈ massInterval V :=
    Eventually.exists_lt (hJ.mem_nhds ha)
  obtain ⟨b', hbb', hb'⟩ : ∃ b' > b, b' ∈ massInterval V :=
    Eventually.exists_gt (hJ.mem_nhds hb)
  set Φ : ℝ → ℝ := fun z ↦ ∫ y in a..z, y / h y
  have hsub : Icc a' b' ⊆ massInterval V := (ordConnected_massInterval _).out ha' hb'
  have hmono : StrictMonoOn Φ (Icc a' b') := (strictMonoOn_primitive hh hpos ha).mono hsub
  have hab' : a' ≤ b' := by linarith
  have haI : a ∈ Icc a' b' := ⟨ha'a.le, by linarith⟩
  have hbI : b ∈ Icc a' b' := ⟨by linarith, hbb'.le⟩
  have hΦa : Φ a = 0 := intervalIntegral.integral_same
  obtain ⟨Ψ, hΨΦ, hΨ⟩ := exists_inverse_hasDerivAt (Φ' := fun x ↦ x / h x) hab' hmono
    (fun x hx ↦ hasDerivAt_integral_id_div hh hpos ha (hsub hx))
    (fun x hx ↦ (div_pos (hsub hx).1 (hpos _ (hsub hx))).ne')
  set W : Set ℝ := Ioo (Φ a') (Φ b')
  have hΨmem : ∀ y ∈ W, Ψ y ∈ Icc a' b' := fun y hy ↦ (hΨ y hy).1
  have hΦΨ : ∀ y ∈ W, Φ (Ψ y) = y := fun y hy ↦ (hΨ y hy).2.1
  have hΨderiv : ∀ y ∈ W, HasDerivAt Ψ (Ψ y / h (Ψ y))⁻¹ y := fun y hy ↦ (hΨ y hy).2.2
  have hrange : ∀ r ∈ Icc s t, (t - r) / c ∈ Icc 0 (Φ b) := fun r hr ↦
    ⟨div_nonneg (by linarith [hr.2]) hc.le,
      (div_le_div_of_nonneg_right (by linarith [hr.1]) hc.le).trans htime⟩
  have hΦa' : Φ a' < 0 := hΦa ▸ hmono (left_mem_Icc.2 hab') haI ha'a
  have hΦb' : Φ b < Φ b' := hmono hbI (right_mem_Icc.2 hab') hbb'
  have hrW : ∀ r ∈ Icc s t, (t - r) / c ∈ W := fun r hr ↦
    ⟨hΦa'.trans_le (hrange r hr).1, (hrange r hr).2.trans_lt hΦb'⟩
  refine ⟨fun r ↦ Ψ ((t - r) / c), ?_, isProfileSolution_comp_inverse hc hpos hrW
    (fun y hy ↦ hsub (hΨmem y hy)) hΨderiv, ?_⟩
  · simp only [sub_self, zero_div]
    rw [← hΦa]
    exact hΨΦ a haI
  · intro r hr
    have hyW := hrW r hr
    constructor
    · refine (hmono.le_iff_le haI (hΨmem _ hyW)).1 ?_
      rw [hΦΨ _ hyW, hΦa]
      exact (hrange r hr).1
    · refine (hmono.le_iff_le (hΨmem _ hyW) hbI).1 ?_
      rw [hΦΨ _ hyW]
      exact (hrange r hr).2

/-- A solution of the equation on `(-∞, t₀)` with limit `0` at `t₀` takes all the values of `(0,
V)`. -/
theorem IsProfileSolution.surjOn (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : IsProfileSolution h c g (Iio t₀)) (hgV : ∀ t < t₀, g t ∈ massInterval V)
    (h0 : Tendsto g (𝓝[<] t₀) (𝓝 0)) : SurjOn g (Iio t₀) (massInterval V) := by
  have hS : (Iio t₀).OrdConnected := ordConnected_Iio
  have hc : 0 < c := by
    by_contra hc
    -- otherwise `g` does not decrease, and its limit is not `0`
    have hle : ∀ t ∈ Ioo (t₀ - 1) t₀, g (t₀ - 1) ≤ g t := fun t ht ↦ by
      have h1 := hg.integral_eq hh hpos hS hgV (sub_one_lt t₀) ht.2
      refine (strictMonoOn_primitive hh hpos (hgV t ht.2)).le_iff_le
        (hgV _ (sub_one_lt t₀)) (hgV t ht.2) |>.1 ?_
      rw [h1, intervalIntegral.integral_same]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.1.le) (not_lt.1 hc)
    exact (hgV _ (sub_one_lt t₀)).1.not_ge
      (ge_of_tendsto h0 (mem_of_superset (Ioo_mem_nhdsLT (sub_one_lt t₀)) hle))
  intro x hx
  have hbig : ∃ s < t₀, x ≤ g s := by
    by_contra hcon
    push Not at hcon
    set t₁ := t₀ - 1
    have ht₁0 : t₁ < t₀ := by linarith
    set C := ∫ y in (g t₁)..x, y / h y
    have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg (hcon t₁ ht₁0).le fun y hy ↦ by
      have hy' := (ordConnected_massInterval _).out (hgV t₁ ht₁0) hx hy
      exact (div_pos hy'.1 (hpos y hy')).le
    set s := t₁ - c * (C + 1) with hs
    have hst : s < t₁ := by
      have : 0 < c * (C + 1) := mul_pos hc (by linarith)
      linarith
    have hs0 : s < t₀ := hst.trans ht₁0
    have h1 := hg.integral_eq hh hpos hS hgV (mem_Iio.2 hs0) (mem_Iio.2 ht₁0)
    have h2 : (t₁ - s) / c = C + 1 := by
      rw [hs, sub_sub_cancel, mul_div_cancel_left₀ _ hc.ne']
    have h3 : ∫ y in (g t₁)..(g s), y / h y ≤ C :=
      (strictMonoOn_primitive hh hpos (hgV t₁ ht₁0)).monotoneOn (hgV s hs0) hx (hcon s hs0).le
    linarith
  obtain ⟨s, hs, hxs⟩ := hbig
  have hev : ∀ᶠ t' in 𝓝[<] t₀, g t' < x ∧ t' ∈ Ioo s t₀ :=
    (h0.eventually (gt_mem_nhds hx.1)).and (Ioo_mem_nhdsLT hs)
  obtain ⟨t', ht'x, ht'⟩ := hev.exists
  have hsub : Icc s t' ⊆ Iio t₀ := fun r hr ↦ hr.2.trans_lt ht'.2
  have hcont : ContinuousOn g (Icc s t') := fun r hr ↦
    ((hg r (hsub hr)).continuousWithinAt).mono hsub
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' ht'.1.le hcont ⟨ht'x.le, hxs⟩
  exact ⟨r, hsub hr, hgr⟩

/-! ### The integral of `y / h(y)` for a regular profile -/

variable {v : ℝ≥0∞}

/-- The function `y / h(y)` is integrable between two points of `(0, v)`. -/
theorem IsRegularProfile.intervalIntegrable_div
    (hh : IsRegularProfile v h) {x y : ℝ}
    (hx : x ∈ massInterval v)
    (hy : y ∈ massInterval v) :
    IntervalIntegrable (fun y ↦ y / h y) volume x y :=
  intervalIntegrable_id_div hh.continuousOn hh.pos hx hy

/-- The integral of `y / h(y)` over an interval of `(0, v)` is not negative. -/
theorem IsRegularProfile.integral_div_nonneg (hh : IsRegularProfile v h) {x y : ℝ}
    (hx : x ∈ massInterval v)
    (hy : y ∈ massInterval v) (hxy : x ≤ y) :
    0 ≤ ∫ z in x..y, z / h z := by
  refine intervalIntegral.integral_nonneg hxy fun z hz ↦ ?_
  have hz' := (ordConnected_massInterval _).out hx hy hz
  exact (div_pos hz'.1 (hh.pos z hz')).le

/-- The primitive of `y / h(y)` is strictly increasing on `(0, v)`: an inequality between its values
gives one between the points. -/
theorem IsRegularProfile.le_of_integral_div_le (hh : IsRegularProfile v h) {a x y : ℝ}
    (ha : a ∈ massInterval v)
    (hx : x ∈ massInterval v)
    (hy : y ∈ massInterval v)
    (hle : ∫ z in a..x, z / h z ≤ ∫ z in a..y, z / h z) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ∫ z in y..x, z / h z := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hh.intervalIntegrable_div hy hx) (fun z hz ↦ ?_) hlt
    have hz' := (ordConnected_massInterval _).out hy hx (Ioo_subset_Icc_self hz)
    exact div_pos hz'.1 (hh.pos z hz')
  have := intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable_div ha hx)
    (hh.intervalIntegrable_div ha hy)
  linarith

/-- The integral of `(V - y)⁻¹` from `x₀ < V` takes all the values `K ≥ 0` before `V`. -/
private theorem exists_integral_inv_sub_eq {V x₀ K : ℝ} (hx₀V : x₀ < V) (hK : 0 ≤ K) :
    ∃ b, x₀ ≤ b ∧ b < V ∧ ∫ y in x₀..b, (V - y)⁻¹ = K := by
  have hexp : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hK)
  have hbV : V - (V - x₀) * Real.exp (-K) < V := by
    have := mul_pos (sub_pos.2 hx₀V) (Real.exp_pos (-K))
    linarith
  have hxb : x₀ ≤ V - (V - x₀) * Real.exp (-K) := by
    have := mul_le_of_le_one_right (sub_pos.2 hx₀V).le hexp
    linarith
  refine ⟨_, hxb, hbV, ?_⟩
  rw [intervalIntegral.integral_comp_sub_left (fun y ↦ y⁻¹),
    integral_inv_of_pos (sub_pos.2 hbV) (sub_pos.2 hx₀V), sub_sub_cancel]
  have : (V - x₀) / ((V - x₀) * Real.exp (-K)) = Real.exp K := by
    rw [Real.exp_neg]
    have := (sub_pos.2 hx₀V).ne'
    field_simp
  rw [this, Real.log_exp]

/-- If `h x ≤ C (V - x)` for `x` near the finite total volume `V`, the integral of `y / h(y)`
diverges at `V`: it exceeds any `K` between `a` and some `b < V`. So a solution of the equation
does not reach the value `V` in finite time. -/
theorem IsRegularProfile.exists_le_integral_div {V a C δ : ℝ}
    (hh : IsRegularProfile v h) (hV : v = ENNReal.ofReal V)
    (ha : a ∈ massInterval v) (hδ : 0 < δ)
    (hH : ∀ x ∈ massInterval v, V - δ < x → h x ≤ C * (V - x)) (K : ℝ) :
    ∃ b ∈ massInterval v, a ≤ b ∧ K ≤ ∫ y in a..b, y / h y := by
  wlog hK : 0 ≤ K generalizing K
  · obtain ⟨b, hb, hab, h0⟩ := this 0 le_rfl
    exact ⟨b, hb, hab, (not_le.1 hK).le.trans h0⟩
  have hapos := ha.1
  have haV : a < V := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hapos.le).1 (hV ▸ ha.2)
  have hVpos : 0 < V := hapos.trans haV
  have hmass : ∀ y, 0 < y → y < V → y ∈ massInterval v :=
    fun y hy hyV ↦ ⟨hy, hV ▸ (ENNReal.ofReal_lt_ofReal_iff hVpos).2 hyV⟩
  have hC : 0 < C := by
    obtain ⟨x, hx, hxV⟩ := exists_between (max_lt haV (sub_lt_self V hδ))
    have hxm := hmass x (hapos.trans ((le_max_left _ _).trans_lt hx)) hxV
    exact pos_of_mul_pos_left ((hh.pos x hxm).trans_le (hH x hxm ((le_max_right _ _).trans_lt hx)))
      (sub_pos.2 hxV).le
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = max (max a (V - δ / 2)) (V / 2) := ⟨_, rfl⟩
  have hax : a ≤ x₀ := hx₀ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hδx : V - δ / 2 ≤ x₀ := hx₀ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hx₀V : x₀ < V := hx₀ ▸ max_lt (max_lt haV (by linarith)) (by linarith)
  have hx₀pos : 0 < x₀ := hapos.trans_le hax
  obtain ⟨b, hxb, hbV, hint⟩ := exists_integral_inv_sub_eq hx₀V
    (div_nonneg (mul_nonneg hK hC.le) hx₀pos.le)
  have hx₀m := hmass x₀ hx₀pos hx₀V
  have hbm := hmass b (hx₀pos.trans_le hxb) hbV
  refine ⟨b, hbm, hax.trans hxb, ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable_div ha hx₀m) (hh.intervalIntegrable_div hx₀m hbm)
  have h0 := hh.integral_div_nonneg ha hx₀m hax
  have hlow : ∫ y in x₀..b, x₀ / C * (V - y)⁻¹ ≤ ∫ y in x₀..b, y / h y := by
    refine intervalIntegral.integral_mono_on hxb ?_ (hh.intervalIntegrable_div hx₀m hbm) ?_
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦ ?_))
      rw [uIcc_of_le hxb] at hy
      exact (sub_pos.2 (hy.2.trans_lt hbV)).ne'
    · intro y hy
      have hyV : y < V := hy.2.trans_lt hbV
      have hym := hmass y (hx₀pos.trans_le hy.1) hyV
      have hhy := hH y hym (by linarith [hy.1])
      have hpos := hh.pos y hym
      have : 0 < V - y := sub_pos.2 hyV
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div₀ (hx₀pos.le.trans hy.1) hy.1 hpos hhy
  have hval : ∫ y in x₀..b, x₀ / C * (V - y)⁻¹ = K := by
    rw [intervalIntegral.integral_const_mul, hint]
    field_simp
  linarith

end AnalysisToolkit.RiemannianManifold
