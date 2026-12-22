/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sequences.Carleson

/-!
# Upper and lower densities of Beurling type

A density is the limit, along a filter `l` of radii, of the supremum (upper density) or the infimum
(lower density) over a set `S` of centres of a family of quotients `q r z`. Beurling's densities are
the case `S = univ`, `l = atTop` of the quotients `ν (ball z r) / μ (ball z r)`. The index `r` may
belong to any type: a radius, or a degree or level `k : ℕ`.

## Main definitions

* `AnalysisToolkit.upperDensity S q l = limsup_{r, l} ⨆ z ∈ S, q r z`.
* `AnalysisToolkit.lowerDensity S q l = liminf_{r, l} ⨅ z ∈ S, q r z`.
* `AnalysisToolkit.kernelQuotient k ν m r z = (∫ k r z w dν(w)) / m r z`.
* `AnalysisToolkit.ballQuotient d ν μ r z = ν {w | d z w < r} / μ {w | d z w < r}`.
* `AnalysisToolkit.setQuotient B ν m r z = ν (B r z) / m r z`.

## Main results

* Characterizations: `upperDensity_le_iff`, `upperDensity_lt_iff`, `le_lowerDensity_iff`,
  `lt_lowerDensity_iff`.
* Monotonicity, scaling, sums, comparison after a change of radius
  (`upperDensity_le_mul_of_eventually_le`), negligible perturbations
  (`upperDensity_add_of_tendsto_zero`), invariance under isometries
  (`upperDensity_ballQuotient_map`) and under finite changes of the set
  (`upperDensity_ballQuotient_add`).
* Separated sets have finite upper density; sets of positive lower density are relatively dense.

**Provenance.** The definitions unify those of `BeurlingDensity/Defs.lean` (MR1655834),
`SamplingMeasures/Defs.lean` (MR1676043), `MarcoMassanedaOrtega/Defs.lean` (MR2006561),
`HarmonicMeasureDensities/Defs.lean` (MR2086705) and `OrtegaCerdaSeip/Defs.lean` (MR1682065); the
agreement lemmas are in `AnalysisToolkit/Sequences/Variants.lean`. The general statements are
abstracted from the lemmas of those projects (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

namespace AnalysisToolkit

variable {X Y ι : Type*}

/-! ## The definitions -/

/-- The upper density of the family of quotients `q r z` over the centres `z ∈ S` along the filter
`l` of radii (or other indices): `limsup_{r, l} ⨆ z ∈ S, q r z`. For `S = ∅` or `l = ⊥` it is
`0`. -/
def upperDensity (S : Set X) (q : ι → X → ℝ≥0∞) (l : Filter ι) : ℝ≥0∞ :=
  limsup (fun r ↦ ⨆ z ∈ S, q r z) l

/-- The lower density of the family of quotients `q r z` over the centres `z ∈ S` along the filter
`l` of radii (or other indices): `liminf_{r, l} ⨅ z ∈ S, q r z`. For `S = ∅` or `l = ⊥` it is `∞`,
so `lowerDensity S q l ≤ upperDensity S q l` needs `S.Nonempty` and `l.NeBot`. -/
def lowerDensity (S : Set X) (q : ι → X → ℝ≥0∞) (l : Filter ι) : ℝ≥0∞ :=
  liminf (fun r ↦ ⨅ z ∈ S, q r z) l

/-- The quotient `(∫ k r z w dν(w)) / m r z`, with kernel `k` and normalization `m`. The centres
`z` and the points `w` may lie in different spaces. Division is in `ℝ≥0∞`: the quotient is `0` if
the numerator is `0`, also for `0/0`, and if `m r z = ∞`; it is `∞` if only `m r z` is `0` (and the
numerator is not). So one centre `z ∈ S` with numerator `0`, even where `m r z = 0`, makes the
infimum over `S` equal to `0`. -/
def kernelQuotient [MeasurableSpace Y] (k : ι → X → Y → ℝ≥0∞) (ν : Measure Y) (m : ι → X → ℝ≥0∞)
    (r : ι) (z : X) : ℝ≥0∞ :=
  (∫⁻ w, k r z w ∂ν) / m r z

/-- The quotient `ν B / μ B` for the ball `B = {w | d z w < r}`. For `TauCeti.hyperbolicDist` and
`TauCeti.pseudoHyperbolicExpr` on `ℂ` the ball also contains points outside the unit disc (junk
values); use measures carried by the disc, such as `hyperbolicArea` and `Measure.count.restrict Γ`
with `Γ ⊆ ball 0 1`, and centres in the disc.

Division is in `ℝ≥0∞`: the quotient is `0` if `ν B = 0`, also for `0/0`, and if `μ B = ∞`; it is `∞`
if only `μ B` is `0`. So one centre `z ∈ S` with `ν B = 0`, even where `μ B = 0`, makes the infimum
over `S` equal to `0`. -/
def ballQuotient [MeasurableSpace X] (d : X → X → ℝ) (ν μ : Measure X) (r : ℝ) (z : X) : ℝ≥0∞ :=
  ν (dBall d z r) / μ (dBall d z r)

/-- The quotient `ν (B r z) / m r z` for a family of sets `B r z`, with normalization `m`; balls,
rectangles and intervals `(x, x + r)` are examples. The sets and the centres may lie in different
spaces. Division is in `ℝ≥0∞`, with the conventions of `kernelQuotient`. -/
def setQuotient [MeasurableSpace Y] (B : ι → X → Set Y) (ν : Measure Y) (m : ι → X → ℝ≥0∞)
    (r : ι) (z : X) : ℝ≥0∞ :=
  ν (B r z) / m r z

/-- A quotient of measurable sets is the kernel quotient of their indicators. -/
theorem setQuotient_eq_kernelQuotient [MeasurableSpace Y] {B : ι → X → Set Y}
    (hB : ∀ r z, MeasurableSet (B r z)) (ν : Measure Y) (m : ι → X → ℝ≥0∞) :
    setQuotient B ν m = kernelQuotient (fun r z w ↦ (B r z).indicator 1 w) ν m := by
  ext r z
  rw [setQuotient, kernelQuotient, lintegral_indicator_one (hB r z)]

/-- `ballQuotient` is a quotient of sets. -/
theorem ballQuotient_eq_setQuotient [MeasurableSpace X] (d : X → X → ℝ) (ν μ : Measure X) :
    ballQuotient d ν μ = setQuotient (fun r z ↦ dBall d z r) ν (fun r z ↦ μ (dBall d z r)) :=
  rfl

/-! ## General properties -/

section General

variable {S T : Set X} {q q' : ι → X → ℝ≥0∞} {l l' : Filter ι} {b c : ℝ≥0∞}

/-- An eventual uniform upper bound of the quotients bounds the upper density. -/
theorem upperDensity_le_of_eventually (h : ∀ᶠ r in l, ∀ z ∈ S, q r z ≤ c) :
    upperDensity S q l ≤ c :=
  limsup_le_of_le (h := h.mono fun _ hr ↦ iSup₂_le hr)

/-- An eventual uniform lower bound of the quotients bounds the lower density. -/
theorem le_lowerDensity_of_eventually (h : ∀ᶠ r in l, ∀ z ∈ S, c ≤ q r z) :
    c ≤ lowerDensity S q l :=
  le_liminf_of_le (h := h.mono fun _ hr ↦ le_iInf₂ hr)

/-- If the upper density is less than `c`, the quotients are eventually uniformly less than `c`. -/
theorem eventually_lt_of_upperDensity_lt (h : upperDensity S q l < c) :
    ∀ᶠ r in l, ∀ z ∈ S, q r z < c :=
  (eventually_lt_of_limsup_lt h).mono fun r hr z hz ↦
    (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ q r z) z hz).trans_lt hr

/-- If the lower density exceeds `c`, the quotients eventually uniformly exceed `c`. -/
theorem eventually_lt_of_lt_lowerDensity (h : c < lowerDensity S q l) :
    ∀ᶠ r in l, ∀ z ∈ S, c < q r z :=
  (eventually_lt_of_lt_liminf h).mono fun r hr z hz ↦
    hr.trans_le (iInf₂_le (f := fun z (_ : z ∈ S) ↦ q r z) z hz)

/-- `upperDensity S q l ≤ c` if and only if for every `b > c` the quotients are eventually uniformly
at most `b`. -/
theorem upperDensity_le_iff :
    upperDensity S q l ≤ c ↔ ∀ b > c, ∀ᶠ r in l, ∀ z ∈ S, q r z ≤ b :=
  ⟨fun h _ hb ↦ (eventually_lt_of_upperDensity_lt (h.trans_lt hb)).mono
      fun _ hr z hz ↦ (hr z hz).le,
    fun h ↦ le_of_forall_gt_imp_ge_of_dense fun b hb ↦ upperDensity_le_of_eventually (h b hb)⟩

/-- `upperDensity S q l < c` if and only if for some `b < c` the quotients are eventually uniformly
at most `b`. -/
theorem upperDensity_lt_iff :
    upperDensity S q l < c ↔ ∃ b < c, ∀ᶠ r in l, ∀ z ∈ S, q r z ≤ b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, h⟩ ↦ (upperDensity_le_of_eventually h).trans_lt hb⟩
  obtain ⟨b, h1, h2⟩ := exists_between h
  exact ⟨b, h2, (eventually_lt_of_upperDensity_lt h1).mono fun _ hr z hz ↦ (hr z hz).le⟩

/-- `c ≤ lowerDensity S q l` if and only if for every `b < c` the quotients are eventually uniformly
at least `b`. -/
theorem le_lowerDensity_iff :
    c ≤ lowerDensity S q l ↔ ∀ b < c, ∀ᶠ r in l, ∀ z ∈ S, b ≤ q r z :=
  ⟨fun h _ hb ↦ (eventually_lt_of_lt_lowerDensity (hb.trans_le h)).mono
      fun _ hr z hz ↦ (hr z hz).le,
    fun h ↦ le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_lowerDensity_of_eventually (h b hb)⟩

/-- `c < lowerDensity S q l` if and only if for some `b > c` the quotients are eventually uniformly
at least `b`. -/
theorem lt_lowerDensity_iff :
    c < lowerDensity S q l ↔ ∃ b > c, ∀ᶠ r in l, ∀ z ∈ S, b ≤ q r z := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, h⟩ ↦ hb.trans_le (le_lowerDensity_of_eventually h)⟩
  obtain ⟨b, h1, h2⟩ := exists_between h
  exact ⟨b, h1, (eventually_lt_of_lt_lowerDensity h2).mono fun _ hr z hz ↦ (hr z hz).le⟩

/-- The upper density is monotone in the quotients. -/
theorem upperDensity_mono (h : ∀ᶠ r in l, ∀ z ∈ S, q r z ≤ q' r z) :
    upperDensity S q l ≤ upperDensity S q' l :=
  limsup_le_limsup (h.mono fun _ hr ↦ iSup₂_mono hr)

/-- The lower density is monotone in the quotients. -/
theorem lowerDensity_mono (h : ∀ᶠ r in l, ∀ z ∈ S, q r z ≤ q' r z) :
    lowerDensity S q l ≤ lowerDensity S q' l :=
  liminf_le_liminf (h.mono fun _ hr ↦ iInf₂_mono hr)

/-- Densities only depend on the quotients at the centres of `S` and for radii eventual in `l`. -/
theorem upperDensity_congr (h : ∀ᶠ r in l, ∀ z ∈ S, q r z = q' r z) :
    upperDensity S q l = upperDensity S q' l :=
  le_antisymm (upperDensity_mono (h.mono fun _ hr z hz ↦ (hr z hz).le))
    (upperDensity_mono (h.mono fun _ hr z hz ↦ (hr z hz).ge))

/-- Densities only depend on the quotients at the centres of `S` and for radii eventual in `l`. -/
theorem lowerDensity_congr (h : ∀ᶠ r in l, ∀ z ∈ S, q r z = q' r z) :
    lowerDensity S q l = lowerDensity S q' l :=
  le_antisymm (lowerDensity_mono (h.mono fun _ hr z hz ↦ (hr z hz).le))
    (lowerDensity_mono (h.mono fun _ hr z hz ↦ (hr z hz).ge))

/-- A finer filter of radii gives a smaller upper density. -/
theorem upperDensity_mono_filter (h : l ≤ l') : upperDensity S q l ≤ upperDensity S q l' :=
  limsup_le_limsup_of_le h

/-- A finer filter of radii gives a larger lower density. -/
theorem lowerDensity_anti_filter (h : l ≤ l') : lowerDensity S q l' ≤ lowerDensity S q l :=
  liminf_le_liminf_of_le h

/-- The upper density is monotone in the set of centres. -/
theorem upperDensity_mono_set (h : S ⊆ T) : upperDensity S q l ≤ upperDensity T q l :=
  limsup_le_limsup (Eventually.of_forall fun _ ↦ biSup_mono h)

/-- The lower density is antitone in the set of centres. -/
theorem lowerDensity_anti_set (h : S ⊆ T) : lowerDensity T q l ≤ lowerDensity S q l :=
  liminf_le_liminf (Eventually.of_forall fun _ ↦ biInf_mono h)

/-- The lower density is at most the upper density. -/
theorem lowerDensity_le_upperDensity [l.NeBot] (hS : S.Nonempty) :
    lowerDensity S q l ≤ upperDensity S q l := by
  obtain ⟨z, hz⟩ := hS
  exact (liminf_le_liminf (Eventually.of_forall fun r ↦
    (iInf₂_le z hz).trans (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ q r z) z hz))).trans
      (liminf_le_limsup ..)

/-- Reindexing the centres: if `q' r (f z) = q r z`, then the densities over `f '' S` for `q'` are
those over `S` for `q`. -/
theorem upperDensity_image {f : X → Y} {q' : ι → Y → ℝ≥0∞} (h : ∀ r, ∀ z ∈ S, q' r (f z) = q r z) :
    upperDensity (f '' S) q' l = upperDensity S q l := by
  simp only [upperDensity, iSup_image]
  congr 1
  exact funext fun r ↦ iSup_congr fun z ↦ iSup_congr (h r z)

/-- Reindexing the centres: if `q' r (f z) = q r z`, then the densities over `f '' S` for `q'` are
those over `S` for `q`. -/
theorem lowerDensity_image {f : X → Y} {q' : ι → Y → ℝ≥0∞} (h : ∀ r, ∀ z ∈ S, q' r (f z) = q r z) :
    lowerDensity (f '' S) q' l = lowerDensity S q l := by
  simp only [lowerDensity, iInf_image]
  congr 1
  exact funext fun r ↦ iInf_congr fun z ↦ iInf_congr (h r z)

/-- Multiplying the quotients by a finite constant multiplies the upper density. -/
theorem upperDensity_const_mul (hc : c ≠ ∞) :
    upperDensity S (fun r z ↦ c * q r z) l = c * upperDensity S q l := by
  simp only [upperDensity, ← ENNReal.mul_iSup]
  exact ENNReal.limsup_const_mul_of_ne_top hc

/-- Multiplying the quotients by a finite nonzero constant multiplies the lower density. -/
theorem lowerDensity_const_mul (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    lowerDensity S (fun r z ↦ c * q r z) l = c * lowerDensity S q l := by
  have h : ∀ r, ⨅ z ∈ S, c * q r z = c * ⨅ z ∈ S, q r z := fun r ↦ by
    simp only [ENNReal.mul_iInf_of_ne hc0 hc]
  simp only [lowerDensity, h]
  exact ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hc0 hc

/-- **Comparison after a change of radius.** If `q r z ≤ c q' (φ r) z` for radii eventual in `l`,
and `φ` maps `l` to `l'`, then the upper density of `q` along `l` is at most `c` times that of `q'`
along `l'`. -/
theorem upperDensity_le_mul_of_eventually_le {κ : Type*} {q' : κ → X → ℝ≥0∞} {l' : Filter κ}
    (hc : c ≠ ∞) {φ : ι → κ} (hφ : Tendsto φ l l')
    (h : ∀ᶠ r in l, ∀ z ∈ S, q r z ≤ c * q' (φ r) z) :
    upperDensity S q l ≤ c * upperDensity S q' l' := by
  calc upperDensity S q l
      ≤ limsup (fun r ↦ c * ⨆ z ∈ S, q' (φ r) z) l := by
        refine limsup_le_limsup (h.mono fun r hr ↦ iSup₂_le fun z hz ↦ (hr z hz).trans ?_)
        exact mul_le_mul_right (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ q' (φ r) z) z hz) _
    _ = c * limsup (fun s ↦ ⨆ z ∈ S, q' s z) (map φ l) := by
        rw [ENNReal.limsup_const_mul_of_ne_top hc, ← limsup_comp]
        rfl
    _ ≤ c * upperDensity S q' l' := mul_le_mul_right (limsup_le_limsup_of_le hφ) _

/-- **Comparison after a change of radius.** If `q' (φ r) z ≤ c q r z` for radii eventual in `l`,
and `φ` maps `l` to `l'`, then the lower density of `q'` along `l'` is at most `c` times that of `q`
along `l`. -/
theorem lowerDensity_le_mul_of_eventually_le {κ : Type*} {q' : κ → X → ℝ≥0∞} {l' : Filter κ}
    [l.NeBot] (hc0 : c ≠ 0) (hc : c ≠ ∞) {φ : ι → κ}
    (hφ : Tendsto φ l l') (h : ∀ᶠ r in l, ∀ z ∈ S, q' (φ r) z ≤ c * q r z) :
    lowerDensity S q' l' ≤ c * lowerDensity S q l := by
  rw [← lowerDensity_const_mul hc0 hc]
  calc lowerDensity S q' l'
      ≤ liminf (fun s ↦ ⨅ z ∈ S, q' s z) (map φ l) := liminf_le_liminf_of_le hφ
    _ = liminf (fun r ↦ ⨅ z ∈ S, q' (φ r) z) l := (liminf_comp ..).symm
    _ ≤ lowerDensity S (fun r z ↦ c * q r z) l :=
        liminf_le_liminf (h.mono fun _ hr ↦ iInf₂_mono hr)

/-- **Comparison after a change of radius that depends on the centre.** If every `q' r z` is, for
`r` large in `l`, bounded by some `q s z` with `s` arbitrarily large, then the upper density of `q'`
is at most that of `q`. This applies to comparable radius functions. -/
theorem upperDensity_le_of_forall_exists_radius {q q' : ℝ → X → ℝ≥0∞} {l : Filter ℝ}
    (h : ∀ R, ∀ᶠ r in l, ∀ z ∈ S, ∃ s, R ≤ s ∧ q' r z ≤ q s z) :
    upperDensity S q' l ≤ upperDensity S q atTop := by
  refine upperDensity_le_iff.2 fun b hb ↦ ?_
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_lt_of_upperDensity_lt hb)
  refine (h R).mono fun r hr z hz ↦ ?_
  obtain ⟨s, hs, hle⟩ := hr z hz
  exact hle.trans (hR s hs z hz).le

/-- The version for lower densities of `upperDensity_le_of_forall_exists_radius`. -/
theorem le_lowerDensity_of_forall_exists_radius {q q' : ℝ → X → ℝ≥0∞} {l : Filter ℝ}
    (h : ∀ R, ∀ᶠ r in l, ∀ z ∈ S, ∃ s, R ≤ s ∧ q s z ≤ q' r z) :
    lowerDensity S q atTop ≤ lowerDensity S q' l := by
  refine le_lowerDensity_iff.2 fun b hb ↦ ?_
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_lt_of_lt_lowerDensity hb)
  refine (h R).mono fun r hr z hz ↦ ?_
  obtain ⟨s, hs, hle⟩ := hr z hz
  exact (hR s hs z hz).le.trans hle

/-- The upper density is subadditive in the quotients. -/
theorem upperDensity_add_le :
    upperDensity S (q + q') l ≤ upperDensity S q l + upperDensity S q' l :=
  (limsup_le_limsup (Eventually.of_forall fun r ↦ iSup₂_le fun z hz ↦
    add_le_add (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ q r z) z hz)
      (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ q' r z) z hz))).trans (ENNReal.limsup_add_le _ _)

/-- The lower density is superadditive in the quotients. -/
theorem le_lowerDensity_add :
    lowerDensity S q l + lowerDensity S q' l ≤ lowerDensity S (q + q') l :=
  (ENNReal.le_liminf_add _ _).trans <| liminf_le_liminf <| Eventually.of_forall fun r ↦
    le_iInf₂ fun z hz ↦ add_le_add (iInf₂_le (f := fun z (_ : z ∈ S) ↦ q r z) z hz)
      (iInf₂_le (f := fun z (_ : z ∈ S) ↦ q' r z) z hz)

/-- `D⁺(q) + D⁻(q') ≤ D⁺(q + q')`. -/
theorem upperDensity_add_lowerDensity_le [l.NeBot] (hS : S.Nonempty) :
    upperDensity S q l + lowerDensity S q' l ≤ upperDensity S (q + q') l := by
  rcases eq_or_ne (lowerDensity S q' l) 0 with h0 | h0
  · rw [h0, add_zero]
    exact upperDensity_mono (Eventually.of_forall fun _ _ _ ↦ le_self_add)
  rcases eq_or_ne (upperDensity S q l) 0 with hU | hU
  · rw [hU, zero_add]
    exact (lowerDensity_le_upperDensity hS).trans
      (upperDensity_mono (Eventually.of_forall fun _ _ _ ↦ le_add_self))
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨a, ha, b, hb, hcab⟩ := ENNReal.exists_lt_add_of_lt_add hc hU h0
  refine hcab.le.trans ?_
  have hmono : Monotone fun x : ℝ≥0∞ ↦ x + b := fun _ _ h ↦ add_le_add_left h _
  have h1 : limsup (fun r ↦ (⨆ z ∈ S, q r z) + b) l = upperDensity S q l + b :=
    (hmono.map_limsup_of_continuousAt (fun r ↦ ⨆ z ∈ S, q r z)
      (continuous_id.add continuous_const).continuousAt).symm
  refine (add_le_add_left ha.le b).trans (h1 ▸ limsup_le_limsup ?_)
  refine (eventually_lt_of_lt_lowerDensity hb).mono fun r hr ↦ ?_
  change (⨆ z ∈ S, q r z) + b ≤ ⨆ z ∈ S, (q + q') r z
  rw [ENNReal.biSup_add hS]
  exact iSup₂_le fun z hz ↦ (add_le_add_right (hr z hz).le _).trans
    (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ (q + q') r z) z hz)

/-- `D⁻(q + q') ≤ D⁺(q) + D⁻(q')`. -/
theorem lowerDensity_add_le :
    lowerDensity S (q + q') l ≤ upperDensity S q l + lowerDensity S q' l := by
  rcases l.eq_or_neBot with rfl | _
  · simp [lowerDensity]
  rcases eq_or_ne (upperDensity S q l) ∞ with hU | hU
  · rw [hU, top_add]
    exact le_top
  have key : ∀ a > upperDensity S q l, lowerDensity S (q + q') l ≤ a + lowerDensity S q' l := by
    intro a ha
    have hmono : Monotone fun x : ℝ≥0∞ ↦ a + x := fun _ _ h ↦ add_le_add_right h _
    have h1 : liminf (fun r ↦ a + ⨅ z ∈ S, q' r z) l = a + lowerDensity S q' l :=
      (hmono.map_liminf_of_continuousAt (fun r ↦ ⨅ z ∈ S, q' r z)
        (continuous_const.add continuous_id).continuousAt).symm
    refine h1 ▸ liminf_le_liminf ((eventually_lt_of_upperDensity_lt ha).mono fun r hr ↦ ?_)
    simp only [ENNReal.add_iInf]
    exact iInf_mono fun z ↦ le_iInf fun hz ↦
      (iInf_le _ hz).trans (add_le_add_left (hr z hz).le _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  refine (key _ (ENNReal.lt_add_right hU (ENNReal.coe_ne_zero.2 hε.ne'))).trans_eq ?_
  rw [add_right_comm]

/-- Adding quotients that tend to `0` uniformly does not change the upper density. -/
theorem upperDensity_add_of_tendsto_zero (h : ∀ ε > 0, ∀ᶠ r in l, ∀ z ∈ S, q' r z ≤ ε) :
    upperDensity S (q + q') l = upperDensity S q l := by
  have h0 : upperDensity S q' l = 0 :=
    nonpos_iff_eq_zero.1 (upperDensity_le_iff.2 h)
  refine le_antisymm (upperDensity_add_le.trans (by rw [h0, add_zero])) ?_
  exact upperDensity_mono (Eventually.of_forall fun _ _ _ ↦ le_self_add)

/-- Adding quotients that tend to `0` uniformly does not change the lower density. -/
theorem lowerDensity_add_of_tendsto_zero [l.NeBot] (h : ∀ ε > 0, ∀ᶠ r in l, ∀ z ∈ S, q' r z ≤ ε) :
    lowerDensity S (q + q') l = lowerDensity S q l := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (lowerDensity_mono (Eventually.of_forall fun _ _ _ ↦ le_self_add))
  have hmono : Monotone fun x : ℝ≥0∞ ↦ x + ε := fun _ _ h ↦ add_le_add_left h _
  have h1 : liminf (fun r ↦ (⨅ z ∈ S, q r z) + ε) l = lowerDensity S q l + ε :=
    (hmono.map_liminf_of_continuousAt (fun r ↦ ⨅ z ∈ S, q r z)
      (continuous_id.add continuous_const).continuousAt).symm
  refine h1 ▸ liminf_le_liminf ((h ε (ENNReal.coe_pos.2 hε)).mono fun r hr ↦ ?_)
  simp only [ENNReal.iInf_add]
  refine iInf_mono fun z ↦ ?_
  refine le_iInf fun hz ↦ (iInf_le _ hz).trans ?_
  exact add_le_add_right (hr z hz) _

end General

/-! ## Quotients of balls -/

section Ball

variable [MeasurableSpace X] {d : X → X → ℝ} {ν ν' μ μ' : Measure X} {S : Set X} {l : Filter ℝ}
  {c : ℝ≥0∞}

/-- A ball quotient is the kernel quotient of the indicator of the balls. -/
theorem ballQuotient_eq_kernelQuotient {r : ℝ} {z : X} (hm : MeasurableSet (dBall d z r)) :
    ballQuotient d ν μ r z = kernelQuotient (fun r z w ↦ (dBall d z r).indicator 1 w) ν
      (fun r z ↦ μ (dBall d z r)) r z := by
  rw [ballQuotient, kernelQuotient, lintegral_indicator_one hm]

/-- Ball quotients are monotone in the numerator measure. -/
theorem ballQuotient_mono_left (h : ν ≤ ν') (r : ℝ) (z : X) :
    ballQuotient d ν μ r z ≤ ballQuotient d ν' μ r z :=
  ENNReal.div_le_div_right (h _) _

/-- Ball quotients are antitone in the denominator measure. -/
theorem ballQuotient_anti_right (h : μ ≤ μ') (r : ℝ) (z : X) :
    ballQuotient d ν μ' r z ≤ ballQuotient d ν μ r z :=
  ENNReal.div_le_div_left (h _) _

/-- Ball quotients are additive in the numerator measure. -/
theorem ballQuotient_add_left :
    ballQuotient d (ν + ν') μ = ballQuotient d ν μ + ballQuotient d ν' μ := by
  ext r z
  simp only [ballQuotient, Pi.add_apply, add_apply, ENNReal.add_div]

/-- Scaling the numerator measure scales the ball quotients. -/
theorem ballQuotient_smul_left (c : ℝ≥0∞) :
    ballQuotient d (c • ν) μ = fun r z ↦ c * ballQuotient d ν μ r z := by
  ext r z
  simp only [ballQuotient, smul_apply, smul_eq_mul, mul_div_assoc]

/-- Scaling the denominator measure scales the ball quotients by the inverse factor. -/
theorem ballQuotient_smul_right (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    ballQuotient d ν (c • μ) = fun r z ↦ c⁻¹ * ballQuotient d ν μ r z := by
  ext r z
  simp only [ballQuotient, smul_apply, smul_eq_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hc)]
  ring

/-- The balls of the scaled distance `dist z w / ρ z` give the quotients of the balls of radius
`r ρ z`. -/
theorem ballQuotient_dist_div [PseudoMetricSpace X] {ρ : X → ℝ} {z : X} (hz : 0 < ρ z) (r : ℝ) :
    ballQuotient (fun a b ↦ dist a b / ρ a) ν μ r z = ν (ball z (r * ρ z)) / μ (ball z (r * ρ z)) :=
  by rw [ballQuotient, dBall_dist_div hz]

/-- Invariance of the ball quotients under a measurable equivalence that preserves the distance. -/
theorem ballQuotient_map [MeasurableSpace Y] {d' : Y → Y → ℝ} (e : X ≃ᵐ Y)
    (he : ∀ a b, d' (e a) (e b) = d a b) (r : ℝ) (z : X) :
    ballQuotient d' (ν.map e) (μ.map e) r (e z) = ballQuotient d ν μ r z := by
  have h : e ⁻¹' dBall d' (e z) r = dBall d z r := by
    ext w
    simp [he]
  simp only [ballQuotient, e.map_apply, h]

/-- The upper density of ball quotients is invariant under isometries. -/
theorem upperDensity_ballQuotient_map [MeasurableSpace Y] {d' : Y → Y → ℝ} (e : X ≃ᵐ Y)
    (he : ∀ a b, d' (e a) (e b) = d a b) :
    upperDensity (e '' S) (ballQuotient d' (ν.map e) (μ.map e)) l =
      upperDensity S (ballQuotient d ν μ) l :=
  upperDensity_image fun r z _ ↦ ballQuotient_map e he r z

/-- The lower density of ball quotients is invariant under isometries. -/
theorem lowerDensity_ballQuotient_map [MeasurableSpace Y] {d' : Y → Y → ℝ} (e : X ≃ᵐ Y)
    (he : ∀ a b, d' (e a) (e b) = d a b) :
    lowerDensity (e '' S) (ballQuotient d' (ν.map e) (μ.map e)) l =
      lowerDensity S (ballQuotient d ν μ) l :=
  lowerDensity_image fun r z _ ↦ ballQuotient_map e he r z

/-- If the `μ`-measure of the balls tends to infinity uniformly in the centre, the quotients of a
finite measure tend to `0` uniformly. -/
theorem eventually_ballQuotient_le [IsFiniteMeasure ν]
    (hμ : ∀ M ≠ ∞, ∀ᶠ r in l, ∀ z ∈ S, M ≤ μ (dBall d z r)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r in l, ∀ z ∈ S, ballQuotient d ν μ r z ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact Eventually.of_forall fun _ _ _ ↦ le_top
  refine (hμ (ν univ / ε) (ENNReal.div_ne_top (measure_ne_top _ _) hε.ne')).mono fun r h z hz ↦ ?_
  refine ENNReal.div_le_of_le_mul ((measure_mono (subset_univ _)).trans ?_)
  rw [mul_comm]
  exact (ENNReal.div_le_iff_le_mul (Or.inl hε.ne') (Or.inl hε')).1 (h z hz)

/-- A finite perturbation of the numerator measure, such as finitely many points, does not change
the upper density, if the `μ`-measure of the balls tends to infinity uniformly. -/
theorem upperDensity_ballQuotient_add [IsFiniteMeasure ν']
    (hμ : ∀ M ≠ ∞, ∀ᶠ r in l, ∀ z ∈ S, M ≤ μ (dBall d z r)) :
    upperDensity S (ballQuotient d (ν + ν') μ) l = upperDensity S (ballQuotient d ν μ) l := by
  rw [ballQuotient_add_left]
  exact upperDensity_add_of_tendsto_zero fun _ hε ↦ eventually_ballQuotient_le hμ hε

/-- A finite perturbation of the numerator measure does not change the lower density, if the
`μ`-measure of the balls tends to infinity uniformly. -/
theorem lowerDensity_ballQuotient_add [IsFiniteMeasure ν'] [l.NeBot]
    (hμ : ∀ M ≠ ∞, ∀ᶠ r in l, ∀ z ∈ S, M ≤ μ (dBall d z r)) :
    lowerDensity S (ballQuotient d (ν + ν') μ) l = lowerDensity S (ballQuotient d ν μ) l := by
  rw [ballQuotient_add_left]
  exact lowerDensity_add_of_tendsto_zero fun _ hε ↦ eventually_ballQuotient_le hμ hε

/-- The counting measure of the image under a measurable equivalence is the push-forward of the
counting measure. -/
theorem map_count_restrict [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (Γ : Set X) :
    (Measure.count.restrict Γ).map e = Measure.count.restrict (e '' Γ) := by
  ext s hs
  rw [e.map_apply, count_restrict_apply_eq_encard _ (e.measurable hs),
    count_restrict_apply_eq_encard _ hs, ← e.injective.encard_image, image_inter_preimage]

end Ball

/-! ## Densities of sets -/

section Finite

variable [MeasurableSpace X] [MeasurableSingletonClass X] {d : X → X → ℝ} {μ : Measure X}
  {S Γ F : Set X} {l : Filter ℝ}

private theorem count_restrict_union_finite (hF : F.Finite) :
    IsFiniteMeasure (Measure.count.restrict (F \ Γ)) ∧
      Measure.count.restrict (Γ ∪ F) =
        Measure.count.restrict Γ + Measure.count.restrict (F \ Γ) := by
  have hF' : (F \ Γ).Finite := hF.sdiff
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.restrict_apply_univ, Measure.count_apply_lt_top]
    exact hF'
  · rw [← union_sdiff_self, Measure.restrict_union disjoint_sdiff_right hF'.measurableSet]

/-- Adding finitely many points does not change the upper density, if the `μ`-measure of the balls
tends to infinity uniformly. -/
theorem upperDensity_ballQuotient_union_finite (hF : F.Finite)
    (hμ : ∀ M ≠ ∞, ∀ᶠ r in l, ∀ z ∈ S, M ≤ μ (dBall d z r)) :
    upperDensity S (ballQuotient d (Measure.count.restrict (Γ ∪ F)) μ) l =
      upperDensity S (ballQuotient d (Measure.count.restrict Γ) μ) l := by
  obtain ⟨_, h⟩ := count_restrict_union_finite (Γ := Γ) hF
  rw [h, upperDensity_ballQuotient_add hμ]

/-- Adding finitely many points does not change the lower density, if the `μ`-measure of the balls
tends to infinity uniformly. -/
theorem lowerDensity_ballQuotient_union_finite [l.NeBot] (hF : F.Finite)
    (hμ : ∀ M ≠ ∞, ∀ᶠ r in l, ∀ z ∈ S, M ≤ μ (dBall d z r)) :
    lowerDensity S (ballQuotient d (Measure.count.restrict (Γ ∪ F)) μ) l =
      lowerDensity S (ballQuotient d (Measure.count.restrict Γ) μ) l := by
  obtain ⟨_, h⟩ := count_restrict_union_finite (Γ := Γ) hF
  rw [h, lowerDensity_ballQuotient_add hμ]

end Finite

/-- A separated set of a finite-dimensional normed space has finite upper density with respect to
Haar measure. -/
theorem IsSeparatedFor.upperDensity_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : Set E}
    (h : IsSeparatedFor dist Γ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    upperDensity univ (ballQuotient dist (Measure.count.restrict Γ) μ) atTop < ∞ := by
  obtain ⟨δ, hδ, h⟩ := h
  set n := finrank ℝ E
  set A : ℝ≥0∞ := ENNReal.ofReal ((2 / δ + 1) ^ n) / μ (ball 0 1)
  have hA : A < ∞ :=
    ENNReal.div_lt_top ENNReal.ofReal_ne_top (measure_ball_pos μ 0 one_pos).ne'
  refine (upperDensity_le_of_eventually (c := A) ?_).trans_lt hA
  filter_upwards [eventually_ge_atTop 1] with r hr z _
  have hr0 : 0 < r := one_pos.trans_le hr
  have hrn : ENNReal.ofReal (r ^ n) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hnum : ((Γ ∩ ball z r).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((2 / δ + 1) ^ n) := by
    refine (encard_inter_ball_le hδ h z r).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [mul_add, mul_one, mul_div_assoc', mul_comm r]
    linarith
  rw [ballQuotient, dBall_dist, count_restrict_apply_eq_encard _ measurableSet_ball,
    Measure.addHaar_ball_of_pos μ z hr0]
  refine (ENNReal.div_le_div_right hnum _).trans_eq ?_
  exact ENNReal.mul_div_mul_left _ _ hrn ENNReal.ofReal_ne_top

/-- A finite union of separated sets of a finite-dimensional normed space has finite upper density
with respect to Haar measure. -/
theorem IsFiniteUnionSeparatedFor.upperDensity_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : Set E}
    (h : IsFiniteUnionSeparatedFor dist Γ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    upperDensity univ (ballQuotient dist (Measure.count.restrict Γ) μ) atTop < ∞ := by
  obtain ⟨n, Γs, hsep, rfl⟩ := h
  have hC : ∀ i, ∃ C < ∞, ∀ᶠ r in atTop, ∀ z ∈ (univ : Set E),
      ballQuotient dist (Measure.count.restrict (Γs i)) μ r z ≤ C := fun i ↦
    upperDensity_lt_iff.1 ((hsep i).upperDensity_lt_top μ)
  choose C hC hev using hC
  refine (upperDensity_le_of_eventually (c := ∑ i, C i) ?_).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ ↦ hC i)
  filter_upwards [eventually_all.2 hev] with r hr z hz
  have hle : Measure.count.restrict (⋃ i, Γs i) (dBall dist z r) ≤
      ∑ i, Measure.count.restrict (Γs i) (dBall dist z r) := by
    refine (Measure.restrict_iUnion_le _).trans_eq ?_
    rw [Measure.sum_apply _ (by rw [dBall_dist]; exact measurableSet_ball), tsum_fintype]
  refine (ENNReal.div_le_div_right hle _).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hr i z hz

/-- A set of positive lower density is relatively dense: every ball of a fixed radius contains a
point of it. -/
theorem exists_nonempty_inter_ball_of_lowerDensity_pos [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] {Γ : Set X} {μ : Measure X}
    (h : 0 < lowerDensity univ (ballQuotient dist (Measure.count.restrict Γ) μ) atTop) :
    ∃ R > 0, ∀ z, (Γ ∩ ball z R).Nonempty := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_lt_of_lt_lowerDensity h)
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun z ↦ ne_empty_iff_nonempty.1 fun h0 ↦ ?_⟩
  have := hR _ (le_max_left R 1) z (mem_univ z)
  rw [ballQuotient, dBall_dist, count_restrict_apply_eq_encard _ measurableSet_ball, h0,
    encard_empty, ENat.toENNReal_zero, ENNReal.zero_div] at this
  exact lt_irrefl _ this

end AnalysisToolkit
