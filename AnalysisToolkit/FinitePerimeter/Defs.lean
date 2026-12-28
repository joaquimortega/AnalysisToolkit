/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Double integrals of increments, the Sobolev energy and radial mollifiers

The objects of the norm representations of Bourgain–Brezis–Mironescu and Dávila on a Euclidean
space. The total variation, the perimeter and the essential boundary are those of Tau Ceti
(`TauCeti.totalVariationOn`, `TauCeti.perimeter`, `TauCeti.essentialBoundary`); the weak
derivative is `TauCeti.HasWeakFDerivOn`. All the energies take values in `[0, ∞]`.

## Main definitions

* `gradEnergy p f`: `∫ ‖∇f‖^p`, with the weak derivative.
* `interaction p K f`: `∫∫ ‖f x - f y‖^p / |x - y|^p K x y`, for `f` with values in a normed group.
* `IsRadialMollifier`, `IsWeakRadialMollifier`, `IsAsympRadialMollifier`: three kinds of families
  of kernels that concentrate on the diagonal.

**Provenance.** MR4805837, `LinearStatistics/{Defs, NormRepresentation, Regularization}.lean` (same
author, Apache-2.0). The energy uses `TauCeti.HasWeakFDerivOn` instead of a weak gradient tested
against vector fields. In the asymptotically radial mollifiers the radial profiles are no longer
assumed to be nonnegative.

The constant `bbmConst` of the limits is in `FinitePerimeter.Constants`, and the form of
`gradEnergy` with vector fields as test functions in `FinitePerimeter.WeakGradient`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Sobolev energy `∫ ‖Df‖^p` of `f`, where `Df` is the weak derivative of `f` on the whole
space with respect to `volume`; it is `∞` if `f` has no weak derivative. -/
def gradEnergy (p : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ⨅ (U : E → E →L[ℝ] ℝ) (_ : HasWeakFDerivOn volume ⊤ f U), ∫⁻ x, ‖U x‖ₑ ^ p

/-- The energy of a function with weak derivative `U` is `∫ ‖U‖^p`. -/
theorem _root_.TauCeti.HasWeakFDerivOn.gradEnergy_eq
    {f : E → ℝ} {U : E → E →L[ℝ] ℝ} (h : HasWeakFDerivOn volume ⊤ f U) (p : ℝ) :
    gradEnergy p f = ∫⁻ x, ‖U x‖ₑ ^ p := by
  refine le_antisymm (iInf₂_le U h) (le_iInf₂ fun V hV ↦ le_of_eq ?_)
  have hae := h.ae_eq hV
  rw [show (volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E) = volume by
    simp] at hae
  exact lintegral_congr_ae (hae.fun_comp fun L : E →L[ℝ] ℝ ↦ ‖L‖ₑ ^ p)

/-- The double integral `∫∫ ‖f x - f y‖^p / |x - y|^p K x y dy dx` of the increments of `f` against
the kernel `K`. For `p > 0` the diagonal contributes nothing, since `0 / 0 = 0`. The function has
values in any normed group, so in the energy of a set the codomain has to be written:
`interaction p K (A.indicator (1 : E → ℝ))`. -/
def interaction {F : Type*} [NormedAddCommGroup F] (p : ℝ) (K : E → E → ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ p * K x y

/-- The double integral only depends on the almost everywhere class of the function. -/
theorem interaction_congr_ae {F : Type*} [NormedAddCommGroup F] (p : ℝ) (K : E → E → ℝ≥0∞)
    {f g : E → F} (h : f =ᵐ[volume] g) :
    interaction p K f = interaction p K g := by
  refine lintegral_congr_ae (h.mono fun x hx ↦ lintegral_congr_ae (h.mono fun y hy ↦ ?_))
  simp only [hx, hy]

/-- A family of **radial mollifiers** on `E`: measurable functions `ϱ i` of the radius with
`∫ ϱ i ‖x‖ dx → 1` and `∫_{‖x‖ ≥ δ} ϱ i ‖x‖ dx → 0` for every `δ > 0`. -/
structure IsRadialMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} (l : Filter ι)
    (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- The mass tends to one. -/
  tendsto_lintegral : Tendsto (fun i ↦ ∫⁻ x : E, ϱ i ‖x‖) l (𝓝 1)
  /-- The mass away from the origin tends to zero. -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in (Metric.ball (0 : E) δ)ᶜ, ϱ i ‖x‖) l (𝓝 0)

/-- **Weak radial `p`-mollifiers**: radial functions that need not be integrable at infinity.
`∫_{‖x‖ ≥ δ} ϱ i ‖x‖ / ‖x‖^p dx → 0` for every `δ > 0`, and `∫_{‖x‖ < 1} ϱ i ‖x‖ dx → 1`. -/
structure IsWeakRadialMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} (l : Filter ι) (p : ℝ)
    (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- The weighted mass away from the origin tends to zero. -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in (Metric.ball (0 : E) δ)ᶜ, ϱ i ‖x‖ / ‖x‖ₑ ^ p) l (𝓝 0)
  /-- The mass in the unit ball tends to one. -/
  tendsto_ball : Tendsto (fun i ↦ ∫⁻ x in Metric.ball (0 : E) 1, ϱ i ‖x‖) l (𝓝 1)

/-- **Asymptotically radial `p`-mollifiers** in the set `Ω`: symmetric finite kernels `ϱ i x y`
that concentrate on the diagonal, with mass tending to one, and that are close near the diagonal to
radial functions `h i (dist x y)`, the same for all the points. The closeness is uniform on the
compact subsets of `Ω`. -/
structure IsAsympRadialMollifier {ι : Type*} (l : Filter ι) (p : ℝ) (Ω : Set E)
    (ϱ : ι → E → E → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (Function.uncurry (ϱ i))
  /-- The weighted mass away from the diagonal tends to zero. -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) l (𝓝 0)
  /-- The mass near the diagonal tends to one. -/
  tendsto_ball (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun i x ↦ (∫⁻ y in Metric.ball x 1, ϱ i x y).toReal) (fun _ ↦ 1) l K
  /-- Near the diagonal the functions are almost radial. -/
  exists_radial : ∃ h : ι → ℝ → ℝ, (∀ i, Measurable (h i)) ∧
    ∀ K : Set E, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
      ‖(ϱ i x y).toReal - h i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0)
  /-- The functions are finite. -/
  ne_top (i : ι) (x y : E) : ϱ i x y ≠ ⊤
  /-- Symmetry. -/
  symm (i : ι) (x y : E) : ϱ i x y = ϱ i y x

end AnalysisToolkit
