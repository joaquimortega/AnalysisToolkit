/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Fourier series on the torus: definitions

The torus is `ι → Circle` for a countable set `ι` of variables, finite or infinite, with its Haar
probability measure. The frequencies are the elements of `ι →₀ ℤ`.

## Main definitions

* `AnalysisToolkit.Torus.haarC`, `AnalysisToolkit.Torus.haarT`: the Haar probability measures of
  the circle and of the torus.
* `AnalysisToolkit.Torus.mono`, `AnalysisToolkit.Torus.coeff`, `AnalysisToolkit.Torus.trigPoly`:
  monomials, Fourier coefficients and trigonometric polynomials.
* `AnalysisToolkit.Torus.cone`, `AnalysisToolkit.Torus.MemHardy`: the Hardy spaces.
* `AnalysisToolkit.Torus.monoMap`, `AnalysisToolkit.Torus.multiplier`: monomial maps between tori
  and Fourier multipliers on polynomials.
* `AnalysisToolkit.translationAverage`: the average `∫ f(ζ z) dν(ζ)` of the translates of a
  function on a group.

## Relation with Mathlib

Mathlib has the Fourier series of the additive circle `AddCircle T` (`AddCircle.fourierCoeff`, with
the measure `AddCircle.haarAddCircle`) and of `UnitAddTorus d` for a finite type `d`
(`UnitAddTorus.mFourier`, `UnitAddTorus.mFourierCoeff`). The definitions here use the
multiplicative circle and allow infinitely many variables. The module
`AnalysisToolkit.Torus.UnitAddTorus` relates the two.

Tau Ceti uses two names of this library for other notions: `TauCeti.translationAverage` is a
weighted average of translates in a normed space, and `TauCeti.hardySubmodule` is the Hardy space
`H^2` of `AddCircle 1` (here `AnalysisToolkit.Torus.hardySubmodule` is `H^p` of the torus).

**Provenance.** Formalization of MR4608510, `HilbertPoints/Defs.lean` and
`HilbertPoints/Torus/{Defs,Basic,Average}.lean`, copied there from MR4386412,
`IdempotentHardy/{Defs,Torus,Average}.lean`, same author. Changed here: the average over
translations is defined on any group and for vector-valued functions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AnalysisToolkit

/-- The average `∫ f(ζ z) dν(ζ)` of the translates of `f`, with respect to the measure `ν`, which is
a probability measure in most uses. Its value is `0` at the points `z` where `ζ ↦ f(ζ z)` is not
integrable, and everywhere if `E` is not complete. -/
def translationAverage {G E : Type*} [Mul G] [MeasurableSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure G) (f : G → E) (z : G) : E :=
  ∫ ζ, f (ζ * z) ∂ν

namespace Torus

variable {ι κ : Type*}

/-- The Haar probability measure of the circle. -/
def haarC : Measure Circle := Measure.haarMeasure ⊤

/-- The Haar probability measure of the torus `ι → Circle`, for countably many variables. -/
def haarT (ι : Type*) [Countable ι] : Measure (ι → Circle) := Measure.haarMeasure ⊤

/-- The monomial `z^α = ∏ z_i^{α_i}` on the torus, for a frequency `α ∈ ℤ^(ι)`. -/
def mono (α : ι →₀ ℤ) (z : ι → Circle) : ℂ := α.prod fun i n ↦ (z i : ℂ) ^ n

/-- The Fourier coefficient `∫ f(z) conj(z^α) dm(z)` of a function on the torus. It is `0` if the
integrand is not integrable. -/
def coeff [Countable ι] (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) : ℂ :=
  ∫ z, f z * conj (mono α z) ∂haarT ι

/-- The trigonometric polynomial `∑ c_α z^α` on the torus. -/
def trigPoly (c : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) : ℂ := c.sum fun α a ↦ a * mono α z

/-- The set `ℕ^(ι)` of the frequencies with nonnegative entries. -/
def cone (ι : Type*) : Set (ι →₀ ℤ) := {α | ∀ i, 0 ≤ α i}

/-- The Hardy space `H^p` of the torus: the functions of `L^p` whose Fourier coefficients vanish
outside `ℕ^(ι)`. This is the usual Hardy space for `p ≥ 1`. It must not be used for `p < 1`: every
function of `L^p` that is not integrable satisfies the condition, because its coefficients `coeff`
are `0` by convention, and for `p < 1` the functions with `MemHardy p` do not form a vector space
(if there is at least one variable).

This is not `AnalysisToolkit.MemHardy`, the Hardy space of the unit disc, which is a property of
holomorphic functions `ℂ → ℂ`. -/
structure MemHardy [Countable ι] (p : ℝ≥0∞) (f : (ι → Circle) → ℂ) : Prop where
  /-- The function is in `L^p`. -/
  memLp : MemLp f p (haarT ι)
  /-- The Fourier coefficients vanish outside `ℕ^(ι)`. -/
  coeff_eq_zero : ∀ α ∉ cone ι, coeff f α = 0

/-- The map `z ↦ (z^{a_k})_k` between tori given by a family `a` of frequencies. -/
def monoMap (a : κ → ι →₀ ℤ) (z : ι → Circle) : κ → Circle :=
  fun k ↦ (a k).prod fun i n ↦ z i ^ n

/-- The Fourier multiplier on trigonometric polynomials: the coefficient at `α` is multiplied by
`w α`. -/
def multiplier (w : (ι →₀ ℤ) → ℂ) : ((ι →₀ ℤ) →₀ ℂ) →ₗ[ℂ] ((ι →₀ ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun α ↦ w α • Finsupp.lsingle α

end Torus

end AnalysisToolkit
