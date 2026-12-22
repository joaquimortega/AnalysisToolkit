/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The operators `∂`, `∂̄` and `∂∂̄` in one variable

Elementary definitions, in terms of `fderiv` and of Mathlib's Laplacian only, so that they can be
copied to a file that imports just Mathlib. (The library imports the whole of Mathlib, always in the
first place, for the same reason: with fewer imports Lean finds other instances, and the copy is not
the same term.)

* `AnalysisToolkit.dz`, `AnalysisToolkit.dbar`: the Wirtinger derivatives of `f : ℂ → ℂ`, with the
  factor `1/2`: `∂f = ½ (∂f/∂x - i ∂f/∂y)` and `∂̄f = ½ (∂f/∂x + i ∂f/∂y)`.
* `AnalysisToolkit.ddbar`: `∂²φ/∂z∂z̄ = ¼ Δφ` for a real function `φ`. The name differs from
  Mathlib's `Laplacian.laplacian` on purpose: many papers write `Δ` for `∂²/∂z∂z̄`, and the factor
  `4` matters.
* `AnalysisToolkit.cplx`: a real function seen as a complex one, to apply `dz` and `dbar` to it.
* `AnalysisToolkit.IsWeakDbarSol`: the equation `∂̄u = g` in the sense of distributions.

`AnalysisToolkit.Complex.Wirtinger.Basic` relates `dz` and `dbar` to `TauCeti.wirtingerDeriv` and
`TauCeti.conjWirtingerDeriv`, and `AnalysisToolkit.Complex.WeakDbar` relates `IsWeakDbarSol` to
`TauCeti.HasWeakConjWirtingerDerivOn`.

**Provenance.** The definitions of MR1340337, MR1655834, MR1682065, MR1949832, MR2006561 and
MR2218984 (same author, Apache-2.0), where `ddbar` is called `lap` or `paperLap`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory

namespace AnalysisToolkit

/-- The Wirtinger derivative `∂f/∂z = ½ (∂f/∂x - i ∂f/∂y)`. It is `0` by convention where `f` is not
real differentiable. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- The Wirtinger derivative `∂f/∂z̄ = ½ (∂f/∂x + i ∂f/∂y)`, the Cauchy–Riemann operator `∂̄`. It
is `0` by convention where `f` is not real differentiable, so `dbar f z = 0` means holomorphy only
together with `DifferentiableAt ℝ f z` (`differentiableAt_iff_dbar_eq_zero`). -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- `∂²φ/∂z∂z̄ = ¼ (∂²φ/∂x² + ∂²φ/∂y²)` for a real function `φ`: one quarter of the Laplacian.
It is meaningful where `φ` is of class `C²`. -/
def ddbar (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / 4 : ℝ) * Laplacian.laplacian φ z

/-- The complexification of a real function. -/
def cplx (φ : ℂ → ℝ) : ℂ → ℂ := fun z ↦ (φ z : ℂ)

/-- The value of `cplx φ`. -/
@[simp]
theorem cplx_apply (φ : ℂ → ℝ) (z : ℂ) : cplx φ z = (φ z : ℂ) := (rfl)

/-- `u` solves `∂̄u = g` on the open set `Ω` in the sense of distributions: `u, g` are locally
integrable on `Ω` and `∫ u ∂̄α = -∫ g α` for every smooth `α` with compact support in `Ω`. `Ω` is
meant to be open; this is not part of the definition. -/
def IsWeakDbarSol (Ω : Set ℂ) (u g : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = -∫ z, g z * α z

end AnalysisToolkit
