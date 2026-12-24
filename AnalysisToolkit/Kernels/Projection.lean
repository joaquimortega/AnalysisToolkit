/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Kernels.FiniteDimensional
public import AnalysisToolkit.Determinantal.ProjectionKernel

/-!
# A reproducing kernel is a projection kernel

The two notions of kernel of the library use the same convention: `K x y = ∑ eᵢ x conj (eᵢ y)`.

## Main results

* `AnalysisToolkit.IsReproducingKernel.isProjectionKernel`: a measurable reproducing kernel of a
  finite-dimensional subspace of `L²(ν)`, with complex scalars, is a projection kernel
  (`IsProjectionKernel`), so that the results on projection kernels and on determinantal processes
  apply to it.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {V : Submodule ℂ (X → ℂ)} {K : X → X → ℂ}

/-- A measurable reproducing kernel of a finite-dimensional subspace of `L²(ν)` is a projection
kernel. Measurability is a hypothesis: the functions of `V` need only be a.e. measurable. -/
theorem IsReproducingKernel.isProjectionKernel (hK : IsReproducingKernel V ν K)
    (hV : IsL2Subspace V ν) (hm : Measurable (Function.uncurry K)) : IsProjectionKernel ν K where
  measurable := hm
  memLp x := by
    have h := (hV.memLp _ (hK.mem_conj x)).star
    convert h using 1
    funext y; simp
  conj_apply := hK.conj_symm hV
  integral_mul x y := hK.integral_eq _ (hK.mem_left hV y) x

end AnalysisToolkit
