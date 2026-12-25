/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Defs

/-!
# Real points of `ℂⁿ`

The inclusion `toCn` of `ℝⁿ` in `ℂⁿ`, and the real and imaginary parts `reCn`, `imCn` as real linear
maps from `ℂⁿ` to `ℝⁿ`: `z = toCn (reCn z) + i toCn (imCn z)` (`toCn_reCn_add_I_smul`).

**Provenance.** `Pluripotential/{Equilibrium, ConvexBody}.lean` of MR4348905 (same author,
Apache-2.0). The coordinates of `reCn` and `imCn`, `norm_reCn_le` and `isClosed_range_toCn` are new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- The inclusion of `ℝⁿ` in `ℂⁿ` is additive. -/
theorem toCn_add (x y : Rn n) : toCn (x + y) = toCn x + toCn y := by
  ext i
  simp [toCn]

/-- The inclusion of `ℝⁿ` in `ℂⁿ` commutes with multiplication by real numbers. -/
theorem toCn_smul (t : ℝ) (x : Rn n) : toCn (t • x) = (t : ℂ) • toCn x := by
  ext i
  simp [toCn]

/-- The real part, as a map from `ℂⁿ` to `ℝⁿ`. -/
@[expose] noncomputable def reCn : Cn n →L[ℝ] Rn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).re
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- The imaginary part, as a map from `ℂⁿ` to `ℝⁿ`. -/
@[expose] noncomputable def imCn : Cn n →L[ℝ] Rn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).im
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- The coordinates of the real part are the real parts of the coordinates. -/
@[simp]
theorem reCn_apply (z : Cn n) (i : Fin n) : reCn z i = (z i).re := rfl

/-- The coordinates of the imaginary part are the imaginary parts of the coordinates. -/
@[simp]
theorem imCn_apply (z : Cn n) (i : Fin n) : imCn z i = (z i).im := rfl

/-- The real part of a real point is the point. -/
@[simp]
theorem reCn_toCn (x : Rn n) : reCn (toCn x) = x := by
  ext i
  simp [reCn, toCn]

/-- The imaginary part of a real point is `0`. -/
@[simp]
theorem imCn_toCn (x : Rn n) : imCn (toCn x) = 0 := by
  ext
  simp [imCn, toCn]

/-- A point of `ℂⁿ` is the sum of its real part and `i` times its imaginary part. -/
theorem toCn_reCn_add_I_smul (z : Cn n) : toCn (reCn z) + Complex.I • toCn (imCn z) = z := by
  ext i
  simp [toCn, reCn, imCn, mul_comm Complex.I, Complex.re_add_im]

/-- The inclusion of `ℝⁿ` in `ℂⁿ` is continuous. -/
theorem continuous_toCn : Continuous (toCn : Rn n → Cn n) := by
  unfold toCn
  fun_prop

/-- The real part of `i v` is minus the imaginary part of `v`. -/
theorem reCn_I_smul (v : Cn n) : reCn (Complex.I • v) = -imCn v := by
  ext i
  simp [reCn, imCn]

/-- The imaginary part of `i v` is the real part of `v`. -/
theorem imCn_I_smul (v : Cn n) : imCn (Complex.I • v) = reCn v := by
  ext i
  simp [reCn, imCn]

/-- The inclusion of `ℝⁿ` in `ℂⁿ` preserves the norm. -/
theorem norm_toCn (x : Rn n) : ‖toCn x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, toCn]

/-- The real part does not increase the norm. -/
theorem norm_reCn_le (z : Cn n) : ‖reCn z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2)

/-- The imaginary part does not increase the norm. -/
theorem norm_imCn_le (z : Cn n) : ‖imCn z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [imCn] using Complex.abs_im_le_norm (z i)) 2

/-- The set of the real points is closed in `ℂⁿ`. -/
theorem isClosed_range_toCn : IsClosed (range (toCn : Rn n → Cn n)) := by
  have h : range (toCn : Rn n → Cn n) = {z | toCn (reCn z) = z} :=
    Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact congrArg toCn (reCn_toCn x)) fun z hz ↦ ⟨_, hz⟩
  rw [h]
  exact isClosed_eq (continuous_toCn.comp reCn.continuous) continuous_id

end AnalysisToolkit.Pluripotential
