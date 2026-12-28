/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# The isoperimetric inequality of the Euclidean space, for neighbourhoods

Among the sets of a given volume, balls have the smallest neighbourhoods. This is a form of the
isoperimetric inequality in every dimension, for arbitrary sets, without a boundary measure; the
inequality with the measure of the boundary is derived from it in
`AnalysisToolkit.Isoperimetry.EuclideanInequality`.

Tau Ceti has, for the boundary and in dimension `n ≥ 2`, the stronger inequality
`nⁿ |B(0, 1)| |s|ⁿ⁻¹ ≤ μHE[n - 1] (∂s)ⁿ` for every set `s` of finite volume
(`TauCeti.finrank_pow_mul_volume_ball_mul_volume_pow_le_euclideanHausdorffMeasure_frontier_pow`).
The statement about neighbourhoods here is proved independently of it.

## Main results

* `volume_ball_add_le_volume_thickening`: if `|B(0, r)| ≤ |A|`, then the `ε`-neighbourhood of `A`
  has at least the volume of `B(0, r + ε)`.

**Provenance.** New here: a corollary of the Brunn–Minkowski inequality of Tau Ceti
(`TauCeti.volume_rpow_add_volume_rpow_le`).
-/

public section

open MeasureTheory Module Metric
open scoped ENNReal Pointwise

namespace AnalysisToolkit.Isoperimetry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The `n`-th root of the volume of a ball is linear in the radius. -/
private theorem volume_ball_rpow (hn : finrank ℝ F ≠ 0) {r : ℝ} (hr : 0 ≤ r) (x : F) :
    volume (ball x r) ^ ((finrank ℝ F : ℝ)⁻¹) =
      ENNReal.ofReal r * volume (ball (0 : F) 1) ^ ((finrank ℝ F : ℝ)⁻¹) := by
  have : Nontrivial F := nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero hn)
  rw [Measure.addHaar_ball _ _ hr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast hr hn]

/-- **Balls have the smallest neighbourhoods**: if the set `A` has at least the volume of a ball of
radius `r`, its open `ε`-neighbourhood has at least the volume of a ball of radius `r + ε`. The set
need not be measurable. -/
theorem volume_ball_add_le_volume_thickening {A : Set F} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (o : F) (hA : volume (ball o r) ≤ volume A) :
    volume (ball o (r + ε)) ≤ volume (thickening ε A) := by
  have hAne : A.Nonempty :=
    nonempty_of_measure_ne_zero ((measure_ball_pos volume o hr).trans_le hA).ne'
  rcases eq_or_ne (finrank ℝ F) 0 with hn | hn
  · -- In dimension `0` the space is a point.
    have : Subsingleton F := finrank_zero_iff.1 hn
    obtain ⟨a, ha⟩ := hAne
    refine measure_mono fun x _ ↦ mem_thickening_iff.2 ⟨a, ha, ?_⟩
    rwa [Subsingleton.elim x a, dist_self]
  have hp : 0 < ((finrank ℝ F : ℝ)⁻¹) := by positivity
  have h := TauCeti.volume_rpow_add_volume_rpow_le hn hAne (nonempty_ball.2 hε)
    (B := ball (0 : F) ε) measurableSet_ball.nullMeasurableSet
  rw [add_ball_zero, volume_ball_rpow hn hε.le] at h
  refine (ENNReal.rpow_le_rpow_iff hp).1 (le_trans ?_ h)
  rw [volume_ball_rpow hn (add_pos hr hε).le, ENNReal.ofReal_add hr.le hε.le, add_mul,
    ← volume_ball_rpow hn hr.le o]
  gcongr

end AnalysisToolkit.Isoperimetry
