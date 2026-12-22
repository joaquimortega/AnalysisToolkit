/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sequences.Density
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# The variants of separation and density used in the papers

Each agreement lemma has on one side the definition of a project, unfolded, and on the other side
the general notion of `AnalysisToolkit.IsSeparatedFor`, `AnalysisToolkit.upperDensity` and
`AnalysisToolkit.lowerDensity`.

## Main definitions

* `AnalysisToolkit.closedBallDivBallQuotient ρ ν μ r z`:
  `ν (closedBall z (r ρ z)) / μ (ball z (r ρ z))`.
* `AnalysisToolkit.discLogQuotient ν r z`: the logarithmic quotient of the unit disc.
* `AnalysisToolkit.stripQuotient ν A r t`: `ν {t < Re w < t + r, |Im w| < A} / r`.

## Main results

* `upperDensity_closedBallDivBallQuotient_eq`, `lowerDensity_closedBallDivBallQuotient_eq`: closed
  and open balls in the numerator give the same densities if
  `μ (ball z ((r+1) ρ z)) / μ (ball z (r ρ z)) → 1`.

**Provenance.** `BeurlingDensity/Defs.lean` and `BerndtssonOrtegaCerda/Defs.lean` (MR1655834),
`SamplingMeasures/Defs.lean` (MR1676043), `MarcoMassanedaOrtega/Defs.lean` (MR2006561),
`HarmonicMeasureDensities/Defs.lean` (MR2086705), `OrtegaCerdaSeip/Defs.lean` (MR1682065),
`OrtegaCerdaMultipliers/Foundations/Basic.lean` (MR1949832) and `FourierFrames/Defs.lean`
(MR1923965); same author, Apache-2.0.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

namespace AnalysisToolkit

/-! ## Separation -/

/-- MR1655834 (`BD`, `BOC`), MR1676043 (`SM`) and MR1949832 (`OC`): `IsSeparated Γ` is separation
for `dist`. -/
theorem exists_le_dist_iff_isSeparatedFor {X : Type*} [PseudoMetricSpace X] (Γ : Set X) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) ↔ IsSeparatedFor dist Γ :=
  Iff.rfl

/-- MR1655834 (`BD`) and MR1676043 (`SM`): `IsFiniteUnionSeparated Γ` is
`IsFiniteUnionSeparatedFor dist Γ`. -/
theorem exists_iUnion_le_dist_iff_isFiniteUnionSeparatedFor {X : Type*} [PseudoMetricSpace X]
    (Γ : Set X) :
    (∃ (n : ℕ) (Γs : Fin n → Set X),
      (∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Γs i, ∀ b ∈ Γs i, a ≠ b → δ ≤ dist a b) ∧ Γ = ⋃ i, Γs i) ↔
      IsFiniteUnionSeparatedFor dist Γ :=
  Iff.rfl

/-- MR1923965 (`FF`): `IsSeparated Λ` for `Λ ⊆ ℝ` is separation for `dist`. -/
theorem exists_le_abs_sub_iff_isSeparatedFor (Λ : Set ℝ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|) ↔ IsSeparatedFor dist Λ :=
  Iff.rfl

/-- MR1682065 (`OCS`): `IsSeparated Λ` is separation for `σ(a, b) = |a - b| / (1 + |a - b̄|)`. -/
theorem exists_le_sigmaDist_iff_isSeparatedFor (Λ : Set ℂ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ / (1 + ‖a - conj b‖)) ↔
      IsSeparatedFor (fun a b : ℂ ↦ ‖a - b‖ / (1 + ‖a - conj b‖)) Λ :=
  Iff.rfl

/-- Separation for `σ(a, b) = |a - b| / (1 + |a - b̄|)` implies Euclidean separation. -/
theorem IsSeparatedFor.dist_of_div_one_add {Λ : Set ℂ}
    (h : IsSeparatedFor (fun a b : ℂ ↦ ‖a - b‖ / (1 + ‖a - conj b‖)) Λ) :
    IsSeparatedFor dist Λ :=
  h.of_le one_pos fun a _ b _ _ ↦ by
    rw [one_mul, dist_eq_norm]
    exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

/-- The expression `‖a - b‖ / ‖1 - ā b‖` of the pseudo-hyperbolic distance used by MR1949832 is
Tau Ceti's `pseudoHyperbolicExpr`. -/
theorem norm_sub_div_eq_pseudoHyperbolicExpr (a b : ℂ) :
    ‖a - b‖ / ‖1 - conj a * b‖ = TauCeti.pseudoHyperbolicExpr a b := by
  rw [TauCeti.pseudoHyperbolicExpr_def, norm_div]
  congr 1
  rw [← norm_conj (1 - conj b * a), map_sub, map_one, map_mul, conj_conj, mul_comm]

/-- The expression `‖(a - b) / (1 - b ā)‖`, `rho` of MR2086705, is Tau Ceti's
`pseudoHyperbolicExpr`. -/
theorem norm_div_eq_pseudoHyperbolicExpr (a b : ℂ) :
    ‖(a - b) / (1 - b * conj a)‖ = TauCeti.pseudoHyperbolicExpr a b := by
  rw [← norm_sub_div_eq_pseudoHyperbolicExpr, norm_div, mul_comm]

/-- MR1949832 (`OC`): `IsDiskSeparated Γ` is separation in the pseudo-hyperbolic distance of a
subset of the disc. -/
theorem exists_le_norm_div_norm_iff_isSeparatedFor (Γ : Set ℂ) :
    (Γ ⊆ ball 0 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b →
      ε ≤ ‖a - b‖ / ‖1 - conj a * b‖) ↔
      Γ ⊆ ball 0 1 ∧ IsSeparatedFor TauCeti.pseudoHyperbolicExpr Γ := by
  simp only [norm_sub_div_eq_pseudoHyperbolicExpr, IsSeparatedFor, gt_iff_lt]

/-- The expression `‖(a - b) / (1 - ā b)‖`, `pseudoHyp` of MR1655834 (`BOC`), is Tau Ceti's
`pseudoHyperbolicExpr`. -/
theorem norm_div_one_sub_conj_mul_eq_pseudoHyperbolicExpr (a b : ℂ) :
    ‖(a - b) / (1 - conj a * b)‖ = TauCeti.pseudoHyperbolicExpr a b := by
  rw [norm_div, norm_sub_div_eq_pseudoHyperbolicExpr]

/-- MR1655834 (`BOC`): `IsDiskSeparated Γ` is separation in the pseudo-hyperbolic distance of a
subset of the disc. -/
theorem exists_le_norm_div_one_sub_conj_mul_iff_isSeparatedFor (Γ : Set ℂ) :
    (Γ ⊆ ball 0 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b →
      ε ≤ ‖(a - b) / (1 - conj a * b)‖) ↔
      Γ ⊆ ball 0 1 ∧ IsSeparatedFor TauCeti.pseudoHyperbolicExpr Γ := by
  simp only [norm_div_one_sub_conj_mul_eq_pseudoHyperbolicExpr, IsSeparatedFor, gt_iff_lt]

/-- MR2086705 (`IsSeparatedSeq Λ`): separation for `rho` of a subset of the disc. -/
theorem exists_le_norm_div_iff_isSeparatedFor (Λ : Set ℂ) :
    (Λ ⊆ ball 0 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b →
      δ ≤ ‖(a - b) / (1 - b * conj a)‖) ↔
      Λ ⊆ ball 0 1 ∧ IsSeparatedFor TauCeti.pseudoHyperbolicExpr Λ := by
  simp only [norm_div_eq_pseudoHyperbolicExpr, IsSeparatedFor, gt_iff_lt]

/-- MR2006561 (`IsRhoSeparated μ Λ`, with `ρ = massRadius μ`): `δ max (ρ a) (ρ b) ≤ |a - b|` is
separation for the scaled distance `dist a b / ρ a`, provided that `ρ > 0` on `Λ`. -/
theorem exists_mul_max_le_dist_iff_isSeparatedFor {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ}
    {Λ : Set X} (hρ : ∀ a ∈ Λ, 0 < ρ a) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ * max (ρ a) (ρ b) ≤ dist a b) ↔
      IsSeparatedFor (fun a b ↦ dist a b / ρ a) Λ := by
  refine exists_congr fun δ ↦ and_congr_right fun hδ ↦ ⟨fun h a ha b hb hab ↦ ?_,
    fun h a ha b hb hab ↦ ?_⟩
  · rw [le_div_iff₀ (hρ a ha)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans (h a ha b hb hab)
  · have h1 := (le_div_iff₀ (hρ a ha)).1 (h a ha b hb hab)
    have h2 := (le_div_iff₀ (hρ b hb)).1 (h b hb a ha hab.symm)
    rw [dist_comm] at h2
    rcases max_cases (ρ a) (ρ b) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption

/-! ## Beurling densities with open balls -/

/-- MR1655834 (`BD.upperDensity μ Γ`): the upper density of the quotients `ν B / μ B` of balls, with
`ν` the counting measure of `Γ`. -/
theorem limsup_encard_ball_eq_upperDensity {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) (Γ : Set X) :
    limsup (fun r : ℝ ↦ ⨆ z : X, ((Γ ∩ ball z r).encard : ℝ≥0∞) / μ (ball z r)) atTop =
      upperDensity univ (ballQuotient dist (Measure.count.restrict Γ) μ) atTop := by
  simp only [upperDensity, ballQuotient, dBall_dist,
    count_restrict_apply_eq_encard Γ measurableSet_ball, mem_univ, iSup_pos]

/-- MR1655834 (`BD.lowerDensity μ Γ`) and MR1676043 (`SM.lowerDensity ν Γ`, where the measure `ν`
is the `μ` here): the lower density of the quotients of balls. -/
theorem liminf_encard_ball_eq_lowerDensity {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) (Γ : Set X) :
    liminf (fun r : ℝ ↦ ⨅ z : X, ((Γ ∩ ball z r).encard : ℝ≥0∞) / μ (ball z r)) atTop =
      lowerDensity univ (ballQuotient dist (Measure.count.restrict Γ) μ) atTop := by
  simp only [lowerDensity, ballQuotient, dBall_dist,
    count_restrict_apply_eq_encard Γ measurableSet_ball, mem_univ, iInf_pos]

/-! ## Closed balls of scaled radius -/

section Closed

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {ρ : X → ℝ} {ν μ : Measure X}

/-- The quotient `ν (closedBall z (r ρ z)) / μ (ball z (r ρ z))`: closed balls in the numerator,
open balls in the denominator. -/
def closedBallDivBallQuotient (ρ : X → ℝ) (ν μ : Measure X) (r : ℝ) (z : X) : ℝ≥0∞ :=
  ν (closedBall z (r * ρ z)) / μ (ball z (r * ρ z))

/-- `closedBallDivBallQuotient` is a kernel quotient. -/
theorem closedBallDivBallQuotient_eq_kernelQuotient [OpensMeasurableSpace X] :
    closedBallDivBallQuotient ρ ν μ = kernelQuotient
      (fun r z w ↦ (closedBall z (r * ρ z)).indicator 1 w) ν
      (fun r z ↦ μ (ball z (r * ρ z))) := by
  ext r z
  rw [closedBallDivBallQuotient, kernelQuotient, lintegral_indicator_one measurableSet_closedBall]

/-- `closedBallDivBallQuotient` is a quotient of sets. -/
theorem closedBallDivBallQuotient_eq_setQuotient :
    closedBallDivBallQuotient ρ ν μ = setQuotient (fun r z ↦ closedBall z (r * ρ z)) ν
      (fun r z ↦ μ (ball z (r * ρ z))) :=
  rfl

/-- MR2006561 (`MMO.upperDensity μ Λ`, `ρ = massRadius μ`, and `upperDensityWith μ ρ Λ`). -/
theorem limsup_encard_closedBall_eq_upperDensity [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (ρ : X → ℝ) (Λ : Set X) :
    limsup (fun r : ℝ ↦ ⨆ z : X,
        ((Λ ∩ closedBall z (r * ρ z)).encard : ℝ≥0∞) / μ (ball z (r * ρ z))) atTop =
      upperDensity univ (closedBallDivBallQuotient ρ (Measure.count.restrict Λ) μ) atTop := by
  simp only [upperDensity, closedBallDivBallQuotient,
    count_restrict_apply_eq_encard Λ measurableSet_closedBall, mem_univ, iSup_pos]

/-- MR2006561 (`MMO.lowerDensity μ Λ`, `ρ = massRadius μ`, and `lowerDensityWith μ ρ Λ`). -/
theorem liminf_encard_closedBall_eq_lowerDensity [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (ρ : X → ℝ) (Λ : Set X) :
    liminf (fun r : ℝ ↦ ⨅ z : X,
        ((Λ ∩ closedBall z (r * ρ z)).encard : ℝ≥0∞) / μ (ball z (r * ρ z))) atTop =
      lowerDensity univ (closedBallDivBallQuotient ρ (Measure.count.restrict Λ) μ) atTop := by
  simp only [lowerDensity, closedBallDivBallQuotient,
    count_restrict_apply_eq_encard Λ measurableSet_closedBall, mem_univ, iInf_pos]

private theorem le_of_forall_one_lt_le_mul {a b : ℝ≥0∞} (h : ∀ c, 1 < c → c ≠ ∞ → a ≤ c * b) :
    a ≤ b := by
  have ht : Tendsto (fun c : ℝ≥0∞ ↦ c * b) (𝓝[>] 1) (𝓝 (1 * b)) :=
    ENNReal.Tendsto.mul_const (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inl one_ne_zero)
  rw [one_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ENNReal.one_lt_top)] with c h1 h2
  exact h c h1 (ne_of_lt h2)

/-- The closed ball quotient at radius `r` is at most `c` times the open one at radius `r + 1`. -/
private theorem closedBallDivBallQuotient_le_mul {r : ℝ} {z : X} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (hz : 0 < ρ z)
    (h : μ (ball z ((r + 1) * ρ z)) ≤ c * μ (ball z (r * ρ z))) :
    closedBallDivBallQuotient ρ ν μ r z ≤
      c * ballQuotient (fun a b ↦ dist a b / ρ a) ν μ (r + 1) z := by
  rw [ballQuotient_dist_div hz, closedBallDivBallQuotient, ← mul_div_assoc,
    ← ENNReal.mul_div_mul_left (ν (closedBall z (r * ρ z))) (μ (ball z (r * ρ z))) hc0 hc]
  exact ENNReal.div_le_div (mul_le_mul_right
    (measure_mono (closedBall_subset_ball (by nlinarith))) _) h

/-- The open ball quotient is at most the closed one. -/
private theorem ballQuotient_le_closedBallDivBallQuotient {r : ℝ} {z : X} (hz : 0 < ρ z) :
    ballQuotient (fun a b ↦ dist a b / ρ a) ν μ r z ≤ closedBallDivBallQuotient ρ ν μ r z := by
  rw [ballQuotient_dist_div hz]
  exact ENNReal.div_le_div_right (measure_mono ball_subset_closedBall) _

/-- Closed and open balls in the numerator give the same upper density if the ratios
`μ (ball z ((r+1) ρ z)) / μ (ball z (r ρ z))` tend to `1` uniformly. -/
theorem upperDensity_closedBallDivBallQuotient_eq (hρ : ∀ z, 0 < ρ z)
    (h : ∀ c : ℝ≥0∞, 1 < c → ∀ᶠ r in atTop, ∀ z,
      μ (ball z ((r + 1) * ρ z)) ≤ c * μ (ball z (r * ρ z))) :
    upperDensity univ (closedBallDivBallQuotient ρ ν μ) atTop =
      upperDensity univ (ballQuotient (fun a b ↦ dist a b / ρ a) ν μ) atTop := by
  refine le_antisymm (le_of_forall_one_lt_le_mul fun c h1 hc ↦ ?_)
    (upperDensity_mono (Eventually.of_forall fun _ z _ ↦
      ballQuotient_le_closedBallDivBallQuotient (hρ z)))
  refine upperDensity_le_mul_of_eventually_le hc (φ := fun r ↦ r + 1)
    (tendsto_atTop_add_const_right _ _ tendsto_id) ((h c h1).mono fun r hr z _ ↦ ?_)
  exact closedBallDivBallQuotient_le_mul (zero_lt_one.trans h1).ne' hc (hρ z) (hr z)

/-- Closed and open balls in the numerator give the same lower density if the ratios
`μ (ball z ((r+1) ρ z)) / μ (ball z (r ρ z))` tend to `1` uniformly. -/
theorem lowerDensity_closedBallDivBallQuotient_eq (hρ : ∀ z, 0 < ρ z)
    (h : ∀ c : ℝ≥0∞, 1 < c → ∀ᶠ r in atTop, ∀ z,
      μ (ball z ((r + 1) * ρ z)) ≤ c * μ (ball z (r * ρ z))) :
    lowerDensity univ (closedBallDivBallQuotient ρ ν μ) atTop =
      lowerDensity univ (ballQuotient (fun a b ↦ dist a b / ρ a) ν μ) atTop := by
  refine le_antisymm (le_of_forall_one_lt_le_mul fun c h1 hc ↦ ?_)
    (lowerDensity_mono (Eventually.of_forall fun _ z _ ↦
      ballQuotient_le_closedBallDivBallQuotient (hρ z)))
  have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  refine lowerDensity_le_mul_of_eventually_le (zero_lt_one.trans h1).ne' hc hsub
    ((hsub.eventually (h c h1)).mono fun r hr z _ ↦ ?_)
  have := closedBallDivBallQuotient_le_mul (ν := ν) (zero_lt_one.trans h1).ne' hc (hρ z) (hr z)
  rwa [sub_add_cancel] at this

end Closed

/-! ## Logarithmic densities of the unit disc -/

/-- The quotient `∫_{ρ(w, z) < r} (1 - ρ(w, z)) dν(w) / log (1/(1 - r))`, with `ρ` the
pseudo-hyperbolic distance `pseudoHyperbolicExpr`. The set `{w | ρ(w, z) < r}` also contains points
outside the unit disc (junk values of `pseudoHyperbolicExpr`, such as `ρ(1/z̄, z) = 0`); use
measures carried by the disc, such as `Measure.count.restrict Γ` with `Γ ⊆ ball 0 1`, and centres in
the disc. -/
def discLogQuotient (ν : Measure ℂ) : ℝ → ℂ → ℝ≥0∞ :=
  kernelQuotient
    (fun r z ↦ {w | TauCeti.pseudoHyperbolicExpr w z < r}.indicator
      fun w ↦ ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w z))
    ν (fun r _ ↦ ENNReal.ofReal (Real.log (1 / (1 - r))))

/-- MR2086705 (`densityQuotient Λ z r`): the logarithmic quotient of the counting measure of `Λ`. -/
theorem tsum_div_log_eq_discLogQuotient (Λ : Set ℂ) (z : ℂ) (r : ℝ) :
    (∑' a : {a | a ∈ Λ ∧ ‖(a - z) / (1 - z * conj a)‖ < r},
        ENNReal.ofReal (1 - ‖((a : ℂ) - z) / (1 - z * conj (a : ℂ))‖)) /
      ENNReal.ofReal (Real.log (1 / (1 - r))) = discLogQuotient (Measure.count.restrict Λ) r z := by
  simp only [discLogQuotient, kernelQuotient, lintegral_count_restrict]
  congr 1
  set p := TauCeti.pseudoHyperbolicExpr
  set f : ℂ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (1 - p a z)
  have hn : ∀ a : ℂ, ‖(a - z) / (1 - z * conj a)‖ = p a z :=
    fun a ↦ norm_div_eq_pseudoHyperbolicExpr a z
  have hs : {a | a ∈ Λ ∧ ‖(a - z) / (1 - z * conj a)‖ < r} = Λ ∩ {a | p a z < r} := by
    ext a
    rw [mem_ofPred_eq, hn]
    rfl
  simp only [hn]
  calc _ = ∑' a : (Λ ∩ {a | p a z < r} : Set ℂ), f a := tsum_congr_set_coe f hs
    _ = ∑' a : Λ, {a | p a z < r}.indicator f a := by
      rw [tsum_subtype _ f, ← indicator_indicator, ← tsum_subtype]

/-- MR2086705 (`upperDensity Λ`). -/
theorem limsup_tsum_div_log_eq_upperDensity (Λ : Set ℂ) :
    limsup (fun r : ℝ ↦ ⨆ z ∈ ball (0 : ℂ) 1,
        (∑' a : {a | a ∈ Λ ∧ ‖(a - z) / (1 - z * conj a)‖ < r},
          ENNReal.ofReal (1 - ‖((a : ℂ) - z) / (1 - z * conj (a : ℂ))‖)) /
        ENNReal.ofReal (Real.log (1 / (1 - r)))) (𝓝[<] 1) =
      upperDensity (ball 0 1) (discLogQuotient (Measure.count.restrict Λ)) (𝓝[<] 1) := by
  simp only [tsum_div_log_eq_discLogQuotient, upperDensity]

/-- MR2086705 (`lowerDensity Λ`). -/
theorem liminf_tsum_div_log_eq_lowerDensity (Λ : Set ℂ) :
    liminf (fun r : ℝ ↦ ⨅ z ∈ ball (0 : ℂ) 1,
        (∑' a : {a | a ∈ Λ ∧ ‖(a - z) / (1 - z * conj a)‖ < r},
          ENNReal.ofReal (1 - ‖((a : ℂ) - z) / (1 - z * conj (a : ℂ))‖)) /
        ENNReal.ofReal (Real.log (1 / (1 - r)))) (𝓝[<] 1) =
      lowerDensity (ball 0 1) (discLogQuotient (Measure.count.restrict Λ)) (𝓝[<] 1) := by
  simp only [tsum_div_log_eq_discLogQuotient, lowerDensity]

/-! ## Densities of strips -/

/-- The quotient `ν {t < Re w < t + r, |Im w| < A} / r`; the centres `t` are real. -/
def stripQuotient (ν : Measure ℂ) (A : ℝ) : ℝ → ℝ → ℝ≥0∞ :=
  kernelQuotient
    (fun r t w ↦ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}.indicator 1 w)
    ν (fun r _ ↦ ENNReal.ofReal r)

/-- `stripQuotient` is a quotient of sets. -/
theorem stripQuotient_eq_setQuotient (ν : Measure ℂ) (A : ℝ) :
    stripQuotient ν A = setQuotient (fun r t ↦ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}) ν
      (fun r _ ↦ ENNReal.ofReal r) := by
  ext r t
  have hm : MeasurableSet {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A} :=
    IsOpen.measurableSet <| (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt continuous_im.abs continuous_const))
  rw [stripQuotient, kernelQuotient, setQuotient, lintegral_indicator_one hm]

/-- `stripQuotient` of the counting measure counts the points in the rectangle. -/
theorem stripQuotient_count (Λ : Set ℂ) (A r t : ℝ) :
    stripQuotient (Measure.count.restrict Λ) A r t =
      ((Λ ∩ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}).encard : ℝ≥0∞) /
        ENNReal.ofReal r := by
  have hm : MeasurableSet {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A} :=
    IsOpen.measurableSet <| (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt continuous_im.abs continuous_const))
  rw [stripQuotient_eq_setQuotient, setQuotient, count_restrict_apply_eq_encard Λ hm]

/-- MR1682065 (`OCS.upperDensity Λ`, with `rect` and `nPlus` unfolded). -/
theorem iSup_limsup_encard_rect_eq_upperDensity (Λ : Set ℂ) :
    ⨆ A : ℝ, limsup (fun r : ℝ ↦
        (⨆ t : ℝ, ((Λ ∩ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}).encard : ℝ≥0∞)) /
          ENNReal.ofReal r) atTop =
      ⨆ A : ℝ, upperDensity univ (stripQuotient (Measure.count.restrict Λ) A) atTop := by
  simp only [upperDensity, stripQuotient_count, mem_univ, iSup_pos, ENNReal.iSup_div]

/-- MR1682065 (`OCS.lowerDensity Λ`, with `rect` and `nMinus` unfolded). -/
theorem iSup_liminf_encard_rect_eq_lowerDensity (Λ : Set ℂ) :
    ⨆ A : ℝ, liminf (fun r : ℝ ↦
        (⨅ t : ℝ, ((Λ ∩ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}).encard : ℝ≥0∞)) /
          ENNReal.ofReal r) atTop =
      ⨆ A : ℝ, lowerDensity univ (stripQuotient (Measure.count.restrict Λ) A) atTop := by
  refine iSup_congr fun A ↦ liminf_congr ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [stripQuotient_count, mem_univ, iInf_pos, div_eq_mul_inv]
  exact ENNReal.iInf_mul_of_ne (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hr).ne')

end AnalysisToolkit
