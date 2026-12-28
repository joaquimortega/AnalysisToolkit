/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The layer-cake formula for real functions of either sign

Mathlib's layer-cake formula (`MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul`) is for
nonnegative functions and integrates the levels from `0`. Here the function `u` is real and the
levels are integrated from `-∞`.

## Main results

* `AnalysisToolkit.sigmaFinite_of_measure_superlevel_lt_top`: a measure for which all the
  superlevel sets of one function are finite is σ-finite.
* `AnalysisToolkit.lintegral_setLIntegral_Iic_eq`:
  `∫ (∫_{(-∞, u x]} k dν) dm x = ∫ k t · m {t ≤ u} dν t`.
* `AnalysisToolkit.setLIntegral_Iic_ofReal_of_hasDerivAt`: if `K' = k ≥ 0` and `K → 0` at `-∞`,
  then `∫_{(-∞, y]} k = K y`.
* `AnalysisToolkit.lintegral_ofReal_comp_eq_of_hasDerivAt`: for such `K`,
  `∫ K (u x) dm x = ∫ k t · m {t ≤ u} dt`.

**Provenance.** MR4929479, `Monotonicity/Crossing.lean` (same author, Apache-2.0). The first lemma
is stated for functions with values in a preorder, the second for any s-finite measure on `ℝ`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u : X → ℝ}

/-- A measure for which all the superlevel sets of one function are finite is σ-finite. The
function need not be measurable. -/
theorem sigmaFinite_of_measure_superlevel_lt_top {β : Type*} [Preorder β] [Nonempty β]
    [IsCodirectedOrder β] [(atBot : Filter β).IsCountablyGenerated] {u : X → β}
    (h : ∀ t, m {x | t ≤ u x} < ⊤) : SigmaFinite m := by
  obtain ⟨t, ht⟩ := exists_seq_tendsto (atBot : Filter β)
  refine Measure.sigmaFinite_of_countable (S := range fun n ↦ {x | t n ≤ u x})
    (countable_range _) (forall_mem_range.2 fun n ↦ h _) ?_
  refine sUnion_eq_univ_iff.2 fun x ↦ ?_
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_le_atBot (u x))).exists
  exact ⟨_, mem_range_self n, hn⟩

/-- **Layer cake from `-∞`**: `∫ (∫_{(-∞, u x]} k dν) dm x = ∫ k t · m {t ≤ u} dν t`. -/
theorem lintegral_setLIntegral_Iic_eq [SFinite m] {ν : Measure ℝ} [SFinite ν]
    (hu : AEMeasurable u m) {k : ℝ → ℝ≥0∞} (hk : AEMeasurable k ν) :
    ∫⁻ x, (∫⁻ t in Iic (u x), k t ∂ν) ∂m = ∫⁻ t, k t * m {x | t ≤ u x} ∂ν := by
  obtain ⟨v, hv, huv⟩ := hu
  obtain ⟨j, hj, hkj⟩ := hk
  have hS : MeasurableSet {p : X × ℝ | p.2 ≤ v p.1} :=
    measurableSet_le measurable_snd (hv.comp measurable_fst)
  have hf : Measurable fun p : X × ℝ ↦ {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) p :=
    (hj.comp measurable_snd).indicator hS
  have h1 : ∫⁻ x, (∫⁻ t in Iic (u x), k t ∂ν) ∂m = ∫⁻ x, (∫⁻ t in Iic (v x), j t ∂ν) ∂m := by
    refine lintegral_congr_ae (huv.mono fun x hx ↦ ?_)
    simp only [hx]
    exact lintegral_congr_ae (ae_restrict_of_ae hkj)
  have h2 : ∫⁻ t, k t * m {x | t ≤ u x} ∂ν = ∫⁻ t, j t * m {x | t ≤ v x} ∂ν := by
    refine lintegral_congr_ae (hkj.mono fun t ht ↦ ?_)
    have : m {x | t ≤ u x} = m {x | t ≤ v x} :=
      measure_congr (eventuallyEqSet_iff.2 (huv.mono fun x hx ↦ by simp [hx]))
    simp only [ht, this]
  rw [h1, h2]
  calc ∫⁻ x, (∫⁻ t in Iic (v x), j t ∂ν) ∂m
      = ∫⁻ x, ∫⁻ t, {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) (x, t) ∂ν ∂m := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_Iic]
        rfl
    _ = ∫⁻ t, ∫⁻ x, {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) (x, t) ∂m ∂ν :=
        lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ t, j t * m {x | t ≤ v x} ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator_const (measurableSet_le measurable_const hv)]
        rfl

/-- If `K' = k ≥ 0` and `K → 0` at `-∞`, then `∫_{(-∞, y]} k = K y`. -/
theorem setLIntegral_Iic_ofReal_of_hasDerivAt {K k : ℝ → ℝ} (hK : ∀ t, HasDerivAt K (k t) t)
    (h0 : ∀ t, 0 ≤ k t) (hlim : Tendsto K atBot (𝓝 0)) (y : ℝ) :
    ∫⁻ t in Iic y, ENNReal.ofReal (k t) = ENNReal.ofReal (K y) := by
  have hcont : Continuous K := continuous_iff_continuousAt.2 fun t ↦ (hK t).continuousAt
  have hmono : Monotone K := monotone_of_hasDerivAt_nonneg hK h0
  have hK0 : ∀ t, 0 ≤ K t := fun t ↦
    le_of_tendsto hlim ((eventually_le_atBot t).mono fun s hs ↦ hmono hs)
  have hint : ∀ a, IntegrableOn k (Ioc a y) := fun a ↦
    intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn (fun t _ ↦ hK t)
      fun t _ ↦ h0 t
  have hI : IntegrableOn k (Iic y) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (l := atBot) (a := id) (K y) y
      hint tendsto_id ((eventually_le_atBot y).mono fun a ha ↦ ?_)
    have h1 : ∫ t in a..y, ‖k t‖ = ∫ t in a..y, k t :=
      intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (h0 t)
    rw [id, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hK t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 (hint a))]
    linarith [hK0 a]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h0),
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hK t) hI hlim, sub_zero]

/-- **Layer cake for a primitive**: if `K' = k ≥ 0` and `K → 0` at `-∞`, then
`∫ K (u x) dm x = ∫ k t · m {t ≤ u} dt`. -/
theorem lintegral_ofReal_comp_eq_of_hasDerivAt [SFinite m] (hu : AEMeasurable u m) {K k : ℝ → ℝ}
    (hK : ∀ t, HasDerivAt K (k t) t) (h0 : ∀ t, 0 ≤ k t) (hlim : Tendsto K atBot (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (K (u x)) ∂m = ∫⁻ t, ENNReal.ofReal (k t) * m {x | t ≤ u x} := by
  have hk : k = deriv K := funext fun t ↦ (hK t).deriv.symm
  have hkm : Measurable fun t ↦ ENNReal.ofReal (k t) :=
    hk ▸ (measurable_deriv K).ennreal_ofReal
  rw [← lintegral_setLIntegral_Iic_eq hu hkm.aemeasurable]
  exact lintegral_congr fun x ↦ (setLIntegral_Iic_ofReal_of_hasDerivAt hK h0 hlim _).symm

end AnalysisToolkit
