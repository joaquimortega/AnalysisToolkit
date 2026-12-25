/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Fourier
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Averages over translations

For a probability measure `ν` on a group with a left invariant measure, the operator
`f ↦ ∫ f(ζ z) dν(ζ)` is a contraction of `L^p`, `1 ≤ p ≤ ∞`. On the torus it multiplies the
Fourier coefficients by the integrals of the monomials with respect to `ν`.

## Main results

* `AnalysisToolkit.measurePreserving_prod_comp_mul`: translation by a random element preserves a
  left invariant measure.
* `AnalysisToolkit.eLpNorm_translationAverage_le`: the contraction property.
* `AnalysisToolkit.Torus.coeff_translationAverage`: the Fourier coefficients of an average.

**Provenance.** Formalization of MR4608510, `HilbertPoints/Torus/{Average,Sufficiency}.lean`, copied
there from MR4386412, `IdempotentHardy/{Average,Sufficiency}.lean`, same author. Changed here: the
contraction property is proved on any group with a left invariant measure and for vector-valued
functions, and translation by a random element is stated for any measurable family of translations.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public section

namespace AnalysisToolkit

section Group

variable {G E Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace Y] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
  {p : ℝ≥0∞} {f g : G → E}

/-- Translation by a random element preserves a left invariant measure: if `ν` is a probability
measure and `g` is measurable, then `(y, x) ↦ g y * x` maps `ν ⊗ μ` to `μ`. -/
theorem measurePreserving_prod_comp_mul (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (ν : Measure Y) [IsProbabilityMeasure ν] {g : Y → G} (hg : Measurable g) :
    MeasurePreserving (fun x : Y × G ↦ g x.1 * x.2) (ν.prod μ) μ := by
  have h := (MeasurePreserving.id ν).skew_product (μc := μ) (μd := μ)
    (g := fun (y : Y) (x : G) ↦ g y * x) ((hg.comp measurable_fst).mul measurable_snd)
    (.of_forall fun y ↦ (measurePreserving_mul_left μ (g y)).map_eq)
  exact (measurePreserving_snd (μ := ν) (ν := μ)).comp h

variable (ν : Measure G)

/-- A property that holds a.e. holds at `ζ z` for a.e. `z` and `ν`-a.e. `ζ`. -/
private theorem ae_ae_mul [SFinite ν] {P : G → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂μ, ∀ᵐ ζ ∂ν, P (ζ * z) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae <|
      (Measure.quasiMeasurePreserving_snd.comp
        (measurePreserving_prod_mul ν μ).quasiMeasurePreserving).ae h

/-- The averages of two functions that are a.e. equal are a.e. equal. -/
theorem translationAverage_congr_ae [SFinite ν] (h : f =ᵐ[μ] g) :
    translationAverage ν f =ᵐ[μ] translationAverage ν g :=
  (ae_ae_mul ν h).mono fun _ hz ↦ integral_congr_ae hz

/-- The average of an a.e. strongly measurable function is a.e. strongly measurable. -/
theorem aestronglyMeasurable_translationAverage [SFinite ν] (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (translationAverage ν f) μ := by
  have hg : StronglyMeasurable (translationAverage ν (hf.mk f)) :=
    StronglyMeasurable.integral_prod_right (f := fun z ζ : G ↦ hf.mk f (ζ * z))
      (hf.stronglyMeasurable_mk.comp_measurable (measurable_snd.mul measurable_fst))
  exact hg.aestronglyMeasurable.congr (translationAverage_congr_ae ν hf.ae_eq_mk).symm

/-- **Averaging over translations is a contraction of `L^p`**, `1 ≤ p ≤ ∞`: if `ν` is a probability
measure, the `L^p` norm of the average of `f` is at most that of `f`. -/
theorem eLpNorm_translationAverage_le [IsProbabilityMeasure ν] (hp : 1 ≤ p) :
    eLpNorm (translationAverage ν f) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  rw [eLpNorm_congr_ae (translationAverage_congr_ae ν hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_translationAverage ν hg.aestronglyMeasurable),
      eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_ae_mul ν (ae_le_eLpNormEssSup (f := g) (μ := μ))] with z hz
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    exact (lintegral_mono_ae hz).trans (by simp)
  have hm : AEStronglyMeasurable (fun x : G × G ↦ g (x.2 * x.1)) (μ.prod ν) :=
    (hg.comp_measurable (measurable_snd.mul measurable_fst)).aestronglyMeasurable
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
    (F := fun z ζ : G ↦ g (ζ * z)) hm hp hp_top).trans_eq ?_
  have h (ζ : G) : eLpNorm (fun z ↦ g (ζ * z)) p μ = eLpNorm g p μ :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (measurePreserving_mul_left μ ζ)
  simp [h, g]

/-- The average of a function of `L^p`, `1 ≤ p ≤ ∞`, for a probability measure is in `L^p`. -/
theorem memLp_translationAverage [IsProbabilityMeasure ν] (hp : 1 ≤ p) (hf : MemLp f p μ) :
    MemLp (translationAverage ν f) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    ((eLpNorm_translationAverage_le ν hp).trans_lt hf.eLpNorm_lt_top)

end Group

namespace Torus

variable {ι : Type*} [Countable ι]

/-- The Fourier coefficient at `α` of the average of an integrable function `f` for a finite measure
`ν` is `∫ ζ^α dν(ζ)` times the coefficient of `f` at `α`. -/
theorem coeff_translationAverage (ν : Measure (ι → Circle)) [IsFiniteMeasure ν]
    {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) (α : ι →₀ ℤ) :
    coeff (translationAverage ν f) α = (∫ ζ, mono α ζ ∂ν) * coeff f α := by
  have hmul (ζ z : ι → Circle) : conj (mono α z) = mono α ζ * conj (mono α (ζ * z)) := by
    rw [mono_apply_mul, map_mul, ← mul_assoc, Complex.mul_conj', norm_mono]
    simp
  have hint : Integrable (Function.uncurry fun z ζ : ι → Circle ↦ f (ζ * z) * conj (mono α z))
      ((haarT ι).prod ν) := by
    have h : Integrable (fun x : (ι → Circle) × (ι → Circle) ↦ f (x.1 * x.2))
        (ν.prod (haarT ι)) :=
      (measurePreserving_prod_mul ν (haarT ι)).integrable_comp_of_integrable (hf.comp_snd ν)
    exact h.swap.mul_bdd (c := 1)
      (Complex.continuous_conj.comp
        ((continuous_mono α).comp continuous_fst)).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [norm_mono])
  have hinner (ζ : ι → Circle) :
      ∫ z, f (ζ * z) * conj (mono α z) ∂haarT ι = mono α ζ * coeff f α := by
    have h (z : ι → Circle) : f (ζ * z) * conj (mono α z) =
        mono α ζ * (f (ζ * z) * conj (mono α (ζ * z))) := by
      rw [hmul ζ z, mul_left_comm]
    simp only [h]
    rw [integral_const_mul,
      integral_mul_left_eq_self (μ := haarT ι) (fun x ↦ f x * conj (mono α x)) ζ, coeff]
  simp only [coeff, translationAverage, ← integral_mul_const]
  rw [integral_integral_swap hint]
  simp only [hinner, integral_mul_const, coeff]

end Torus

end AnalysisToolkit
