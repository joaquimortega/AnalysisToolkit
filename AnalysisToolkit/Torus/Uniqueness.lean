/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Fourier
import AnalysisToolkit.Torus.CircleUniqueness

/-!
# Nonzero functions of `H^1` of the torus vanish only on null sets

A function of the Hardy space `H^p`, `p ≥ 1`, of the torus `ι → Circle`, `ι` countable, that is not
zero almost everywhere is different from zero almost everywhere. The proof uses the theorem on the
circle in each variable to show that the set of zeros is invariant under the rotations of every
variable.

## Main results

* `AnalysisToolkit.Torus.MemHardy.ae_ne_zero`.

**Provenance.** Formalization of MR4608510, `HilbertPoints/Torus/Nonvanishing.lean`, copied there
from MR4386412, `IdempotentHardy/Nonvanishing.lean`, same author. Changed here: every exponent
`p ≥ 1` instead of `p = 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public section

namespace AnalysisToolkit.Torus

section Torus

variable {ι : Type*} [Countable ι] [DecidableEq ι]

/-- The Fourier coefficient of a rotated function. -/
private theorem integral_rotate_mul_conj_mono (g : (ι → Circle) → ℂ) (β : ι →₀ ℤ) (i : ι)
    (w : Circle) : ∫ z, g (z * Pi.mulSingle i w) * conj (mono β z) ∂haarT ι =
      coeff g β * (w : ℂ) ^ β i := by
  have h := coeff_translate (Pi.mulSingle i w) g β
  rw [mono_mulSingle, mul_comm] at h
  simp only [fun z : ι → Circle ↦ mul_comm (Pi.mulSingle i w) z] at h
  exact h

/-- For a function `g` of `H^1` and almost every `z`, the values of `g` at the rotations of `z` in
the `i`-th variable vanish for almost all angles or for almost none. -/
private theorem ae_rotate_eq_zero_or_ne_zero {g : (ι → Circle) → ℂ} (hg : MemHardy 1 g)
    (i : ι) : ∀ᵐ z ∂haarT ι,
      (∀ᵐ w : Circle ∂haarC, g (z * Pi.mulSingle i w) = 0) ∨
        ∀ᵐ w : Circle ∂haarC, g (z * Pi.mulSingle i w) ≠ 0 := by
  have hgi : Integrable g (haarT ι) := hg.memLp.integrable le_rfl
  have hF : Integrable (fun p : (ι → Circle) × Circle ↦ g (p.1 * Pi.mulSingle i p.2))
      ((haarT ι).prod (haarC)) :=
    (measurePreserving_mul_mulSingle i).integrable_comp_of_integrable hgi
  have hFn : ∀ n : ℕ, Integrable (fun p : (ι → Circle) × Circle ↦
      g (p.1 * Pi.mulSingle i p.2) * (p.2 : ℂ) ^ (n + 1))
      ((haarT ι).prod (haarC)) := fun n ↦
    hF.mul_bdd (c := 1)
      ((measurable_subtypeVal.comp measurable_snd).pow_const _).aestronglyMeasurable
      (.of_forall fun p ↦ by simp)
  have hzero : ∀ n : ℕ, ∀ᵐ z ∂haarT ι,
      ∫ w, g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1) ∂haarC = 0 := by
    intro n
    have hc : coeff (fun z ↦ ∫ w, g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1)
        ∂haarC) = coeff (0 : (ι → Circle) → ℂ) := by
      funext β
      have hint : Integrable (Function.uncurry fun (z : ι → Circle) (w : Circle) ↦
          g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1) * conj (mono β z))
          ((haarT ι).prod (haarC)) :=
        (hFn n).mul_bdd (c := 1) (Complex.continuous_conj.comp
          ((continuous_mono β).comp continuous_fst)).aestronglyMeasurable
          (.of_forall fun p ↦ by simp [norm_mono])
      have h0 : coeff (0 : (ι → Circle) → ℂ) β = 0 := by simp [coeff]
      rw [h0, coeff]
      simp_rw [← integral_mul_const]
      rw [integral_integral_swap hint]
      have hw : ∀ w : Circle, ∫ z, g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1) *
          conj (mono β z) ∂haarT ι = coeff g β * (w : ℂ) ^ (β i + (n + 1 : ℕ)) := fun w ↦ by
        simp_rw [mul_right_comm _ ((w : ℂ) ^ (n + 1))]
        rw [integral_mul_const, integral_rotate_mul_conj_mono, zpow_add₀ w.coe_ne_zero,
          zpow_natCast, mul_assoc]
      simp_rw [hw]
      rw [integral_const_mul]
      by_cases hβ : β ∈ cone ι
      · have := hβ i
        rw [integral_coe_zpow_haarC, ite_eq_right (by omega), mul_zero]
      · rw [hg.coeff_eq_zero β hβ, zero_mul]
    filter_upwards [ae_eq_of_coeff_eq (hFn n).integral_prod_left (integrable_zero _ _ _) hc]
      with z hz using hz
  filter_upwards [ae_all_iff.2 hzero, hF.prod_right_ae] with z hz hzi
  exact ae_eq_zero_or_ae_ne_zero_circle hzi hz

/-- An integrable function which is almost everywhere constant on almost every circle in each
coordinate has no nonzero Fourier coefficient. -/
private theorem coeff_eq_zero_of_ae_rotate_const {e : (ι → Circle) → ℂ}
    (hei : Integrable e (haarT ι))
    (he : ∀ i, open scoped Classical in
      ∀ᵐ z ∂haarT ι, ∃ c : ℂ, ∀ᵐ w : Circle ∂haarC, e (z * Pi.mulSingle i w) = c)
    {β : ι →₀ ℤ} (hβ : β ≠ 0) : coeff e β = 0 := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hβ
  rw [Finsupp.zero_apply] at hi
  have hmp : MeasurePreserving (fun p : (ι → Circle) × Circle ↦ p.1 * Pi.mulSingle i p.2)
      ((haarT ι).prod (haarC)) (haarT ι) := measurePreserving_mul_mulSingle i
  have hint : Integrable (fun z ↦ e z * conj (mono β z)) (haarT ι) :=
    hei.mul_bdd (c := 1) (Complex.continuous_conj.comp (continuous_mono β)).aestronglyMeasurable
      (.of_forall fun z ↦ by simp [norm_mono])
  have hint' := hmp.integrable_comp_of_integrable hint
  have hmap := integral_map (μ := (haarT ι).prod (haarC))
    hmp.measurable.aemeasurable (f := fun z ↦ e z * conj (mono β z))
    (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  rw [coeff, hmap, integral_prod _ (by exact hint')]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [he i] with z hz
  obtain ⟨c, hc⟩ := hz
  have : ∫ w, e (z * Pi.mulSingle i w) * conj (mono β (z * Pi.mulSingle i w))
      ∂haarC =
      ∫ w : Circle, c * conj (mono β z) * (w : ℂ) ^ (-β i) ∂haarC := by
    refine integral_congr_ae (hc.mono fun w hw ↦ ?_)
    dsimp only
    rw [hw, mono_apply_mul, mono_mulSingle, map_mul, ← mul_assoc, map_zpow₀,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow']
  rw [this, integral_const_mul, integral_coe_zpow_haarC, ite_eq_right (neg_ne_zero.2 hi),
    mul_zero]
  rfl

omit [DecidableEq ι] in
/-- The zero set of a measurable function of `H^1` is null or has a null complement. -/
private theorem ae_eq_zero_or_ae_ne_zero_of_measurable {g : (ι → Circle) → ℂ}
    (hg : MemHardy 1 g) (hgm : Measurable g) :
    (∀ᵐ z ∂haarT ι, g z = 0) ∨ ∀ᵐ z ∂haarT ι, g z ≠ 0 := by
  classical
  set e : (ι → Circle) → ℂ := (g ⁻¹' {0}).indicator 1
  have hei : Integrable e (haarT ι) :=
    (integrable_const 1).indicator (hgm (measurableSet_singleton 0))
  have h1 : ∀ z, g z = 0 → e z = 1 := fun z hz ↦ indicator_of_mem (s := g ⁻¹' {0}) hz 1
  have h0 : ∀ z, g z ≠ 0 → e z = 0 := fun z hz ↦ indicator_of_notMem (s := g ⁻¹' {0}) hz 1
  have hcoeff : ∀ β : ι →₀ ℤ, β ≠ 0 → coeff e β = 0 := fun β hβ ↦
    coeff_eq_zero_of_ae_rotate_const hei
      (fun i ↦ (ae_rotate_eq_zero_or_ne_zero hg i).mono fun z hz ↦ by
        rcases hz with hz | hz
        · exact ⟨1, hz.mono fun w hw ↦ h1 _ hw⟩
        · exact ⟨0, hz.mono fun w hw ↦ h0 _ hw⟩) hβ
  have hconst : e =ᵐ[haarT ι] fun _ ↦ coeff e 0 := by
    refine ae_eq_of_coeff_eq hei (integrable_const _) (funext fun β ↦ ?_)
    by_cases hβ : β = 0
    · subst hβ
      simp [coeff, mono_zero]
    · rw [hcoeff β hβ]
      have hm := integral_mono_haarT (ι := ι) (-β)
      rw [ite_eq_right (neg_ne_zero.2 hβ)] at hm
      simp_rw [mono_neg] at hm
      rw [coeff, integral_const_mul, hm, mul_zero]
  obtain ⟨z₀, hz₀⟩ := hconst.exists
  by_cases hz : g z₀ = 0
  · refine .inl (hconst.mono fun z hz' ↦ ?_)
    by_contra h
    rw [h0 z h, ← hz₀, h1 z₀ hz] at hz'
    exact zero_ne_one hz'
  · refine .inr (hconst.mono fun z hz' h ↦ ?_)
    rw [h1 z h, ← hz₀, h0 z₀ hz] at hz'
    exact one_ne_zero hz'

end Torus

/-- A function of `H^p` of the torus, `p ≥ 1`, that is not zero almost everywhere is different
from zero almost everywhere. -/
theorem MemHardy.ae_ne_zero {ι : Type*} [Countable ι] {p : ℝ≥0∞} {f : (ι → Circle) → ℂ}
    (hf : MemHardy p f) (hp : 1 ≤ p) (h0 : ¬ f =ᵐ[haarT ι] 0) :
    ∀ᵐ z ∂haarT ι, f z ≠ 0 := by
  replace hf : MemHardy 1 f := hf.mono_exponent hp
  classical
  have hfm := hf.memLp.aestronglyMeasurable
  have hae : f =ᵐ[haarT ι] hfm.mk f := hfm.ae_eq_mk
  have hg : MemHardy 1 (hfm.mk f) :=
    ⟨hf.memLp.ae_eq hae, fun α hα ↦ by rw [← coeff_congr hae]; exact hf.coeff_eq_zero α hα⟩
  rcases ae_eq_zero_or_ae_ne_zero_of_measurable hg hfm.stronglyMeasurable_mk.measurable
    with h | h
  · exact absurd (hae.trans h) h0
  · filter_upwards [h, hae] with z hz hz'
    rwa [hz']

end AnalysisToolkit.Torus
