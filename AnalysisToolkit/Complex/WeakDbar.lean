/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.IntegrationByParts
public import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Calculus.ContDiff.Indicator

/-!
# Weak solutions of the `∂̄` equation and Weyl's lemma

API of `IsWeakDbarSol Ω u g`, the equation `∂̄u = g` in the sense of distributions, its comparison
with `TauCeti.HasWeakConjWirtingerDerivOn`, and Weyl's lemma.

## Main results

* `isWeakDbarSol_of_contDiffOn`, `DifferentiableOn.isWeakDbarSol_zero`: classical solutions.
* `IsWeakDbarSol.add`, `.neg`, `.sub`, `.const_mul`, `.mono`, `.congr`, `.congr_ae`: these do not
  need `Ω` to be open.
* `isWeakDbarSol_iff_hasWeakConjWirtingerDerivOn`: on an open set the two notions agree.
* `IsWeakDbarSol.exists_differentiableOn_ae_eq`,
  `exists_differentiableOn_ae_eq_of_integral_mul_dbar_eq_zero`, `IsWeakDbarSol.differentiableOn`:
  Weyl's lemma, deduced from `TauCeti.HasWeakConjWirtingerDerivOn.exists_differentiableOn_ae_eq`.
* `IsWeakDbarSol.ae_eq`: the right hand side `g` is unique a.e.
* `dbar_mul_of_differentiableOn`: `∂̄(H α) = H ∂̄α` for `H` holomorphic near the support of `α`.
* `IsWeakDbarSol.mul_of_differentiableOn`: `∂̄(H u) = H g` for `H` holomorphic on `Ω`.

**Provenance.** `Foundations/Wirtinger.lean` (`isWeakDbarSol_of_contDiffOn`) and
`Foundations/Weyl.lean` of MR1949832; `Foundations/HoloKernel.lean` of MR1682065;
`Dbar/Solve.lean` of MR2218984 (one direction of the comparison); same author, Apache-2.0.
The mollification proof of Weyl's lemma is replaced by Tau Ceti's theorem. The algebraic lemmas
no longer assume `Ω` open.
-/

public section

open MeasureTheory Set Complex TopologicalSpace
open scoped Topology Distributions

namespace AnalysisToolkit

variable {Ω Ω' : Set ℂ} {u u' v g g' k : ℂ → ℂ}

private theorem integrable_mul_dbar {α : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    Integrable (fun z ↦ u z * dbar α z) :=
  integrable_mul_of_locallyIntegrableOn hu
    (continuous_dbar (hα.of_le (by exact_mod_cast le_top)))
    (hasCompactSupport_dbar hc) ((tsupport_dbar_subset α).trans hs)

/-- A `C¹` function on an open set solves `∂̄u = dbar u` in the sense of distributions. -/
theorem isWeakDbarSol_of_contDiffOn (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    IsWeakDbarSol Ω u (dbar u) :=
  ⟨hu.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    (continuousOn_dbar hΩ hu).locallyIntegrableOn hΩ.measurableSet, fun _ hα hc hs ↦
      integral_mul_dbar hΩ hu (hα.of_le (by exact_mod_cast le_top)) hc hs⟩

namespace IsWeakDbarSol

/-- The sum of two weak solutions. -/
theorem add (h : IsWeakDbarSol Ω u g) (h' : IsWeakDbarSol Ω v k) :
    IsWeakDbarSol Ω (u + v) (g + k) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun α hα hc hs ↦ ?_⟩
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_dbar h.1 hα hc hs) (integrable_mul_dbar h'.1 hα hc hs),
    integral_add (integrable_mul_of_locallyIntegrableOn h.2.1 hα.continuous hc hs)
      (integrable_mul_of_locallyIntegrableOn h'.2.1 hα.continuous hc hs),
    h.2.2 α hα hc hs, h'.2.2 α hα hc hs, neg_add]

/-- A constant multiple of a weak solution. -/
theorem const_mul (h : IsWeakDbarSol Ω u g) (c : ℂ) :
    IsWeakDbarSol Ω (fun z ↦ c * u z) (fun z ↦ c * g z) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun α hα hc hs ↦ ?_⟩
  simp only [mul_assoc, integral_const_mul, h.2.2 α hα hc hs, mul_neg]

/-- The negative of a weak solution. -/
theorem neg (h : IsWeakDbarSol Ω u g) : IsWeakDbarSol Ω (-u) (-g) := by
  refine ⟨h.1.neg, h.2.1.neg, fun α hα hc hs ↦ ?_⟩
  simp only [Pi.neg_apply, neg_mul, integral_neg, h.2.2 α hα hc hs]

/-- The difference of two weak solutions. -/
theorem sub (h : IsWeakDbarSol Ω u g) (h' : IsWeakDbarSol Ω v k) :
    IsWeakDbarSol Ω (u - v) (g - k) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Weak solutions restrict to subsets. -/
theorem mono (h : IsWeakDbarSol Ω u g) (hΩ : Ω' ⊆ Ω) : IsWeakDbarSol Ω' u g :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun α hα hc hs ↦ h.2.2 α hα hc (hs.trans hΩ)⟩

/-- Both sides of `∂̄u = g` may be changed on a null subset of `Ω`. -/
theorem congr_ae (h : IsWeakDbarSol Ω u g) (hu : u =ᵐ[volume.restrict Ω] u')
    (hg : g =ᵐ[volume.restrict Ω] g') : IsWeakDbarSol Ω u' g' := by
  refine ⟨h.1.congr hu, h.2.1.congr hg, fun α hα hc hs ↦ ?_⟩
  have key : ∀ {f f' β : ℂ → ℂ}, f =ᵐ[volume.restrict Ω] f' → tsupport β ⊆ Ω →
      ∫ z, f' z * β z = ∫ z, f z * β z := by
    intro f f' β hf hβ
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (isClosed_tsupport β).measurableSet).1
      (ae_restrict_of_ae_restrict_of_subset hβ hf)] with z hz
    by_cases hzβ : z ∈ tsupport β
    · rw [hz hzβ]
    · simp [image_eq_zero_of_notMem_tsupport hzβ]
  rw [key hu ((tsupport_dbar_subset α).trans hs), key hg hs, h.2.2 α hα hc hs]

/-- Both sides of `∂̄u = g` only matter on `Ω`. -/
theorem congr (h : IsWeakDbarSol Ω u g) (hΩ : MeasurableSet Ω) (hu : EqOn u u' Ω)
    (hg : EqOn g g' Ω) : IsWeakDbarSol Ω u' g' :=
  h.congr_ae (ae_restrict_of_forall_mem hΩ hu) (ae_restrict_of_forall_mem hΩ hg)

end IsWeakDbarSol

/-- A holomorphic function on an open set is a weak solution of `∂̄H = 0`. -/
theorem _root_.DifferentiableOn.isWeakDbarSol_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H Ω)
    (hΩ : IsOpen Ω) : IsWeakDbarSol Ω H 0 := by
  have h := isWeakDbarSol_of_contDiffOn hΩ ((hH.contDiffOn (n := 1) hΩ).restrict_scalars ℝ)
  exact h.congr hΩ.measurableSet (eqOn_refl _ _) fun z hz ↦
    dbar_eq_zero_of_differentiableAt (hH.differentiableAt (hΩ.mem_nhds hz))

/-! ### Comparison with Tau Ceti -/

/-- The pairing of `u` with `∂̄` of a real test function, in terms of the real derivatives. -/
private theorem integral_mul_dbar_cplx {hΩ : IsOpen Ω} (hu : LocallyIntegrableOn u Ω)
    (φ : 𝓓((⟨Ω, hΩ⟩ : Opens ℂ), ℝ)) :
    ∫ z, u z * dbar (cplx φ) z = (1 / 2 : ℂ) *
      ((∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
        I * ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) := by
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hl (z w : ℂ) : lineDeriv ℝ (φ : ℂ → ℝ) z w = fderiv ℝ (φ : ℂ → ℝ) z w :=
    (hd z).lineDeriv_eq_fderiv
  have hv (w : ℂ) : Integrable fun z ↦ fderiv ℝ (φ : ℂ → ℝ) z w • u z :=
    TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn hu φ w
  have e (z : ℂ) : u z * dbar (cplx φ) z = (1 / 2 : ℂ) *
      (fderiv ℝ (φ : ℂ → ℝ) z 1 • u z + I * (fderiv ℝ (φ : ℂ → ℝ) z I • u z)) := by
    simp only [dbar, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply, real_smul]
    ring
  have hI : Integrable fun z ↦ I * (fderiv ℝ (φ : ℂ → ℝ) z I • u z) := (hv I).const_mul I
  simp only [e, hl]
  rw [integral_const_mul, integral_add (hv 1) hI, integral_const_mul]

/-- For a real test function the weak equation `∂̄u = g` in the form of this file is the one in
the form of Tau Ceti. -/
private theorem integral_mul_dbar_cplx_eq_iff {hΩ : IsOpen Ω} (hu : LocallyIntegrableOn u Ω)
    (φ : 𝓓((⟨Ω, hΩ⟩ : Opens ℂ), ℝ)) :
    (∫ z, u z * dbar (cplx φ) z = -∫ z, g z * cplx φ z) ↔
      (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
          I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) =
        -(2 : ℂ) • ∫ z, (φ : ℂ → ℝ) z • g z := by
  have e : (fun z ↦ g z * cplx φ z) = fun z ↦ (φ : ℂ → ℝ) z • g z := by
    ext z
    rw [real_smul, mul_comm, cplx]
  rw [integral_mul_dbar_cplx hu φ, e]
  simp only [smul_eq_mul]
  constructor <;> intro h
  · linear_combination 2 * h
  · linear_combination (1 / 2 : ℂ) * h

/-- On an open set, `IsWeakDbarSol` is Tau Ceti's weak equation `HasWeakConjWirtingerDerivOn` for
Lebesgue measure. -/
theorem isWeakDbarSol_iff_hasWeakConjWirtingerDerivOn (hΩ : IsOpen Ω) :
    IsWeakDbarSol Ω u g ↔ TauCeti.HasWeakConjWirtingerDerivOn volume ⟨Ω, hΩ⟩ u g := by
  -- the two identities agree for every real test function
  have real (hu : LocallyIntegrableOn u Ω) (φ : 𝓓((⟨Ω, hΩ⟩ : Opens ℂ), ℝ)) :=
    integral_mul_dbar_cplx_eq_iff (g := g) hu φ
  rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
  constructor
  · intro h
    refine ⟨inferInstance, h.1, h.2.1, fun φ ↦ (real h.1 φ).1 ?_⟩
    exact h.2.2 (cplx φ) (contDiff_cplx φ.contDiff) (hasCompactSupport_cplx φ.hasCompactSupport)
      ((tsupport_comp_subset ofReal_zero _).trans φ.tsupport_subset)
  · rintro ⟨-, hu, hg, h⟩
    refine ⟨hu, hg, fun α hα hc hs ↦ ?_⟩
    let a : 𝓓((⟨Ω, hΩ⟩ : Opens ℂ), ℝ) := ⟨fun z ↦ (α z).re, reCLM.contDiff.comp hα,
      hc.comp_left zero_re, (tsupport_comp_subset zero_re α).trans hs⟩
    let b : 𝓓((⟨Ω, hΩ⟩ : Opens ℂ), ℝ) := ⟨fun z ↦ (α z).im, imCLM.contDiff.comp hα,
      hc.comp_left zero_im, (tsupport_comp_subset zero_im α).trans hs⟩
    have ha : ContDiff ℝ (⊤ : ℕ∞) (cplx a) := contDiff_cplx a.contDiff
    have hb : ContDiff ℝ (⊤ : ℕ∞) (cplx b) := contDiff_cplx b.contDiff
    have hac : HasCompactSupport (cplx a) := hasCompactSupport_cplx a.hasCompactSupport
    have hbc : HasCompactSupport (cplx b) := hasCompactSupport_cplx b.hasCompactSupport
    have has : tsupport (cplx a) ⊆ Ω :=
      (tsupport_comp_subset ofReal_zero _).trans a.tsupport_subset
    have hbs : tsupport (cplx b) ⊆ Ω :=
      (tsupport_comp_subset ofReal_zero _).trans b.tsupport_subset
    have hab : α = fun z ↦ cplx a z + I * cplx b z := by
      ext1 z
      rw [mul_comm]
      exact (re_add_im (α z)).symm
    have had : Differentiable ℝ (cplx a) := ha.differentiable (by simp)
    have hbd : Differentiable ℝ (cplx b) := hb.differentiable (by simp)
    have hd (z : ℂ) : dbar α z = dbar (cplx a) z + I * dbar (cplx b) z := by
      conv_lhs => rw [hab]
      rw [dbar_add (had z) ((hbd z).const_mul I), dbar_const_mul]
    have i1 := integrable_mul_dbar hu ha hac has
    have i2 : Integrable fun z ↦ I * (u z * dbar (cplx b) z) :=
      (integrable_mul_dbar hu hb hbc hbs).const_mul I
    have j1 := integrable_mul_of_locallyIntegrableOn hg ha.continuous hac has
    have j2 : Integrable fun z ↦ I * (g z * cplx b z) :=
      (integrable_mul_of_locallyIntegrableOn hg hb.continuous hbc hbs).const_mul I
    have e1 (z : ℂ) : u z * dbar α z = u z * dbar (cplx a) z + I * (u z * dbar (cplx b) z) := by
      rw [hd]; ring
    have e2 (z : ℂ) : g z * α z = g z * cplx a z + I * (g z * cplx b z) := by
      conv_lhs => rw [hab]
      ring
    simp only [e1, e2]
    rw [integral_add i1 i2, integral_add j1 j2, integral_const_mul, integral_const_mul,
      (real hu a).2 (h a), (real hu b).2 (h b)]
    ring

/-- The right hand side of a weak equation `∂̄u = g` on an open set is unique almost everywhere. -/
theorem IsWeakDbarSol.ae_eq (h : IsWeakDbarSol Ω u g) (h' : IsWeakDbarSol Ω u k) (hΩ : IsOpen Ω) :
    g =ᵐ[volume.restrict Ω] k :=
  ((isWeakDbarSol_iff_hasWeakConjWirtingerDerivOn hΩ).1 h).ae_eq
    ((isWeakDbarSol_iff_hasWeakConjWirtingerDerivOn hΩ).1 h')

/-! ### Weyl's lemma -/

/-- **Weyl's lemma for `∂̄`.** A weak solution of `∂̄u = 0` on an open set agrees almost everywhere
on it with a holomorphic function. -/
theorem IsWeakDbarSol.exists_differentiableOn_ae_eq (h : IsWeakDbarSol Ω u 0) (hΩ : IsOpen Ω) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ u =ᵐ[volume.restrict Ω] H :=
  ((isWeakDbarSol_iff_hasWeakConjWirtingerDerivOn hΩ).1 h).exists_differentiableOn_ae_eq

/-- **Weyl's lemma for `∂̄`**, from the bare distributional condition `∫ u ∂̄α = 0`. -/
theorem exists_differentiableOn_ae_eq_of_integral_mul_dbar_eq_zero (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ u =ᵐ[volume.restrict Ω] H := by
  refine IsWeakDbarSol.exists_differentiableOn_ae_eq
    ⟨hu, locallyIntegrableOn_zero, fun α hα hc hs ↦ ?_⟩ hΩ
  simp [h α hα hc hs]

/-- A continuous weak solution of `∂̄u = 0` on an open set is holomorphic there. -/
theorem IsWeakDbarSol.differentiableOn (h : IsWeakDbarSol Ω u 0) (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω) : DifferentiableOn ℂ u Ω :=
  ((isWeakDbarSol_iff_hasWeakConjWirtingerDerivOn hΩ).1 h).differentiableOn hu

/-! ### Products with holomorphic functions -/

/-- `∂̄(H α) = H ∂̄α` everywhere, for `H` holomorphic on an open set containing the topological
support of `α`. -/
theorem dbar_mul_of_differentiableOn {H α : ℂ → ℂ} (hΩ : IsOpen Ω) (hH : DifferentiableOn ℂ H Ω)
    (hα : Differentiable ℝ α) (hs : tsupport α ⊆ Ω) (z : ℂ) :
    dbar (fun w ↦ H w * α w) z = H z * dbar α z := by
  by_cases hz : z ∈ Ω
  · have hHz : DifferentiableAt ℂ H z := hH.differentiableAt (hΩ.mem_nhds hz)
    rw [dbar_mul (hHz.restrictScalars ℝ) (hα z), dbar_eq_zero_of_differentiableAt hHz]
    ring
  · have hz' : z ∉ tsupport α := fun h ↦ hz (hs h)
    have h0 : (fun w ↦ H w * α w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      simp [hw]
    rw [dbar_congr h0, image_eq_zero_of_notMem_tsupport
      (fun h ↦ hz' (tsupport_dbar_subset α h))]
    simp [dbar]

/-- A weak solution of `∂̄u = g` times a holomorphic function `H` solves `∂̄(H u) = H g`. -/
theorem IsWeakDbarSol.mul_of_differentiableOn {H : ℂ → ℂ} (h : IsWeakDbarSol Ω u g)
    (hΩ : IsOpen Ω) (hH : DifferentiableOn ℂ H Ω) :
    IsWeakDbarSol Ω (fun z ↦ H z * u z) (fun z ↦ H z * g z) := by
  refine ⟨h.1.continuousOn_mul hH.continuousOn hΩ.isLocallyClosed,
    h.2.1.continuousOn_mul hH.continuousOn hΩ.isLocallyClosed, fun α hα hc hs ↦ ?_⟩
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ H z * α z) Ω :=
    ((hH.contDiffOn hΩ).restrict_scalars ℝ).mul hα.contDiffOn
  have hsub : tsupport (fun z ↦ H z * α z) ⊆ tsupport α := tsupport_mul_subset_right
  have key := h.2.2 _ (hsm.contDiff_of_tsupport_subset hΩ (hsub.trans hs)) hc.mul_left
    (hsub.trans hs)
  simp only [dbar_mul_of_differentiableOn hΩ hH (hα.differentiable (by simp)) hs] at key
  simpa only [mul_comm, mul_left_comm, mul_assoc] using key

end AnalysisToolkit
