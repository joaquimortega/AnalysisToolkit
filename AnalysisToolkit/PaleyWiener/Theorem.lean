/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.PaleyWiener.ExpType
public import TauCeti.Analysis.Fourier.PaleyWiener.Space
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.PaleyWiener.HorizontalAverage
import TauCeti.Analysis.Fourier.PaleyWiener.Reconstruction
import TauCeti.Analysis.Fourier.PaleyWiener.Regularization
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Paley–Wiener theorem

An entire function of exponential type at most `t` with square integrable restriction to `ℝ` is
`z ↦ ∫_{-t}^{t} φ(s) e^{isz} ds` for a function `φ ∈ L²(-t, t)`:
`IsExpTypeLE.exists_paleyWienerFunction`. Hence `paleyWienerLp t 2` is the space of these
transforms, Tau Ceti's `paleyWienerSpace`: `paleyWienerLp_two`.

**Why this is not Tau Ceti's theorem.** `TauCeti.exists_paleyWienerFunction_of_exp_type` has the
same statement, and Lean accepts it, but its proof uses the residue theorem for cycles, with a lemma
(`TauCeti.Contour.Cycle.isLocallyConstant_windingNumber`) that is so expensive to check again in the
kernel that `lake comparator` runs out of memory. The theorem of this file does not depend on it. Do
not use Tau Ceti's module `Analysis.Fourier.PaleyWiener.Converse` in a main theorem.

**Provenance.** `DensitiesHarmonicMeasure/PaleyWienerConverse.lean` of MR2277823, adapted there from
Tau Ceti (commit `b1f62893`, Apache-2.0), modules `Analysis.Contour.HorizontalLineShift`,
`Analysis.Fourier.PaleyWiener.DecaySupport` and `Analysis.Fourier.PaleyWiener.Converse`. The only
mathematical change is `integral_horizontal_eq`: the shift of the line of integration follows from
Cauchy's theorem for a rectangle, which is in Mathlib.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti
open scoped ENNReal FourierTransform Real Topology Interval

namespace AnalysisToolkit

/-! ## Shift of the line of integration -/

/-- The integrals over the vertical sides of the rectangle tend to zero. -/
private theorem tendsto_integral_vertical {G : ℂ → ℂ} {C k y : ℝ} (hk : 0 ≤ k)
    (hn : ∀ x y : ℝ, y ≤ 0 →
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹)
    (hy : y ≤ 0) {σ : ℝ → ℝ} (hσ : ∀ T, σ T ^ 2 = T ^ 2) :
    Tendsto (fun T : ℝ ↦ ∫ s : ℝ in y..0, G (σ T + s * I)) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg (G 0)).trans (by simpa using hn 0 0 le_rfl)
  have hp : Tendsto (fun T : ℝ ↦ C * (1 + T ^ 2)⁻¹ * |0 - y|) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using ((tendsto_inv_atTop_zero.comp h).const_mul C).mul_const |0 - y|
  refine squeeze_zero_norm (fun T ↦ ?_) hp
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [uIoc_of_le hy] at hs
  have he : Real.exp (k * s) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hk hs.2)
  rw [← hσ T]
  exact (hn _ s hs.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC he) (by positivity))

/-- The integrals of an entire function over the real axis and over a lower horizontal line agree if
the function has quadratic decay in the strip: Cauchy's theorem for a rectangle. -/
private theorem integral_horizontal_eq {G : ℂ → ℂ} {C k y : ℝ} (hG : Differentiable ℂ G)
    (hk : 0 ≤ k)
    (hn : ∀ x y : ℝ, y ≤ 0 →
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹)
    (hy : y ≤ 0) :
    (∫ x : ℝ, G (x + (0 : ℝ) * I)) = ∫ x : ℝ, G (x + y * I) := by
  have hlim (s : ℝ) (hs : s ≤ 0) : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in -T..T, G (x + s * I)) atTop
      (𝓝 (∫ x : ℝ, G (x + s * I))) :=
    intervalIntegral_tendsto_integral
      ((integrable_inv_one_add_sq.const_mul _).mono'
        (hG.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ hn x s hs))
      tendsto_neg_atTop_atBot tendsto_id
  have hright := tendsto_integral_vertical hk hn hy (σ := fun T ↦ T) fun _ ↦ rfl
  have hleft := tendsto_integral_vertical hk hn hy (σ := fun T ↦ -T) fun T ↦ neg_sq T
  have hsum := (((hlim y hy).sub (hlim 0 le_rfl)).add (hright.const_smul I)).sub
    (hleft.const_smul I)
  have hzero (T : ℝ) : (∫ x : ℝ in -T..T, G (x + y * I)) - (∫ x : ℝ in -T..T, G (x + (0 : ℝ) * I))
      + I • (∫ s : ℝ in y..0, G ((T : ℝ) + s * I))
      - I • (∫ s : ℝ in y..0, G ((-T : ℝ) + s * I)) = 0 := by
    simpa using integral_boundary_rect_eq_zero_of_differentiableOn G ((-T : ℝ) + y * I)
      ((T : ℝ) + (0 : ℝ) * I) hG.differentiableOn
  have h := tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun T ↦ (hzero T).symm)
  rw [smul_zero, add_zero, sub_zero, sub_eq_zero] at h
  exact h.symm

/-- An entire integrand with quadratic horizontal decay and exponential decay down the lower
half-plane has zero real-axis integral. -/
private theorem integral_eq_zero_of_horizontal_exp_decay {G : ℂ → ℂ} {C k : ℝ}
    (hG : Differentiable ℂ G) (hk : 0 < k)
    (hn : ∀ x y : ℝ, y ≤ 0 →
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, G (x + (0 : ℝ) * I)) = 0 := by
  have hnorm (y : ℝ) (hy : y ≤ 0) :
      ‖∫ x : ℝ, G (x + (0 : ℝ) * I)‖ ≤
        (C * Real.exp (k * y)) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := by
    rw [integral_horizontal_eq hG hk.le hn hy, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (ae_of_all _ fun x ↦ hn x y hy)
  have ht : Tendsto (fun y : ℝ ↦ Real.exp (k * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
  have hlim : Tendsto (fun y : ℝ ↦ (C * Real.exp (k * y)) *
      ∫ x : ℝ, (1 + x ^ 2)⁻¹) atBot (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (ht.const_mul C).mul_const (∫ x : ℝ, (1 + x ^ 2)⁻¹)
  apply norm_eq_zero.mp
  exact le_antisymm (ge_of_tendsto hlim ((eventually_le_atBot 0).mono hnorm)) (norm_nonneg _)

/-! ## The support of the Fourier transform -/

/-- The size of the integrand of the Fourier transform on a horizontal line. -/
private theorem norm_fourierTwist (F : ℂ → ℂ) (ξ x y : ℝ) :
    ‖exp (-(2 * π * I * ξ) * (x + y * I)) * F (x + y * I)‖ =
      Real.exp (2 * π * ξ * y) * ‖F (x + y * I)‖ := by
  rw [norm_mul, norm_exp]
  congr 2
  simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, I_re, I_im]
  ring

/-- Under uniform quadratic decay in the real direction, a radial type bound on horizontal
lines makes the Fourier transform vanish above the corresponding positive frequency. -/
private theorem fourier_eq_zero_of_horizontal_decay (F : ℂ → ℂ) {a C ξ : ℝ}
    (hF : Differentiable ℂ F)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹)
    (hξ : a < 2 * π * ξ) : 𝓕 (fun x : ℝ ↦ F x) ξ = 0 := by
  let G : ℂ → ℂ := fun z ↦ exp (-(2 * π * I * ξ) * z) * F z
  let k : ℝ := 2 * π * ξ - a
  have hk : 0 < k := sub_pos.mpr hξ
  have hG : Differentiable ℂ G :=
    (differentiable_id.const_mul _).cexp.mul hF
  have hn (x y : ℝ) (hy : y ≤ 0) :
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹ := by
    dsimp only [G]
    rw [norm_fourierTwist]
    refine (mul_le_mul_of_nonneg_left (h x y) (Real.exp_pos _).le).trans_eq ?_
    rw [abs_of_nonpos hy, ← mul_assoc, mul_left_comm, ← Real.exp_add]
    congr 3
    dsimp only [k]
    ring
  have hzero := integral_eq_zero_of_horizontal_exp_decay hG hk hn
  rw [Real.fourier_real_eq_integral_exp_smul, ← hzero]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  simp only [G, ofReal_zero, zero_mul, add_zero, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Quadratic decay in the real direction and exponential growth in the imaginary direction
force the Fourier transform to vanish outside the band. -/
private theorem fourier_eq_zero_of_horizontal_decay_of_lt_abs (F : ℂ → ℂ) {a C ξ : ℝ}
    (hF : Differentiable ℂ F)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹)
    (hξ : a < 2 * π * |ξ|) : 𝓕 (fun x : ℝ ↦ F x) ξ = 0 := by
  rcases le_total 0 ξ with hpos | hneg
  · exact fourier_eq_zero_of_horizontal_decay F hF h (by simpa only [abs_of_nonneg hpos] using hξ)
  · have hd : Differentiable ℂ (fun z ↦ F (-z)) := hF.comp differentiable_neg
    have hg (x y : ℝ) :
        ‖F (-(x + y * I))‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹ := by
      simpa only [ofReal_neg, neg_mul, ← neg_add, abs_neg, neg_sq] using h (-x) (-y)
    have hf := fourier_eq_zero_of_horizontal_decay (fun z ↦ F (-z)) hd hg
      (by simpa only [abs_of_nonpos hneg] using hξ)
    simp only [← ofReal_neg] at hf
    rw [← Real.fourierInv_eq_fourier_comp_neg (fun x : ℝ ↦ F x), Real.fourierInv_eq_fourier_neg,
      neg_neg] at hf
    exact hf

/-! ## The theorem -/

/-- The widths `1/(n+1)` of the regularizations. -/
private def shrinkingWindow (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem shrinkingWindow_pos (n : ℕ) : 0 < shrinkingWindow n := by
  unfold shrinkingWindow
  positivity

private theorem tendsto_shrinkingWindow : Tendsto shrinkingWindow atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem ae_fourier_band_of_horizontal_bound {F : ℂ → ℂ} {t C : ℝ}
    (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (t * |y|)) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (hL.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  obtain ⟨hm, hl⟩ := tendsto_toLp_entireSincRegularization hL tendsto_shrinkingWindow
  have hband (n : ℕ) := norm_entireSincRegularization_le_of_horizontal_bound
    (shrinkingWindow_pos n) h
  have hi (n : ℕ) : Integrable (fun x : ℝ ↦ entireSincRegularization (shrinkingWindow n) F x) :=
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hm n).aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hband n x 0)
  refine Lp.ae_eq_zero_of_lt_of_tendsto
    (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto).comp hl)
    (by simpa only [mul_zero, add_zero] using
      (tendsto_shrinkingWindow.const_mul 2).const_add t) ?_
  intro n
  filter_upwards [(hi n).coeFn_fourier_toLp (hm n)] with ξ hξ hn
  -- Read the transformed regularization through the Fourier notation on `Lp`.
  change (𝓕 ((hm n).toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0
  rw [hξ]
  exact fourier_eq_zero_of_horizontal_decay_of_lt_abs _
    (differentiable_entireSincRegularization hF _) (hband n) hn

private theorem ae_fourier_band_of_exp_type {F : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ z, ‖F z‖ ≤ B * Real.exp ((t + ε) * ‖z‖)) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (hL.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  let v := hL.toLp _
  let T : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    entireHorizontalAverageLp (shrinkingWindow n) v
  have hwin : Tendsto shrinkingWindow atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_shrinkingWindow,
      Eventually.of_forall fun n ↦ shrinkingWindow_pos n⟩
  have hT : Tendsto T atTop (𝓝 v) := (tendsto_entireHorizontalAverageLp v).comp hwin
  refine Lp.ae_eq_zero_of_lt_of_tendsto
    (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto).comp hT)
    (a := fun _ ↦ t) tendsto_const_nhds ?_
  intro n
  let r := shrinkingWindow n
  have hr : 0 < r := shrinkingWindow_pos n
  let A := entireHorizontalAverage r F
  have hA := differentiable_entireHorizontalAverage hF r
  have hrepr := entireHorizontalAverageLp_ae_eq hr hL
  have hLp : MemLp (fun x : ℝ ↦ A x) 2 := (Lp.memLp (T n)).ae_eq hrepr
  have he : hLp.toLp _ = T n := Lp.ext (hLp.coeFn_toLp.trans hrepr.symm)
  -- The Fourier transform in the convergent sequence acts on the `n`th horizontal average.
  change ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (T n) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0
  rw [← he]
  refine ae_fourier_band_of_horizontal_bound hA hLp
    (C := r⁻¹ * (√r * √(∫ u : ℝ, ‖F u‖ ^ 2))) ?_
  intro x y
  have hAt (ε : ℝ) (hε : 0 < ε) :
      ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B * Real.exp ((t + ε) * ‖z‖) := by
    obtain ⟨B, hB⟩ := h ε hε
    exact ⟨_, norm_entireHorizontalAverage_le_exp (add_nonneg ht hε.le) hr hB⟩
  simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
    PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp hA hAt
      (norm_entireHorizontalAverage_ofReal_le hr hL) ((x : ℂ) + y * I)

/-- **The Paley–Wiener theorem.** An entire function of exponential type at most `t ≥ 0` whose
restriction to the real line is in `L²` is `z ↦ ∫_{-t}^{t} φ(s) e^{isz} ds` with `φ ∈ L²(-t, t)`. -/
theorem IsExpTypeLE.exists_paleyWienerFunction {F : ℂ → ℂ} {t : ℝ} (h : IsExpTypeLE t F)
    (hF : Differentiable ℂ F) (ht : 0 ≤ t) (hL : MemLp (fun x : ℝ ↦ F x) 2) :
    ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧ paleyWienerFunction t φ = F :=
  exists_paleyWienerFunction_of_ae_fourier_support ht hF hL (ae_fourier_band_of_exp_type ht hF hL h)

/-- The Paley–Wiener transform of a function of `L²(-t, t)` is in `PW_t²`. -/
theorem paleyWienerFunction_mem_paleyWienerLp {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 (volume.restrict (Ioc (-t) t))) :
    paleyWienerFunction t φ ∈ paleyWienerLp t 2 :=
  mem_paleyWienerLp_of_norm_le_im ht (differentiable_paleyWienerFunction t φ)
    (norm_paleyWienerFunction_le ht φ) (memLp_paleyWienerFunction ht hφ)

/-- The Paley–Wiener theorem: the entire functions of type at most `t` in `L²(ℝ)` are the
Paley–Wiener transforms of the functions of `L²(-t, t)`. -/
theorem mem_paleyWienerLp_two_iff {F : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    F ∈ paleyWienerLp t 2 ↔
      ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧ paleyWienerFunction t φ = F := by
  refine ⟨fun h ↦ h.2.1.exists_paleyWienerFunction h.1 ht h.2.2, ?_⟩
  rintro ⟨φ, hφ, rfl⟩
  exact paleyWienerFunction_mem_paleyWienerLp ht hφ

/-- The space `PW_t²`, defined by growth, is Tau Ceti's `paleyWienerSpace`, defined by densities. -/
theorem paleyWienerLp_two {t : ℝ} (ht : 0 ≤ t) : paleyWienerLp t 2 = paleyWienerSpace t ht :=
  Submodule.ext fun _ ↦ (mem_paleyWienerLp_two_iff ht).trans (mem_paleyWienerSpace_iff ht).symm

/-- The Fourier transform of a function of `PW_t²` vanishes almost everywhere outside the band
`2π|ξ| ≤ t`. -/
theorem ae_fourier_eq_zero_of_mem_paleyWienerLp_two {F : ℂ → ℂ} {t : ℝ}
    (hF : F ∈ paleyWienerLp t 2) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| →
      (𝓕 (hF.2.2.toLp fun x : ℝ ↦ F x) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · have h0 := hF.2.1.eq_zero_of_neg hF.1 ht
    subst h0
    have : (hF.2.2.toLp fun x : ℝ ↦ (0 : ℂ → ℂ) x) = 0 := MemLp.toLp_zero _
    rw [this]
    have h1 : (𝓕 (0 : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) = 0 :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).map_zero
    rw [h1]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ _ _
    simp
  · exact ae_fourier_band_of_exp_type ht hF.1 hF.2.2 hF.2.1

end AnalysisToolkit
