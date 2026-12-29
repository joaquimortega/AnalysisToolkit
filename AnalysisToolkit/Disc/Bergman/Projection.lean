/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.ForelliRudin
public import AnalysisToolkit.Disc.Bergman.Space
public import AnalysisToolkit.Measures.SchurTestWeight
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# The Bergman projection of the unit disc and its boundedness in `L^p`

`P_α f (z) = ∫ (1 - z w̄)^(-(α+2)) f(w) dA_α(w)`, `α > -1`, for `f` with values in a complex
Banach space.

## Main definitions

* `AnalysisToolkit.bergmanProjection α f`.

## Main results

* `differentiableOn_bergmanProjection`: `P_α f` is holomorphic in the disc for `f ∈ L¹(dA_α)`.
* `eqOn_bergmanProjection`: `P_α f = f` for `f` holomorphic and integrable.
* `exists_eLpNorm_lintegral_bergmanKernel_le`: for `β > -1`, `1 ≤ p` and `β + 1 < p (α+1)` the
  operator with the kernel `|K_α|` is bounded in `L^p(dA_β)`.
* `exists_eLpNorm_bergmanProjection_le`: so is `P_α`.
* `integrable_bergmanMeasure_of_memLp`: then `L^p(dA_β) ⊆ L¹(dA_α)`.
* `memBergman_bergmanProjection`, `eqOn_bergmanProjection_of_memBergman`: then `P_α` maps
  `L^p(dA_β)` into `A^p_β` and is the identity on `A^p_β`.
* `bergmanProjection_congr_ae`, `bergmanProjection_add`, `bergmanProjection_const_smul`.
* `representative_orthogonalProjectionOnto_eq_bergmanProjection`: for `p = 2`, `β = α` it is the
  orthogonal projection of Tau Ceti.

**Provenance.** New: Schur's test with the weight `(1-|z|²)^(-ε)` and the Forelli–Rudin estimates;
for `p = 1` Tau Ceti's Schur test. General references: H. Hedenmalm, B. Korenblum and K. Zhu,
*Theory of Bergman Spaces*, 2000; K. Zhu, *Operator Theory in Function Spaces*, 2007.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ENNReal Real ComplexConjugate

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α β : ℝ} {p : ℝ≥0∞} {z w : ℂ} {f : ℂ → E}

/-- **The Bergman projection** of the unit disc:
`P_α f (z) = ∫ (1 - z w̄)^(-(α+2)) f(w) dA_α(w)`, for `f` with values in a complex Banach space.
For `α > -1`, `f ∈ L¹(dA_α)` and `|z| < 1` the integral converges. It is `0` for `α ≤ -1`, and at
a point where the integral diverges the value is the junk value `0`. Only the values of `f` in the
disc matter, and only the points `z` of the disc are meant. -/
def bergmanProjection (α : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  ∫ w, bergmanKernel α z w • f w ∂bergmanMeasure α

private theorem norm_one_sub_mul_conj_comm (z w : ℂ) : ‖1 - z * conj w‖ = ‖1 - w * conj z‖ := by
  simpa only [mul_comm] using Complex.norm_one_sub_conj_mul_comm z w

/-- The kernel is bounded in `w` if `z` stays in a smaller disc. -/
private theorem norm_bergmanKernel_le_of_left (hα : -2 ≤ α) {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1)
    (hw : ‖w‖ < 1) : ‖bergmanKernel α z w‖ ≤ (1 - ρ) ^ (-(α + 2)) := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt hρ
  rw [← conj_bergmanKernel hw.le hz1.le, RCLike.norm_conj]
  exact (norm_bergmanKernel_le hα hw.le hz1).trans
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))

private theorem aestronglyMeasurable_bergmanKernel_mul (z : ℂ)
    (hf : AEStronglyMeasurable f (bergmanMeasure α)) :
    AEStronglyMeasurable (fun w ↦ bergmanKernel α z w • f w) (bergmanMeasure α) :=
  ((measurable_bergmanKernel α).comp measurable_prodMk_left).aestronglyMeasurable.smul hf

/-- The integral of the Bergman projection converges for `f ∈ L¹(dA_α)` and `|z| < 1`, for every
`α`. -/
theorem integrable_bergmanKernel_mul (hf : Integrable f (bergmanMeasure α))
    (hz : ‖z‖ < 1) : Integrable (fun w ↦ bergmanKernel α z w • f w) (bergmanMeasure α) := by
  rcases le_or_gt α (-1) with hα1 | hα1
  · simp [bergmanMeasure_of_le_neg_one hα1]
  have hα : -2 ≤ α := by linarith
  refine (hf.norm.const_mul ((1 - ‖z‖) ^ (-(α + 2)))).mono'
    (aestronglyMeasurable_bergmanKernel_mul z hf.aestronglyMeasurable)
    ((ae_mem_ball_bergmanMeasure α).mono fun w hw ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right
    (norm_bergmanKernel_le_of_left hα le_rfl hz (mem_ball_zero_iff.1 hw)) (norm_nonneg _)

/-- `P_α f` is holomorphic in the disc for `f ∈ L¹(dA_α)`, for every `α`. -/
theorem differentiableOn_bergmanProjection (hf : Integrable f (bergmanMeasure α)) :
    DifferentiableOn ℂ (bergmanProjection α f) (ball 0 1) := by
  rcases le_or_gt α (-1) with hα1 | hα1
  · have : bergmanProjection α f = fun _ ↦ 0 := by
      funext z
      rw [bergmanProjection, bergmanMeasure_of_le_neg_one hα1, integral_zero_measure]
    rw [this]
    exact differentiableOn_const 0
  have hα : -2 ≤ α := by linarith
  refine (TauCeti.analyticOnNhd_integral_of_dominated (μ := bergmanMeasure α)
    (F := fun z w ↦ bergmanKernel α z w • f w) isOpen_ball
    (fun z _ ↦ aestronglyMeasurable_bergmanKernel_mul z hf.aestronglyMeasurable)
    (fun z hz ↦ ?_) ?_).differentiableOn
  · obtain ⟨ρ, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
    refine ⟨closedBall 0 ρ, closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 h1),
      fun w ↦ (1 - ρ) ^ (-(α + 2)) * ‖f w‖, hf.norm.const_mul _,
      (ae_mem_ball_bergmanMeasure α).mono fun w hw u hu ↦ ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_bergmanKernel_le_of_left hα
      (mem_closedBall_zero_iff.1 hu) h2 (mem_ball_zero_iff.1 hw)) (norm_nonneg _)
  · exact (ae_mem_ball_bergmanMeasure α).mono fun w hw ↦
      (differentiableOn_bergmanKernel (mem_ball_zero_iff.1 hw) α).smul_const _

private theorem eqOn_bergmanProjection_scalar {g : ℂ → ℂ} (hα : -1 < α)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hgi : Integrable g (bergmanMeasure α)) :
    EqOn (bergmanProjection α g) g (ball 0 1) := by
  intro z hz
  have hz1 := mem_ball_zero_iff.1 hz
  refine Eq.trans ?_ (integral_mul_conj_bergmanKernel hα hg hgi hz1)
  refine integral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun w hw ↦ ?_)
  dsimp only
  rw [conj_bergmanKernel (mem_ball_zero_iff.1 hw).le hz1.le, mul_comm, smul_eq_mul]

/-- **The projection reproduces the holomorphic functions**: `P_α f = f` in the disc for `α > -1`
and `f` holomorphic in the disc and integrable for `dA_α`. -/
theorem eqOn_bergmanProjection [CompleteSpace E] (hα : -1 < α)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfi : Integrable f (bergmanMeasure α)) :
    EqOn (bergmanProjection α f) f (ball 0 1) := by
  intro z hz
  have hz1 := mem_ball_zero_iff.1 hz
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun l ↦ ?_
  rw [bergmanProjection, ← l.integral_comp_comm (integrable_bergmanKernel_mul hfi hz1)]
  simp only [map_smul, smul_eq_mul]
  exact eqOn_bergmanProjection_scalar hα (l.differentiable.comp_differentiableOn hf)
    (l.integrable_comp hfi) hz

/-! ## The bounds in `L^p` -/

private theorem one_sub_sq_pos (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)

/-- The density of `dA_α` with respect to `dA_β`. -/
private def weightRatio (α β : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((α + 1) / (β + 1) * (1 - ‖w‖ ^ 2) ^ (α - β))

private theorem measurable_weightRatio (α β : ℝ) : Measurable (weightRatio α β) := by
  unfold weightRatio
  fun_prop

private theorem lintegral_weightRatio_mul (hα : -1 < α) (hβ : -1 < β) (F : ℂ → ℝ≥0∞) :
    ∫⁻ w, weightRatio α β w * F w ∂bergmanMeasure β = ∫⁻ w, F w ∂bergmanMeasure α := by
  rw [lintegral_bergmanMeasure, lintegral_bergmanMeasure]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have h := one_sub_sq_pos hw
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  rw [weightRatio, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show (1 - ‖w‖ ^ 2) ^ α = (1 - ‖w‖ ^ 2) ^ β * (1 - ‖w‖ ^ 2) ^ (α - β) by
    rw [← Real.rpow_add h, add_sub_cancel]]
  field_simp

/-- The integral of `|K_α(z, ·)| (1-|·|²)^(-s)` for `dA_a`, by the Forelli–Rudin estimate. -/
private theorem exists_lintegral_kernel_mul_weight_le {a s : ℝ} (ha : -1 < a) (hs : -1 < a - s)
    (h : a - s < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(α + 2))) *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-s)) ∂bergmanMeasure a ≤
        ENNReal.ofReal (C * (1 - ‖z‖ ^ 2) ^ (a - s - α)) := by
  set C := π / (a - s + 1) * (Real.Gamma (a - s + 2) * Real.Gamma (α + 2 - (a - s) - 2) /
    Real.Gamma ((α + 2) / 2) ^ 2)
  have hC : 0 < C := by
    have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < a - s + 2)
    have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < α + 2 - (a - s) - 2)
    have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < (α + 2) / 2)
    have h4 : 0 < a - s + 1 := by linarith
    exact mul_pos (div_pos Real.pi_pos h4) (div_pos (mul_pos h1 h2) (pow_pos h3 2))
  have hc : 0 < (a + 1) / π := div_pos (by linarith) Real.pi_pos
  refine ⟨(a + 1) / π * C, mul_pos hc hC, fun z hz ↦ ?_⟩
  have e : ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(α + 2))) *
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-s)) ∂bergmanMeasure a =
      ENNReal.ofReal ((a + 1) / π) * ∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (a - s) / ‖1 - z * conj w‖ ^ (α + 2)) := by
    rw [lintegral_bergmanMeasure, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    have h1 := one_sub_sq_pos hw
    have h2 : 0 ≤ (1 - ‖w‖ ^ 2) ^ a := Real.rpow_nonneg h1.le _
    have h3 : 0 ≤ ‖1 - z * conj w‖ ^ (-(α + 2)) := Real.rpow_nonneg (norm_nonneg _) _
    rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul (mul_nonneg hc.le h2),
      ← ENNReal.ofReal_mul hc.le, sub_eq_add_neg a s, Real.rpow_add h1,
      Real.rpow_neg (norm_nonneg _)]
    congr 1
    ring
  have e' : a - s - α = a - s + 2 - (α + 2) := by ring
  rw [e, e', mul_assoc, ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_right
    (forelliRudin_disc_volume_of_gt hs (by linarith : a - s + 2 < α + 2) hz).2 _

/-- The exponent of the weight in Schur's test exists. -/
private theorem exists_schur_exponent {r q : ℝ} (hrq : r.HolderConjugate q) (hα : -1 < α)
    (hβ : -1 < β) (h : β + 1 < r * (α + 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε * q < α + 1 ∧ ε * r < β + 1 ∧ β - α < ε * r := by
  have hr := hrq.pos
  have h1 : 0 < (α + 1) * (r - 1) := mul_pos (by linarith) (by linarith [hrq.lt])
  set l := max 0 (β - α)
  set u := min ((α + 1) * (r - 1)) (β + 1)
  have hlu : l < u := by
    refine max_lt (lt_min h1 (by linarith)) (lt_min ?_ (by linarith))
    linear_combination h
  have hl : 0 ≤ l := le_max_left _ _
  have hs1 : (l + u) / 2 < (α + 1) * (r - 1) :=
    (by linarith : (l + u) / 2 < u).trans_le (min_le_left _ _)
  have hs2 : (l + u) / 2 < β + 1 := (by linarith : (l + u) / 2 < u).trans_le (min_le_right _ _)
  have hs3 : β - α < (l + u) / 2 := (le_max_right _ _).trans_lt (by linarith : l < (l + u) / 2)
  have e : (l + u) / 2 / r * r = (l + u) / 2 := div_mul_cancel₀ _ hr.ne'
  refine ⟨(l + u) / 2 / r, div_pos (by linarith) hr, ?_, by rwa [e], by rwa [e]⟩
  have e' : (l + u) / 2 / r * q = (l + u) / 2 / (r - 1) := by
    rw [hrq.conjugate_eq]
    field_simp
  rwa [e', div_lt_iff₀ (by linarith [hrq.lt])]

/-- The first hypothesis of Schur's test for the kernel of the projection. -/
private theorem schur_row (hα : -1 < α) (hβ : -1 < β) {q ε A : ℝ} (hA : 0 < A)
    (hz : z ∈ ball (0 : ℂ) 1)
    (hb : ∫⁻ w, ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(α + 2))) *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(ε * q))) ∂bergmanMeasure α ≤
        ENNReal.ofReal (A * (1 - ‖z‖ ^ 2) ^ (α - ε * q - α))) :
    ∫⁻ w, ‖bergmanKernel α z w‖ₑ * weightRatio α β w *
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-ε)) ^ q ∂bergmanMeasure β ≤
      ENNReal.ofReal A * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-ε)) ^ q := by
  have hz0 := one_sub_sq_pos hz
  have e1 : (1 - ‖z‖ ^ 2) ^ (α - ε * q - α) = ((1 - ‖z‖ ^ 2) ^ (-ε)) ^ q := by
    rw [← Real.rpow_mul hz0.le]
    congr 1
    ring
  rw [e1, ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hz0 _)] at hb
  refine le_of_eq_of_le ?_ hb
  rw [← lintegral_weightRatio_mul hα hβ (fun w ↦
    ENNReal.ofReal (‖1 - z * conj w‖ ^ (-(α + 2))) *
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(ε * q))))]
  refine lintegral_congr_ae ((ae_mem_ball_bergmanMeasure β).mono fun w hw ↦ ?_)
  have h1 := one_sub_sq_pos hw
  have e2 : ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-ε)) ^ q =
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(ε * q))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1 _), ← Real.rpow_mul h1.le,
      neg_mul]
  simp only [e2, ← ofReal_norm, norm_bergmanKernel]
  ring

/-- The second hypothesis of Schur's test for the kernel of the projection. -/
private theorem schur_column {r ε B : ℝ} (hc : 0 < (α + 1) / (β + 1)) (hB : 0 < B)
    (hw : w ∈ ball (0 : ℂ) 1)
    (hb : ∫⁻ z, ENNReal.ofReal (‖1 - w * conj z‖ ^ (-(α + 2))) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(ε * r))) ∂bergmanMeasure β ≤
        ENNReal.ofReal (B * (1 - ‖w‖ ^ 2) ^ (β - ε * r - α))) :
    ∫⁻ z, ‖bergmanKernel α z w‖ₑ * weightRatio α β w *
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-ε)) ^ r ∂bergmanMeasure β ≤
      ENNReal.ofReal ((α + 1) / (β + 1) * B) * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-ε)) ^ r := by
  have hw0 := one_sub_sq_pos hw
  have e : ∫⁻ z, ‖bergmanKernel α z w‖ₑ * weightRatio α β w *
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-ε)) ^ r ∂bergmanMeasure β =
      weightRatio α β w * ∫⁻ z, ENNReal.ofReal (‖1 - w * conj z‖ ^ (-(α + 2))) *
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(ε * r))) ∂bergmanMeasure β := by
    rw [← lintegral_const_mul' (weightRatio α β w) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_mem_ball_bergmanMeasure β).mono fun z hz ↦ ?_)
    have h1 := one_sub_sq_pos hz
    have e2 : ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-ε)) ^ r =
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(ε * r))) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1 _), ← Real.rpow_mul h1.le,
        neg_mul]
    have hn := norm_one_sub_mul_conj_comm z w
    simp only [e2, ← ofReal_norm (bergmanKernel α z w), norm_bergmanKernel, hn]
    ring
  rw [e]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [weightRatio, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hw0 _),
    ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg hw0.le _)),
    ← ENNReal.ofReal_mul (mul_pos hc hB).le, ← Real.rpow_mul hw0.le]
  have e3 : (1 - ‖w‖ ^ 2) ^ (-ε * r) =
      (1 - ‖w‖ ^ 2) ^ (α - β) * (1 - ‖w‖ ^ 2) ^ (β - ε * r - α) := by
    rw [← Real.rpow_add hw0]
    congr 1
    ring
  rw [e3]
  congr 1
  ring

/-- The case `1 < p < ∞`: Schur's test with the weight `(1-|z|²)^(-ε)`. -/
private theorem exists_eLpNorm_lintegral_bergmanKernel_le_aux (hα : -1 < α) (hβ : -1 < β)
    (hp1 : 1 < p) (hp : p ≠ ∞) (h : β + 1 < p.toReal * (α + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (bergmanMeasure β) →
      eLpNorm (fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * g w ∂bergmanMeasure α) p
          (bergmanMeasure β) ≤ ENNReal.ofReal C * eLpNorm g p (bergmanMeasure β) := by
  have hr1 : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hrq := Real.HolderConjugate.conjExponent hr1
  set q := p.toReal.conjExponent
  obtain ⟨ε, hε, h1, h2, h3⟩ := exists_schur_exponent hrq hα hβ h
  obtain ⟨A, hA, hAb⟩ := exists_lintegral_kernel_mul_weight_le (α := α) (a := α)
    (s := ε * q) hα (by linarith) (by have := mul_pos hε hrq.symm.pos; linarith)
  obtain ⟨B, hB, hBb⟩ := exists_lintegral_kernel_mul_weight_le (α := α) (a := β)
    (s := ε * p.toReal) hβ (by linarith) (by linarith)
  set k : ℂ → ℂ → ℝ≥0∞ := fun z w ↦ ‖bergmanKernel α z w‖ₑ * weightRatio α β w
  set H : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-ε))
  set C := A ^ q⁻¹ * ((α + 1) / (β + 1) * B) ^ p.toReal⁻¹ with hC
  have hc : 0 < (α + 1) / (β + 1) := div_pos (by linarith) (by linarith)
  refine ⟨C, by positivity, fun g hg ↦ ?_⟩
  have hkm : Measurable (Function.uncurry k) :=
    (measurable_bergmanKernel α).eNorm.mul ((measurable_weightRatio α β).comp measurable_snd)
  have hHm : Measurable H := by fun_prop
  have hT : (fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * g w ∂bergmanMeasure α) =
      fun z ↦ ∫⁻ w, k z w * g w ∂bergmanMeasure β := by
    funext z
    rw [← lintegral_weightRatio_mul hα hβ]
    exact lintegral_congr fun w ↦ by simp only [k]; ring
  have hA0 : 0 ≤ A ^ q⁻¹ := Real.rpow_nonneg hA.le _
  rw [hT, hC, ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_rpow_of_pos hA,
    ← ENNReal.ofReal_rpow_of_pos (mul_pos hc hB)]
  refine eLpNorm_lintegral_mul_le_of_weight (h₁ := H) (h₂ := H) hrq hkm.aemeasurable
    hHm.aemeasurable hHm.aemeasurable ?_ ?_ ?_ hg
  · exact (ae_mem_ball_bergmanMeasure β).mono fun w hw ↦
      ⟨(ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (one_sub_sq_pos hw) _)).ne',
        ENNReal.ofReal_ne_top⟩
  · exact (ae_mem_ball_bergmanMeasure β).mono fun z hz ↦
      schur_row hα hβ hA hz (hAb z (mem_ball_zero_iff.1 hz))
  · exact (ae_mem_ball_bergmanMeasure β).mono fun w hw ↦
      schur_column hc hB hw (hBb w (mem_ball_zero_iff.1 hw))

/-- The condition of the theorem implies `α > -1` and `p < ∞`. -/
private theorem of_condition (hβ : -1 < β) (h : β + 1 < p.toReal * (α + 1)) : -1 < α ∧ p ≠ ∞ := by
  have h0 : 0 < p.toReal * (α + 1) := by linarith
  have h1 : 0 < α + 1 := pos_of_mul_pos_right h0 ENNReal.toReal_nonneg
  refine ⟨by linarith, fun h2 ↦ ?_⟩
  simp [h2] at h0

/-- The case `p = 1`: Tonelli's theorem and the estimate for `t = α - β > 0`. -/
private theorem exists_eLpNorm_one_lintegral_bergmanKernel_le (hα : -1 < α) (hβ : -1 < β)
    (h : β < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (bergmanMeasure β) →
      eLpNorm (fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * g w ∂bergmanMeasure α) 1
          (bergmanMeasure β) ≤ ENNReal.ofReal C * eLpNorm g 1 (bergmanMeasure β) := by
  set B := Real.Gamma (β + 2) * Real.Gamma (α - β) / Real.Gamma ((β + 2 + (α - β)) / 2) ^ 2
  have hB : 0 < B := by
    have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < β + 2)
    have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < α - β)
    have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < (β + 2 + (α - β)) / 2)
    exact div_pos (mul_pos h1 h2) (pow_pos h3 2)
  have hc : 0 < (α + 1) / (β + 1) := div_pos (by linarith) (by linarith)
  refine ⟨(α + 1) / (β + 1) * B, mul_pos hc hB, fun g hg ↦ ?_⟩
  have hT : (fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * g w ∂bergmanMeasure α) =
      fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * weightRatio α β w * g w ∂bergmanMeasure β := by
    funext z
    rw [← lintegral_weightRatio_mul hα hβ]
    exact lintegral_congr fun w ↦ by ring
  have hkm : Measurable (Function.uncurry fun z w ↦ ‖bergmanKernel α z w‖ₑ * weightRatio α β w) :=
    (measurable_bergmanKernel α).eNorm.mul ((measurable_weightRatio α β).comp measurable_snd)
  have := isProbabilityMeasure_bergmanMeasure hβ
  rw [hT]
  refine (TauCeti.eLpNorm_lintegral_mul_le hkm.aemeasurable hg le_rfl (A := ∞)
    (B := ENNReal.ofReal ((α + 1) / (β + 1) * B)) (.of_forall fun _ ↦ le_top) ?_).trans_eq
      (by simp)
  refine (ae_mem_ball_bergmanMeasure β).mono fun w hw ↦ ?_
  have hw0 := one_sub_sq_pos hw
  have hn (z : ℂ) : ‖bergmanKernel α z w‖ₑ * weightRatio α β w =
      weightRatio α β w * ENNReal.ofReal (‖1 - w * conj z‖ ^ (-(2 + β + (α - β)))) := by
    have hn := norm_one_sub_mul_conj_comm z w
    rw [← ofReal_norm, norm_bergmanKernel, hn, mul_comm]
    ring_nf
  simp only [hn]
  rw [lintegral_const_mul' (weightRatio α β w) _ ENNReal.ofReal_ne_top]
  have hb := (forelliRudin_disc_of_pos hβ (sub_pos.2 h) (mem_ball_zero_iff.1 hw)).2
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [weightRatio, ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg hw0.le _)),
    mul_mul_mul_comm, ← Real.rpow_add hw0, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **The operator with the kernel `|K_α|` is bounded** in `L^p(dA_β)`: for `β > -1`,
`1 ≤ p` and `β + 1 < p (α+1)` (so that `α > -1` and `p < ∞`),
`‖∫ |K_α(·,w)| g(w) dA_α(w)‖_{p,β} ≤ C ‖g‖_{p,β}` for all `g ≥ 0`, with `C` depending on `α`,
`β` and `p` only. -/
theorem exists_eLpNorm_lintegral_bergmanKernel_le (hβ : -1 < β) (hp1 : 1 ≤ p)
    (h : β + 1 < p.toReal * (α + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (bergmanMeasure β) →
      eLpNorm (fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * g w ∂bergmanMeasure α) p
          (bergmanMeasure β) ≤ ENNReal.ofReal C * eLpNorm g p (bergmanMeasure β) := by
  obtain ⟨hα, hp⟩ := of_condition hβ h
  rcases hp1.eq_or_lt with rfl | hp1
  · rw [ENNReal.toReal_one, one_mul] at h
    exact exists_eLpNorm_one_lintegral_bergmanKernel_le hα hβ (by linarith)
  · exact exists_eLpNorm_lintegral_bergmanKernel_le_aux hα hβ hp1 hp h

omit [NormedSpace ℂ E] in
/-- If the operator with the kernel `|K_α|` applied to `|f|` has finite norm, then
`f ∈ L¹(dA_α)`. -/
private theorem integrable_of_eLpNorm_lintegral_bergmanKernel_ne_top (hα : -1 < α) (hβ : -1 < β)
    (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f (bergmanMeasure β))
    (h : eLpNorm (fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * ‖f w‖ₑ ∂bergmanMeasure α) p
      (bergmanMeasure β) ≠ ∞) : Integrable f (bergmanMeasure α) := by
  have := isProbabilityMeasure_bergmanMeasure hβ
  have hac : bergmanMeasure α ≪ bergmanMeasure β := by
    have h1 : bergmanMeasure α ≪ volume.restrict (ball (0 : ℂ) 1) := by
      rw [bergmanMeasure_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    refine h1.trans ?_
    rw [bergmanMeasure_eq_withDensity]
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simpa using mul_pos (div_pos (by linarith) Real.pi_pos)
      (Real.rpow_pos_of_pos (one_sub_sq_pos hz) β)
  have hf' := hf.mono_ac hac
  -- the operator is finite at some point of the disc
  set T := fun z ↦ ∫⁻ w, ‖bergmanKernel α z w‖ₑ * ‖f w‖ₑ ∂bergmanMeasure α
  have hT : AEMeasurable T (bergmanMeasure β) :=
    (((measurable_bergmanKernel α).eNorm.aemeasurable).mul
      (hf'.eNorm.comp_snd)).lintegral_prod_right'
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ ball (0 : ℂ) 1, T z < ∞ := by
    have h1 : ∀ᵐ z ∂bergmanMeasure β, T z < ∞ := by
      have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp h.lt_top
      simp only [eNorm_eq_self] at h2
      filter_upwards [ae_lt_top' (hT.pow_const _) h2.ne] with z hz
      exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp0 hp)).1 hz
    exact ((ae_mem_ball_bergmanMeasure β).and h1).exists
  refine ⟨hf', ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  set m : ℝ := 2 ^ (-(α + 2))
  have hm : 0 < m := Real.rpow_pos_of_pos two_pos _
  have hle : ENNReal.ofReal m * ∫⁻ w, ‖f w‖ₑ ∂bergmanMeasure α ≤ T z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_mem_ball_bergmanMeasure α).mono fun w hw ↦ ?_)
    have hw1 := mem_ball_zero_iff.1 hw
    have h1 : ‖z * conj w‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz1.le).trans_lt hw1
    have h2 : 0 < ‖1 - z * conj w‖ := by
      refine (sub_pos.2 h1).trans_le (le_trans ?_ (norm_sub_norm_le _ _))
      rw [norm_one]
    have h3 : ‖1 - z * conj w‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, norm_bergmanKernel]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h2 h3 (by linarith))
  exact lt_top_iff_ne_top.2 fun htop ↦ by
    rw [htop, ENNReal.mul_top (by simpa using hm)] at hle
    exact hzT.ne (top_unique hle)

/-- **The Bergman projection is bounded** in `L^p(dA_β)` for `β > -1`, `1 ≤ p` and
`β + 1 < p (α+1)`: `‖P_α f‖_{p,β} ≤ C ‖f‖_{p,β}` with `C` depending on `α`, `β` and `p` only, and
the integral that defines `P_α f` converges, `f ∈ L¹(dA_α)`. In particular `P_α` is bounded in
`L^p(dA_α)` for `1 < p`. -/
theorem exists_eLpNorm_bergmanProjection_le (hβ : -1 < β) (hp1 : 1 ≤ p)
    (h : β + 1 < p.toReal * (α + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → E, MemLp f p (bergmanMeasure β) →
      Integrable f (bergmanMeasure α) ∧
        eLpNorm (bergmanProjection α f) p (bergmanMeasure β) ≤
          ENNReal.ofReal C * eLpNorm f p (bergmanMeasure β) := by
  obtain ⟨hα, hp⟩ := of_condition hβ h
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_lintegral_bergmanKernel_le hβ hp1 h
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hb' := hb (fun w ↦ ‖f w‖ₑ) hf.aestronglyMeasurable.eNorm
  rw [eLpNorm_eNorm f hf.aestronglyMeasurable] at hb'
  have hfi := integrable_of_eLpNorm_lintegral_bergmanKernel_ne_top hα hβ
    (zero_lt_one.trans_le hp1).ne' hp hf.aestronglyMeasurable (hb'.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)).ne
  refine ⟨hfi, (eLpNorm_mono_eNorm (aestronglyMeasurable_bergmanMeasure β
    (differentiableOn_bergmanProjection hfi).continuousOn) fun z ↦ ?_).trans hb'⟩
  rw [eNorm_eq_self]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun w ↦ eNorm_smul _ _)

/-- **`P_α` maps `L^p(dA_β)` into the Bergman space `A^p_β`** for `β > -1`, `1 ≤ p` and
`β + 1 < p (α+1)`. Together with `eqOn_bergmanProjection_of_memBergman`, `P_α` is a projection
onto `A^p_β`. -/
theorem memBergman_bergmanProjection {f : ℂ → ℂ} (hβ : -1 < β) (hp1 : 1 ≤ p)
    (h : β + 1 < p.toReal * (α + 1)) (hf : MemLp f p (bergmanMeasure β)) :
    MemBergman p β (bergmanProjection α f) := by
  obtain ⟨C, -, hb⟩ := exists_eLpNorm_bergmanProjection_le (E := ℂ) hβ hp1 h
  obtain ⟨hfi, hle⟩ := hb f hf
  exact ⟨differentiableOn_bergmanProjection hfi,
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩

/-- `L^p(dA_β) ⊆ L¹(dA_α)` for `β > -1`, `1 ≤ p` and `β + 1 < p (α+1)`. -/
theorem integrable_bergmanMeasure_of_memLp (hβ : -1 < β) (hp1 : 1 ≤ p)
    (h : β + 1 < p.toReal * (α + 1)) (hf : MemLp f p (bergmanMeasure β)) :
    Integrable f (bergmanMeasure α) :=
  let ⟨_, _, hb⟩ := exists_eLpNorm_bergmanProjection_le hβ hp1 h
  (hb f hf).1

/-- **`P_α` is the identity on `A^p_β`**: `P_α f = f` in the disc for `f ∈ A^p_β`, `β > -1`,
`1 ≤ p` and `β + 1 < p (α+1)`. -/
theorem eqOn_bergmanProjection_of_memBergman {f : ℂ → ℂ} (hβ : -1 < β) (hp1 : 1 ≤ p)
    (h : β + 1 < p.toReal * (α + 1)) (hf : MemBergman p β f) :
    EqOn (bergmanProjection α f) f (ball 0 1) :=
  eqOn_bergmanProjection (of_condition hβ h).1 hf.differentiableOn
    (integrable_bergmanMeasure_of_memLp hβ hp1 h hf.memLp)

/-! ## The linear structure -/

/-- The projection depends only on the values of `f` almost everywhere for `dA_α`. -/
theorem bergmanProjection_congr_ae {g : ℂ → E} (e : f =ᵐ[bergmanMeasure α] g) :
    bergmanProjection α f = bergmanProjection α g :=
  funext fun _ ↦ integral_congr_ae (e.mono fun w hw ↦ by simp only [hw])

/-- The projection is additive on `L¹(dA_α)`: `P_α (f + g) z = P_α f z + P_α g z` for
`|z| < 1`. -/
theorem bergmanProjection_add {g : ℂ → E} (hf : Integrable f (bergmanMeasure α))
    (hg : Integrable g (bergmanMeasure α)) (hz : ‖z‖ < 1) :
    bergmanProjection α (f + g) z = bergmanProjection α f z + bergmanProjection α g z := by
  simp only [bergmanProjection, Pi.add_apply, smul_add]
  exact integral_add (integrable_bergmanKernel_mul hf hz) (integrable_bergmanKernel_mul hg hz)

/-- The projection is homogeneous: `P_α (c • f) = c • P_α f` for every complex `c` and `f`. -/
theorem bergmanProjection_const_smul (c : ℂ) (f : ℂ → E) :
    bergmanProjection α (c • f) = c • bergmanProjection α f := by
  funext z
  simp only [bergmanProjection, Pi.smul_apply, smul_comm _ c]
  exact integral_smul _ _

/-! ## The case `p = 2` -/

open TauCeti.WeightedBergmanSpace in
/-- **For `p = 2` the Bergman projection is the orthogonal projection**: for `f ∈ L²(dA_α)`,
`α > -1` (which is what the instance says, see `isBergmanMeasure_bergmanMeasure`), the
holomorphic representative of the orthogonal projection of `f` onto the weighted
Bergman space of Tau Ceti is `P_α f` in the disc. -/
theorem representative_orthogonalProjectionOnto_eq_bergmanProjection
    [TauCeti.IsBergmanMeasure ⟨ball 0 1, isOpen_ball⟩ (bergmanMeasure α)]
    (f : Lp ℂ 2 (bergmanMeasure α)) (z : (⟨ball 0 1, isOpen_ball⟩ : TopologicalSpace.Opens ℂ)) :
    representative ((TauCeti.weightedBergmanSpace ℂ ⟨ball 0 1, isOpen_ball⟩
      (bergmanMeasure α)).orthogonalProjectionOnto f) z =
      bergmanProjection α (f : ℂ → ℂ) z := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.property
  rw [TauCeti.WeightedBergmanSpace.representative_orthogonalProjectionOnto, bergmanProjection]
  refine integral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun w hw ↦ ?_)
  have hw1 := mem_ball_zero_iff.1 hw
  have e : representative (RKHS.kerFun (TauCeti.weightedBergmanSpace ℂ ⟨ball 0 1, isOpen_ball⟩
      (bergmanMeasure α)) z 1) w = bergmanKernel α w z := by
    rw [← kernel_weightedBergmanSpace_bergmanMeasure ⟨w, hw⟩ z]
    exact representative_kerFun (U := ⟨ball 0 1, isOpen_ball⟩) ⟨w, hw⟩ z
  simp only [e, conj_bergmanKernel hw1.le hz.le, smul_eq_mul]

end AnalysisToolkit
