/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Defs

/-!
# The Riesz functional on the sphere and a compact class of equimeasurable functions

`pairing W a b = ∫∫ a(x) b(y) W(x, y)` for a bounded kernel `W`, and `lawClass K f`, the class of
the `K`-Lipschitz functions between `0` and `‖f‖` with the distribution of `f`, which is compact.
Both serve the proof of Riesz's inequality in `AnalysisToolkit.Isoperimetry.SphereRiesz`.

**Provenance.** `ConcStab/Riesz/Compactness.lean` of MR4895872 (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace AnalysisToolkit.SphereRiesz

variable {d : ℕ}

/-- The integral of `a(x) b(y) W(x, y)` over the product of two spheres. -/
noncomputable def pairing (W : Sph d × Sph d → ℝ) (a b : Sph d → ℝ) : ℝ :=
  ∫ z, a z.1 * b z.2 * W z ∂(normSphereMeasure d).prod (normSphereMeasure d)

/-- The integrand of `pairing` is integrable for bounded data. -/
theorem integrable_pairing {W : Sph d × Sph d → ℝ} {a b : Sph d → ℝ} {A B C : ℝ}
    (hW : Measurable W) (ha : Measurable a) (hb : Measurable b) (hC : ∀ z, ‖W z‖ ≤ C)
    (hA : ∀ x, ‖a x‖ ≤ A) (hB : ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun z ↦ a z.1 * b z.2 * W z)
      ((normSphereMeasure d).prod (normSphereMeasure d)) := by
  refine .of_bound (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
    hW).aestronglyMeasurable (A * B * C) (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, norm_mul]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA p.1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p.1)
  gcongr
  exacts [hA _, hB _, hC _]

/-- `pairing` is continuous for the uniform norm. -/
theorem continuous_pairing {W : Sph d × Sph d → ℝ} {C : ℝ} (hW : Measurable W)
    (hC : ∀ z, ‖W z‖ ≤ C) :
    Continuous fun p : (Sph d →ᵇ ℝ) × (Sph d →ᵇ ℝ) ↦ pairing W p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p0 ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ (‖p0.1‖ + 1) * (‖p0.2‖ + 1) * C) ?_ ?_
    (integrable_const _) (ae_of_all _ fun z ↦ ?_)
  · exact Eventually.of_forall fun p ↦ (((p.1.continuous.measurable.comp measurable_fst).mul
      (p.2.continuous.measurable.comp measurable_snd)).mul hW).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p0 one_pos] with p hp
    refine ae_of_all _ fun z ↦ ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    have key : ∀ q q0 : Sph d →ᵇ ℝ, dist q q0 < 1 → ∀ x, ‖q x‖ ≤ ‖q0‖ + 1 := by
      intro q q0 h x
      rw [dist_eq_norm] at h
      refine (q.norm_coe_le_norm x).trans ?_
      linarith [norm_le_norm_add_norm_sub' q q0]
    rw [norm_mul, norm_mul]
    gcongr
    exacts [key _ _ hp.1 _, key _ _ hp.2 _, hC _]
  · have h1 : Continuous fun p : (Sph d →ᵇ ℝ) × (Sph d →ᵇ ℝ) ↦ p.1 z.1 :=
      (continuous_eval_const z.1).comp continuous_fst
    have h2 : Continuous fun p : (Sph d →ᵇ ℝ) × (Sph d →ᵇ ℝ) ↦ p.2 z.2 :=
      (continuous_eval_const z.2).comp continuous_snd
    exact ((h1.mul h2).mul_const _).continuousAt

/-- The square of the distance to a bounded measurable function is continuous for the uniform
norm. -/
theorem continuous_integral_sub_sq {a : Sph d → ℝ} {A : ℝ} (ha : Measurable a)
    (hA : ∀ x, ‖a x‖ ≤ A) :
    Continuous fun h : Sph d →ᵇ ℝ ↦ ∫ x, (h x - a x) ^ 2 ∂normSphereMeasure d := by
  refine continuous_iff_continuousAt.2 fun h0 ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ (‖h0‖ + 1 + A) ^ 2) ?_ ?_
    (integrable_const _) (ae_of_all _ fun x ↦ ?_)
  · exact Eventually.of_forall fun h ↦
      ((h.continuous.measurable.sub ha).pow_const 2).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds h0 one_pos] with h hh
    refine ae_of_all _ fun x ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hh
    have h1 : ‖h x‖ ≤ ‖h0‖ + 1 :=
      (h.norm_coe_le_norm x).trans (by linarith [norm_le_norm_add_norm_sub' h h0])
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 (hA x))) 2
  · exact (((continuous_eval_const x).sub continuous_const).pow
      2).continuousAt

/-- Two functions with the same integrals of all bounded continuous functions of them have the
same law. -/
theorem map_eq_of_integral_comp {a b : Sph d → ℝ} (ha : Measurable a) (hb : Measurable b)
    (h : ∀ φ : ℝ →ᵇ ℝ, ∫ x, φ (a x) ∂normSphereMeasure d = ∫ x, φ (b x) ∂normSphereMeasure d) :
    (normSphereMeasure d).map a = (normSphereMeasure d).map b := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  rw [integral_map ha.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map hb.aemeasurable φ.continuous.aestronglyMeasurable]
  exact h φ

/-- The law of a function is given by the areas of its superlevel sets. -/
theorem map_eq_iff_superlevel {a b : Sph d → ℝ} (ha : Measurable a) (hb : Measurable b) :
    (normSphereMeasure d).map a = (normSphereMeasure d).map b ↔
      ∀ t, normSphereMeasure d {x | t < a x} = normSphereMeasure d {x | t < b x} := by
  refine ⟨fun h t ↦ ?_, fun h ↦ Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
  · rw [show {x | t < a x} = a ⁻¹' Ioi t from rfl, show {x | t < b x} = b ⁻¹' Ioi t from rfl,
      ← Measure.map_apply ha measurableSet_Ioi, ← Measure.map_apply hb measurableSet_Ioi, h]
  · rw [Measure.map_apply ha measurableSet_Iic, Measure.map_apply hb measurableSet_Iic]
    have hc : ∀ c : Sph d → ℝ, c ⁻¹' Iic t = {x | t < c x}ᶜ := fun c ↦ by
      ext x
      simp
    have hm : ∀ c : Sph d → ℝ, Measurable c → MeasurableSet {x | t < c x} := fun c hc ↦
      measurableSet_lt measurable_const hc
    rw [hc a, hc b, prob_compl_eq_one_sub (hm a ha), prob_compl_eq_one_sub (hm b hb), h t]

/-- The `K`-Lipschitz functions with values between `0` and `‖f‖` and with the law of `f`. -/
def lawClass (K : ℝ≥0) (f : Sph d →ᵇ ℝ) : Set (Sph d →ᵇ ℝ) :=
  {h | LipschitzWith K h ∧ (∀ x, h x ∈ Icc 0 ‖f‖) ∧
    ∀ φ : ℝ →ᵇ ℝ, ∫ x, φ (h x) ∂normSphereMeasure d = ∫ x, φ (f x) ∂normSphereMeasure d}

/-- The class of the equimeasurable Lipschitz functions is compact. -/
theorem isCompact_lawClass (K : ℝ≥0) (f : Sph d →ᵇ ℝ) : IsCompact (lawClass K f) := by
  refine BoundedContinuousFunction.arzela_ascoli₂ (Icc 0 ‖f‖) isCompact_Icc _ ?_
    (fun h x hh ↦ hh.2.1 x) ?_
  · have h1 : IsClosed {h : Sph d →ᵇ ℝ | LipschitzWith K h} :=
      (isClosed_setOfPred_lipschitzWith K).preimage
        (continuous_pi fun x ↦ continuous_eval_const x)
    have h2 : IsClosed {h : Sph d →ᵇ ℝ | ∀ x, h x ∈ Icc 0 ‖f‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x ↦
        isClosed_Icc.preimage (continuous_eval_const x)
    have h3 : IsClosed {h : Sph d →ᵇ ℝ | ∀ φ : ℝ →ᵇ ℝ,
        ∫ x, φ (h x) ∂normSphereMeasure d = ∫ x, φ (f x) ∂normSphereMeasure d} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun φ ↦ isClosed_eq ?_ continuous_const
      refine continuous_of_dominated (bound := fun _ ↦ ‖φ‖)
        (fun h ↦ (φ.continuous.comp h.continuous).aestronglyMeasurable)
        (fun h ↦ ae_of_all _ fun x ↦ φ.norm_coe_le_norm _) (integrable_const _)
        (ae_of_all _ fun x ↦
          φ.continuous.comp (continuous_eval_const x))
    exact h1.inter (h2.inter h3)
  · exact (LipschitzWith.uniformEquicontinuous _ K
      fun h : lawClass K f ↦ h.property.1).equicontinuous

end AnalysisToolkit.SphereRiesz
