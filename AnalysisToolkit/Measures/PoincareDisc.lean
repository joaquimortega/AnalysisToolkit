/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Hyperbolic
public import AnalysisToolkit.Measures.MassRadius
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

/-!
# The Poincaré disc: ball geometry and measures

`BallGeometry TauCeti.PoincareDisc`: the disc with the distance `TauCeti.hyperbolicDist`
(`artanh` of the pseudo-hyperbolic distance) satisfies the geometric hypothesis of the theory of
locally doubling measures. With the Borel `σ`-algebra given here, `massRadius` and its estimates
apply to measures on it; `massRadius_comap_toUnitDisc` writes the radius of a measure of `ℂ` carried
to the disc.

**Provenance.** `OrtegaCerdaMultipliers/Doubling/HypDisc.lean` of MR1949832 (same author,
Apache-2.0), rewritten on Tau Ceti's Poincaré metric space instead of the type `OC.HDisc`.
-/

public section

open Metric Set TauCeti
open _root_.Complex (UnitDisc)

namespace AnalysisToolkit

/-- The Möbius map that sends `x` to `0`, as an isometry of the Poincaré disc. -/
private noncomputable def moveToZero (x : PoincareDisc) : PoincareDisc ≃ᵢ PoincareDisc where
  toFun z := UnitDisc.toPoincare
    (unitDiscMoebius (PoincareDisc.toUnitDisc x) (PoincareDisc.toUnitDisc z))
  invFun z := UnitDisc.toPoincare
    (unitDiscMoebius (-PoincareDisc.toUnitDisc x) (PoincareDisc.toUnitDisc z))
  left_inv _ := congrArg UnitDisc.toPoincare
    (congrFun (unitDiscMoebius_neg_comp_unitDiscMoebius _) _)
  right_inv _ := congrArg UnitDisc.toPoincare
    (congrFun (unitDiscMoebius_comp_unitDiscMoebius_neg _) _)
  isometry_toFun := PoincareDisc.isometry_unitDiscMoebius _

private theorem moveToZero_self (x : PoincareDisc) : moveToZero x x = UnitDisc.toPoincare 0 :=
  congrArg UnitDisc.toPoincare (unitDiscMoebius_self _)

private theorem dist_zero_left (w : PoincareDisc) :
    dist (UnitDisc.toPoincare 0) w = Real.artanh ‖(PoincareDisc.toUnitDisc w : ℂ)‖ := by
  rw [dist_comm, PoincareDisc.dist_toPoincare_zero_right]

/-- The Möbius transformation which moves a point of the radius of `w` to `0`. -/
private theorem norm_moveToZero_of_eq_mul {w m' : PoincareDisc} {t : ℝ}
    (h0 : 0 < ‖(PoincareDisc.toUnitDisc w : ℂ)‖) (htr : t ≤ ‖(PoincareDisc.toUnitDisc w : ℂ)‖)
    (hm' : (PoincareDisc.toUnitDisc m' : ℂ) =
      ((t / ‖(PoincareDisc.toUnitDisc w : ℂ)‖ : ℝ) : ℂ) * (PoincareDisc.toUnitDisc w : ℂ))
    (htr1 : 0 < 1 - t * ‖(PoincareDisc.toUnitDisc w : ℂ)‖) :
    ‖(moveToZero m' w |>.toUnitDisc : ℂ)‖ =
      (‖(PoincareDisc.toUnitDisc w : ℂ)‖ - t) / (1 - t * ‖(PoincareDisc.toUnitDisc w : ℂ)‖) := by
  set z : ℂ := (PoincareDisc.toUnitDisc w : ℂ) with hz
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set m : ℂ := ((t / r : ℝ) : ℂ) * z
  have hconj : (starRingEnd ℂ) m * z = ((t * r : ℝ) : ℂ) := by
    have hzz : (starRingEnd ℂ) z * z = (r : ℂ) ^ 2 := by rw [_root_.Complex.conj_mul', ← hr]
    have hr' : (r : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.2 h0.ne'
    simp only [m, map_mul, _root_.Complex.conj_ofReal]
    rw [mul_assoc, hzz]
    push_cast
    field_simp
  have hsub : z - m = (((r - t) / r : ℝ) : ℂ) * z := by
    have hr' : (r : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.2 h0.ne'
    simp only [m]
    push_cast
    field_simp
  -- the value of `moveToZero m'` at `w` is the Möbius transform
  change ‖(unitDiscMoebius (PoincareDisc.toUnitDisc m') (PoincareDisc.toUnitDisc w) : ℂ)‖ = _
  rw [coe_unitDiscMoebius, hm', ← hz, hconj, hsub, norm_div, norm_mul,
    ← _root_.Complex.ofReal_one, ← _root_.Complex.ofReal_sub, _root_.Complex.norm_real,
    _root_.Complex.norm_real, Real.norm_of_nonneg htr1.le,
    Real.norm_of_nonneg (div_nonneg (by linarith) hr0), ← hr, div_mul_cancel₀ _ h0.ne']

/-- The subtraction formula of `artanh`, as an identity of logarithms. -/
private theorem artanh_sub_div_one_sub_mul {r t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) (hr1 : r < 1) :
    Real.artanh ((r - t) / (1 - t * r)) = Real.artanh r - Real.artanh t := by
  have hr0 : 0 ≤ r := ht0.trans htr
  have ht1 : t < 1 := htr.trans_lt hr1
  have htr1 : 0 < 1 - t * r := by nlinarith
  have hrI : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hqI : (r - t) / (1 - t * r) ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨le_trans (by norm_num) (div_nonneg (by linarith) htr1.le), ?_⟩
    rw [div_le_one htr1]
    nlinarith
  rw [Real.artanh_eq_half_log hqI, Real.artanh_eq_half_log (Ioo_subset_Icc_self hrI),
    Real.artanh_eq_half_log ⟨by linarith, ht1.le⟩, ← mul_sub, ← Real.log_div]
  · refine congrArg (fun a ↦ 1 / 2 * Real.log a) ?_
    have h1 : (1 : ℝ) - r ≠ 0 := by linarith
    have h2 : (1 : ℝ) - t ≠ 0 := by linarith
    have h3 : (1 : ℝ) + t ≠ 0 := by linarith
    have h4 : 1 - t * r - (r - t) = (1 - r) * (1 + t) := by ring
    have h5 : 1 - t * r + (r - t) = (1 + r) * (1 - t) := by ring
    have h6 := htr1.ne'
    rw [one_add_div h6, one_sub_div h6, h4, h5]
    field_simp
    exact div_self (by rwa [mul_comm] at h6)
  · exact (div_pos (by linarith) (by linarith)).ne'
  · exact (div_pos (by linarith) (by linarith)).ne'

/-- Points between `0` and `w` on the radius. -/
private theorem exists_between_zero (w : PoincareDisc) {s : ℝ} (hs : 0 ≤ s)
    (hsw : s ≤ dist (UnitDisc.toPoincare 0) w) :
    ∃ m, dist (UnitDisc.toPoincare 0) m ≤ s ∧
      dist m w ≤ dist (UnitDisc.toPoincare 0) w - s := by
  rw [dist_zero_left] at hsw ⊢
  set z : ℂ := (PoincareDisc.toUnitDisc w : ℂ)
  set r := ‖z‖ with hr
  have hr1 : r < 1 := (PoincareDisc.toUnitDisc w).norm_lt_one
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrI : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  set t := Real.tanh s
  have ht0 : 0 ≤ t := Real.tanh_nonneg_iff.2 hs
  have htr : t ≤ r := by
    have := Real.tanh_strictMono.monotone hsw
    rwa [Real.tanh_artanh hrI] at this
  rcases hr0.eq_or_lt with h0 | h0
  · refine ⟨UnitDisc.toPoincare 0, by simpa using hs, ?_⟩
    have hs0 : s = 0 := le_antisymm (by rwa [← h0, Real.artanh_zero] at hsw) hs
    rw [hs0, sub_zero, dist_zero_left]
  have ht1 : t < 1 := Real.tanh_lt_one s
  set m : ℂ := ((t / r : ℝ) : ℂ) * z
  have hm : ‖m‖ = t := by
    rw [norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hr,
      div_mul_cancel₀ _ h0.ne']
  set m' : PoincareDisc := UnitDisc.toPoincare (UnitDisc.mk m (by rwa [hm]))
  have hm' : (PoincareDisc.toUnitDisc m' : ℂ) = m := rfl
  refine ⟨m', ?_, ?_⟩
  · rw [dist_zero_left, hm', hm, Real.artanh_tanh]
  have htr1 : 0 < 1 - t * r := by nlinarith
  have hq : ‖(moveToZero m' w |>.toUnitDisc : ℂ)‖ = (r - t) / (1 - t * r) :=
    norm_moveToZero_of_eq_mul h0 htr hm' htr1
  have hdist : dist m' w = Real.artanh ((r - t) / (1 - t * r)) := by
    rw [← (moveToZero m').dist_eq, moveToZero_self, dist_zero_left, hq]
  rw [hdist, show s = Real.artanh t from (Real.artanh_tanh s).symm]
  exact le_of_eq (artanh_sub_div_one_sub_mul ht0 htr hr1)

/-- Compact Euclidean discs are compact for the hyperbolic distance. -/
private theorem totallyBounded_ball_zero (R ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset PoincareDisc,
      ball (UnitDisc.toPoincare 0) R ⊆ ⋃ y ∈ s, ball y ε := by
  classical
  set t := Real.tanh R
  have ht : ∀ z : closedBall (0 : ℂ) t, ‖(z : ℂ)‖ < 1 := fun z ↦
    (mem_closedBall_zero_iff.1 z.property).trans_lt (Real.tanh_lt_one R)
  set f : closedBall (0 : ℂ) t → PoincareDisc := fun z ↦
    UnitDisc.toPoincare (UnitDisc.mk z (ht z))
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    have hden : ∀ w : closedBall (0 : ℂ) t,
        1 - (starRingEnd ℂ) (z : ℂ) * (w : ℂ) ≠ 0 := fun w ↦
      one_sub_conj_mul_ne_zero_unitDisc (UnitDisc.mk w (ht w)) (UnitDisc.mk z (ht z))
    have heq : ∀ w, dist (f w) (f z) =
        Real.artanh ‖((w : ℂ) - z) / (1 - (starRingEnd ℂ) (z : ℂ) * w)‖ := fun w ↦ by
      rw [dist_comm, ← (moveToZero (f z)).dist_eq, moveToZero_self, dist_zero_left]
      exact congrArg (fun a : ℂ ↦ Real.artanh ‖a‖) (coe_unitDiscMoebius _ _)
    simp only [heq]
    have hc : Continuous fun w : closedBall (0 : ℂ) t ↦
        ‖((w : ℂ) - z) / (1 - (starRingEnd ℂ) (z : ℂ) * w)‖ :=
      ((continuous_subtypeVal.sub continuous_const).div
        (continuous_const.sub (continuous_const.mul continuous_subtypeVal)) hden).norm
    have h0 : ContinuousAt Real.artanh 0 :=
      (Real.continuousOn_artanh.continuousAt (Ioo_mem_nhds (by norm_num) one_pos))
    have h := (hc.tendsto z)
    rw [sub_self, zero_div, norm_zero] at h
    simpa [Function.comp_def] using h0.tendsto.comp h
  have : CompactSpace (closedBall (0 : ℂ) t) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 t)
  obtain ⟨c, -, hc, hcov⟩ := finite_cover_balls_of_compact (isCompact_range hf) hε
  refine ⟨hc.toFinset, fun w hw ↦ ?_⟩
  have hwR : ‖(PoincareDisc.toUnitDisc w : ℂ)‖ ≤ t := by
    rw [mem_ball, dist_comm, dist_zero_left] at hw
    have := Real.tanh_strictMono.monotone hw.le
    rwa [Real.tanh_artanh ⟨lt_of_lt_of_le (by norm_num) (norm_nonneg _),
      (PoincareDisc.toUnitDisc w).norm_lt_one⟩] at this
  have hw' : w ∈ range f :=
    ⟨⟨_, mem_closedBall_zero_iff.2 hwR⟩, PoincareDisc.toUnitDisc.injective
      (UnitDisc.coe_injective rfl)⟩
  simpa using hcov hw'

/-- The hyperbolic disc satisfies `BallGeometry`. -/
instance BallGeometry.poincareDisc : BallGeometry PoincareDisc where
  exists_between x y s hs hsd := by
    set e := moveToZero x
    have hx : e x = UnitDisc.toPoincare 0 := moveToZero_self x
    rw [← e.dist_eq, hx] at hsd
    obtain ⟨m, h1, h2⟩ := exists_between_zero (e y) hs hsd
    refine ⟨e.symm m, ?_, ?_⟩
    · rwa [← e.dist_eq, e.apply_symm_apply, hx]
    · rwa [← e.dist_eq, e.apply_symm_apply, ← e.dist_eq x y, hx]
  exists_far x r := by
    set e := moveToZero x
    have ht : ‖((Real.tanh (max r 0) : ℝ) : ℂ)‖ < 1 := by
      rw [_root_.Complex.norm_real, Real.norm_of_nonneg (Real.tanh_nonneg_iff.2 (le_max_right _ _))]
      exact Real.tanh_lt_one _
    refine ⟨e.symm (UnitDisc.toPoincare (UnitDisc.mk _ ht)), ?_⟩
    rw [← e.dist_eq, e.apply_symm_apply, moveToZero_self, dist_zero_left]
    change r ≤ Real.artanh ‖((Real.tanh (max r 0) : ℝ) : ℂ)‖
    rw [_root_.Complex.norm_real, Real.norm_of_nonneg (Real.tanh_nonneg_iff.2 (le_max_right _ _)),
      Real.artanh_tanh]
    exact le_max_left _ _
  covering R ε hε := by
    classical
    obtain ⟨s, hs⟩ := totallyBounded_ball_zero R ε hε
    refine ⟨s.card, fun x ↦ ?_⟩
    set e := moveToZero x
    refine ⟨s.image e.symm, Finset.card_image_le, fun z hz ↦ ?_⟩
    have hz' : e z ∈ ball (UnitDisc.toPoincare 0) R := by
      rwa [← moveToZero_self x, mem_ball, e.dist_eq]
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hs hz')
    refine mem_iUnion₂.2 ⟨e.symm y, Finset.mem_image_of_mem _ hy, ?_⟩
    rwa [mem_ball, ← e.dist_eq, e.apply_symm_apply]

/-- The Borel `σ`-algebra of the Poincaré disc. -/
noncomputable instance instMeasurableSpacePoincareDisc : MeasurableSpace PoincareDisc := borel _

/-- The `σ`-algebra of the Poincaré disc is the Borel one. -/
instance instBorelSpacePoincareDisc : BorelSpace PoincareDisc := ⟨rfl⟩

/-- The inclusion of the Poincaré disc in `ℂ` is a measurable embedding. -/
theorem measurableEmbedding_coe_toUnitDisc :
    MeasurableEmbedding fun z : PoincareDisc ↦ (PoincareDisc.toUnitDisc z : ℂ) := by
  set f : ball (0 : ℂ) 1 → PoincareDisc := fun z ↦
    UnitDisc.toPoincare (UnitDisc.mk z (mem_ball_zero_iff.1 z.property))
  set g : PoincareDisc → ball (0 : ℂ) 1 := fun z ↦
    ⟨PoincareDisc.toUnitDisc z, PoincareDisc.coe_mem_ball z⟩
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    have hc : Continuous fun w : ball (0 : ℂ) 1 ↦ hyperbolicDist (w : ℂ) z :=
      continuousOn_hyperbolicDist.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        fun w ↦ ⟨w.property, z.property⟩
    have h := hc.tendsto z
    rwa [show hyperbolicDist (z : ℂ) z = 0 by
      simp] at h
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w ↦
      tendsto_iff_dist_tendsto_zero.2 ?_) _
    have hle : ∀ z : PoincareDisc, dist (PoincareDisc.toUnitDisc z : ℂ) (PoincareDisc.toUnitDisc w)
        ≤ Real.tanh (dist z w) * 2 := fun z ↦ by
      set a : ℂ := (PoincareDisc.toUnitDisc z : ℂ)
      set b : ℂ := (PoincareDisc.toUnitDisc w : ℂ)
      have ha1 : ‖a‖ < 1 := (PoincareDisc.toUnitDisc z).norm_lt_one
      have hb1 : ‖b‖ < 1 := (PoincareDisc.toUnitDisc w).norm_lt_one
      have hρ : pseudoHyperbolicExpr a b = Real.tanh (dist z w) :=
        (tanh_hyperbolicDist ha1 hb1).symm
      have hden : ‖1 - (starRingEnd ℂ) b * a‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, _root_.Complex.norm_conj]
        linarith [(mul_le_of_le_one_left (norm_nonneg a) hb1.le).trans ha1.le]
      have hpos := norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ha1.le hb1
      rw [pseudoHyperbolicExpr_eq_norm_div_norm, div_eq_iff hpos.ne'] at hρ
      rw [_root_.dist_eq_norm, hρ]
      refine mul_le_mul_of_nonneg_left hden ?_
      rw [← show pseudoHyperbolicExpr a b = Real.tanh (dist z w) from
        (tanh_hyperbolicDist ha1 hb1).symm]
      exact pseudoHyperbolicExpr_nonneg a b
    refine squeeze_zero (fun _ ↦ dist_nonneg) hle ?_
    have h : Continuous fun z : PoincareDisc ↦ Real.tanh (dist z w) * 2 := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact ((Real.continuous_sinh.comp (continuous_id.dist continuous_const)).div
        (Real.continuous_cosh.comp (continuous_id.dist continuous_const))
        fun _ ↦ (Real.cosh_pos _).ne').mul continuous_const
    simpa using h.tendsto w
  set e : PoincareDisc ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := g
      invFun := f
      left_inv := fun z ↦ PoincareDisc.toUnitDisc.injective (UnitDisc.coe_injective rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := hg
      continuous_invFun := hf }
  exact (MeasurableEmbedding.subtypeVal measurableSet_ball).comp e.measurableEmbedding

/-- The radius of the ball of mass one of a measure `μ` of `ℂ`, carried to the Poincaré disc: the
balls are the hyperbolic discs. -/
theorem massRadius_comap_toUnitDisc (μ : MeasureTheory.Measure ℂ) (z : PoincareDisc) :
    massRadius (μ.comap fun w : PoincareDisc ↦ (PoincareDisc.toUnitDisc w : ℂ)) z =
      sInf {r : ℝ | 0 < r ∧
        1 ≤ μ {w ∈ ball (0 : ℂ) 1 | hyperbolicDist (PoincareDisc.toUnitDisc z : ℂ) w < r}} := by
  rw [massRadius_comap measurableEmbedding_coe_toUnitDisc]
  have h : ∀ r : ℝ, (fun w : PoincareDisc ↦ (PoincareDisc.toUnitDisc w : ℂ)) '' ball z r =
      {w ∈ ball (0 : ℂ) 1 | hyperbolicDist (PoincareDisc.toUnitDisc z : ℂ) w < r} := by
    intro r
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ball'] at hv
      exact ⟨PoincareDisc.coe_mem_ball v, hv⟩
    · rintro ⟨hw, h⟩
      refine ⟨UnitDisc.toPoincare (UnitDisc.mk w (mem_ball_zero_iff.1 hw)), ?_, rfl⟩
      rw [mem_ball']
      exact h
  simp only [h]

end AnalysisToolkit
