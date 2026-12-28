/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# The zero set of a function with nonzero derivative as a Lipschitz graph

## Main results

* `AnalysisToolkit.RiemannianManifold.exists_lipschitz_graph`: if `h` on `F × ℝ` has the strict
  derivative `c dz`, `c > 0`, at a zero, then nearby `{h < 0}` lies below the graph of an
  `η`-Lipschitz function and `{h = 0}` is the graph, for any given `η > 0`.
* `AnalysisToolkit.RiemannianManifold.exists_isometry_lipschitz_graph`: the same in `ℝⁿ`, in
  suitable orthonormal coordinates, at a zero where the strict derivative does not vanish.

Unlike the implicit function theorem, this gives a graph with a small Lipschitz constant and no
differentiability. The product `F × ℝ` carries the `L²` norm.

**Provenance.** MR4929479, `Monotonicity/Geometry/Minkowski/Euclidean.lean`. The volume of a slab is
now private in `AnalysisToolkit.Manifold.Minkowski.Pieces`.
-/

@[expose] public section

open MeasureTheory Module Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace AnalysisToolkit.RiemannianManifold

/-- Orthonormal coordinates `(y, z)` of `ℝⁿ` such that `z` is the component along the unit
vector `e`. -/
private theorem exists_isometry_snd_eq_inner {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∀ x, (T x).snd = ⟪e, x⟫_ℝ := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ e
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at he
  have hdim : finrank ℝ Kᗮ = n - 1 := by
    have h := K.finrank_add_finrank_orthogonal
    rw [finrank_span_singleton he0, finrank_euclideanSpace_fin] at h
    omega
  let b : Kᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hdim)).repr
  let c : K ≃ₗᵢ[ℝ] ℝ := (LinearIsometryEquiv.toSpanUnitSingleton e he).symm
  refine ⟨K.orthogonalDecomposition.trans ((LinearIsometryEquiv.withLpProdComm 2 ℝ K Kᗮ).trans
    (LinearIsometryEquiv.withLpProdCongr 2 b c)), fun x ↦ ?_⟩
  -- the second component of the composed isometry is `c` of the projection
  change c (K.orthogonalProjectionOnto x) = ⟪e, x⟫_ℝ
  have h : LinearIsometryEquiv.toSpanUnitSingleton e he ⟪e, x⟫_ℝ
      = K.orthogonalProjectionOnto x := by
    apply Subtype.ext
    rw [LinearIsometryEquiv.toSpanUnitSingleton_apply]
    exact (Submodule.starProjection_unit_singleton ℝ he x).symm
  rw [← h]
  exact LinearIsometryEquiv.symm_apply_apply _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- A function close to `c z`, `c > 0`, on a cylinder of radius and half height `a` increases along
the fibres. -/
private theorem strictMonoOn_of_almost_vertical {h : WithLp 2 (F × ℝ) → ℝ}
    {w₀ : WithLp 2 (F × ℝ)} {c δ a : ℝ} (hc : 0 < c) (hδ1 : δ < 1)
    (hest : ∀ w w' : WithLp 2 (F × ℝ), dist w.fst w₀.fst ≤ a → dist w.snd w₀.snd ≤ a →
      dist w'.fst w₀.fst ≤ a → dist w'.snd w₀.snd ≤ a →
      |h w - h w' - c * (w.snd - w'.snd)| ≤ δ * c * (‖w.fst - w'.fst‖ + |w.snd - w'.snd|))
    {y : F} (hy : dist y w₀.fst ≤ a) :
    StrictMonoOn (fun z ↦ h (WithLp.toLp 2 (y, z))) (Metric.closedBall w₀.snd a) := by
  intro z hz z' hz' hzz'
  have h1 := (abs_le.1 (hest (WithLp.toLp 2 (y, z')) (WithLp.toLp 2 (y, z)) hy hz' hy hz)).1
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_self, norm_zero, zero_add] at h1
  rw [abs_of_pos (sub_pos.2 hzz')] at h1
  nlinarith [mul_pos hc (sub_pos.2 hzz')]

omit [NormedSpace ℝ F] in
/-- A function close to `c z`, `c > 0`, on a cylinder of radius and half height `a`, and zero at the
centre, increases along the fibres and vanishes on each of them. -/
private theorem exists_zero_of_almost_vertical {h : WithLp 2 (F × ℝ) → ℝ}
    {w₀ : WithLp 2 (F × ℝ)} {c δ a : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (h0 : h w₀ = 0) (ha : 0 < a)
    (hcont' : ContinuousOn h {w | dist w.fst w₀.fst ≤ a ∧ dist w.snd w₀.snd ≤ a})
    (hest : ∀ w w' : WithLp 2 (F × ℝ), dist w.fst w₀.fst ≤ a → dist w.snd w₀.snd ≤ a →
      dist w'.fst w₀.fst ≤ a → dist w'.snd w₀.snd ≤ a →
      |h w - h w' - c * (w.snd - w'.snd)| ≤ δ * c * (‖w.fst - w'.fst‖ + |w.snd - w'.snd|)) :
    (∀ y, dist y w₀.fst ≤ a →
      StrictMonoOn (fun z ↦ h (WithLp.toLp 2 (y, z))) (Metric.closedBall w₀.snd a)) ∧
    ∀ y, dist y w₀.fst < a → ∃ z, dist z w₀.snd < a ∧ h (WithLp.toLp 2 (y, z)) = 0 := by
  let P : F → ℝ → WithLp 2 (F × ℝ) := fun y z ↦ WithLp.toLp 2 (y, z)
  refine ⟨fun y hy ↦ strictMonoOn_of_almost_vertical hc (hδ2.trans (by norm_num)) hest hy, ?_⟩
  change ∀ y, dist y w₀.fst < a → ∃ z, dist z w₀.snd < a ∧ h (P y z) = 0 -- `P y z = (y, z)`
  intro y hy
  have hIcc : ∀ z ∈ Icc (w₀.snd - a) (w₀.snd + a), dist z w₀.snd ≤ a := fun z hz ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcont : ContinuousOn (fun z ↦ h (P y z)) (Icc (w₀.snd - a) (w₀.snd + a)) := by
    refine hcont'.comp ?_ fun z hz ↦ ⟨hy.le, hIcc z hz⟩
    exact ((WithLp.prod_continuous_toLp 2 F ℝ).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hend : ∀ σ : ℝ, |σ| = a → 0 < h (P y (w₀.snd + σ)) * σ := by
    intro σ hσ
    have hz : dist (w₀.snd + σ) w₀.snd ≤ a := by simp [hσ]
    have h1 := hest (P y (w₀.snd + σ)) w₀ hy.le hz (by rw [dist_self]; exact ha.le)
      (by rw [dist_self]; exact ha.le)
    simp only [P, WithLp.toLp_fst, WithLp.toLp_snd, add_sub_cancel_left, h0, sub_zero,
      hσ] at h1
    rw [← dist_eq_norm] at h1
    have h2 : δ * c * (dist y w₀.fst + a) < c * a := by
      have : δ * (dist y w₀.fst + a) < a := by
        nlinarith [dist_nonneg (x := y) (y := w₀.fst)]
      calc δ * c * (dist y w₀.fst + a) = c * (δ * (dist y w₀.fst + a)) := by ring
        _ < c * a := mul_lt_mul_of_pos_left this hc
    have h3 := h1.trans_lt h2
    rw [abs_lt] at h3
    rcases (abs_eq ha.le).1 hσ with hσa | hσa <;> rw [hσa] at h3 ⊢
    · refine mul_pos ?_ ha
      change 0 < h (P y (w₀.snd + a)) -- the beta-reduced form
      simp only [P]
      linarith [h3.1]
    · refine mul_pos_of_neg_of_neg ?_ (neg_lt_zero.2 ha)
      change h (P y (w₀.snd + -a)) < 0 -- the beta-reduced form
      simp only [P]
      linarith [h3.2]
  have h1 := hend (-a) (by rw [abs_neg, abs_of_pos ha])
  have h2 := hend a (abs_of_pos ha)
  rw [← sub_eq_add_neg] at h1
  have h1' : h (P y (w₀.snd - a)) < 0 := neg_of_mul_pos_left h1 (neg_lt_zero.2 ha).le
  have h2' : 0 < h (P y (w₀.snd + a)) := pos_of_mul_pos_left h2 ha.le
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (by linarith) hcont ⟨h1', h2'⟩
  refine ⟨z, ?_, hz0⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

omit [NormedSpace ℝ F] in
/-- The fibrewise zeros `g y` of a function close to `c z`, `c > 0`, depend in a Lipschitz way on
`y`, with constant `δ / (1 - δ)`. -/
private theorem lipschitzOnWith_of_almost_vertical {h : WithLp 2 (F × ℝ) → ℝ}
    {w₀ : WithLp 2 (F × ℝ)} {c δ a : ℝ} {η : ℝ≥0} (hc : 0 < c) (hδ1 : δ < 1)
    (hδη : δ = η * (1 - δ)) {g : F → ℝ}
    (hg : ∀ y, dist y w₀.fst < a → dist (g y) w₀.snd < a ∧ h (WithLp.toLp 2 (y, g y)) = 0)
    (hest : ∀ w w' : WithLp 2 (F × ℝ), dist w.fst w₀.fst ≤ a → dist w.snd w₀.snd ≤ a →
      dist w'.fst w₀.fst ≤ a → dist w'.snd w₀.snd ≤ a →
      |h w - h w' - c * (w.snd - w'.snd)| ≤ δ * c * (‖w.fst - w'.fst‖ + |w.snd - w'.snd|)) :
    LipschitzOnWith η g (Metric.ball w₀.fst a) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
  rw [Metric.mem_ball] at hy hy'
  have h1 := hest (WithLp.toLp 2 (y, g y)) (WithLp.toLp 2 (y', g y')) hy.le (hg y hy).1.le
    hy'.le (hg y' hy').1.le
  rw [(hg y hy).2, (hg y' hy').2, sub_self, zero_sub, abs_neg] at h1
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1
  rw [abs_mul, abs_of_pos hc, ← dist_eq_norm, ← Real.dist_eq] at h1
  have h2 : dist (g y) (g y') ≤ δ * (dist y y' + dist (g y) (g y')) := by
    refine le_of_mul_le_mul_left ?_ hc
    linarith
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 1 - δ by linarith)
  calc dist (g y) (g y') * (1 - δ) ≤ δ * dist y y' := by linarith
    _ = η * dist y y' * (1 - δ) := by
      conv_lhs => rw [hδη]
      ring

/-- Near a point where `h` has the strict derivative `c dz`, `c > 0`, the function `h` is close to
`c z` on a cylinder contained in a given neighbourhood. -/
private theorem exists_cylinder_almost_vertical {h : WithLp 2 (F × ℝ) → ℝ}
    {w₀ : WithLp 2 (F × ℝ)} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {h' : WithLp 2 (F × ℝ) →L[ℝ] ℝ} (hh' : ∀ w, h' w = c * w.snd)
    (hd : HasStrictFDerivAt h h' w₀) {U : Set (WithLp 2 (F × ℝ))} (hU : U ∈ 𝓝 w₀) :
    ∃ a > 0, (∀ w : WithLp 2 (F × ℝ), dist w.fst w₀.fst ≤ a → dist w.snd w₀.snd ≤ a → w ∈ U) ∧
      ContinuousOn h {w | dist w.fst w₀.fst ≤ a ∧ dist w.snd w₀.snd ≤ a} ∧
      ∀ w w' : WithLp 2 (F × ℝ), dist w.fst w₀.fst ≤ a → dist w.snd w₀.snd ≤ a →
        dist w'.fst w₀.fst ≤ a → dist w'.snd w₀.snd ≤ a →
        |h w - h w' - c * (w.snd - w'.snd)| ≤ δ * c * (‖w.fst - w'.fst‖ + |w.snd - w'.snd|) := by
  obtain ⟨s, hs, happ⟩ := hd.approximates_deriv_on_nhds (c := (δ * c).toNNReal)
    (Or.inr (Real.toNNReal_pos.2 (mul_pos hδ hc)))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hU)
  have hmk : ∀ w : WithLp 2 (F × ℝ), dist w.fst w₀.fst ≤ R / 3 → dist w.snd w₀.snd ≤ R / 3 →
      w ∈ s ∩ U := by
    intro w h1 h2
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans_lt ?_
    rw [WithLp.sub_fst, WithLp.sub_snd, ← dist_eq_norm, ← dist_eq_norm]
    linarith
  refine ⟨R / 3, by positivity, fun w h1 h2 ↦ (hmk w h1 h2).2,
    happ.continuousOn.mono fun w hw ↦ (hmk w hw.1 hw.2).1, fun w w' h1 h2 h3 h4 ↦ ?_⟩
  have h5 := happ w (hmk w h1 h2).1 w' (hmk w' h3 h4).1
  rw [hh', Real.coe_toNNReal _ (mul_pos hδ hc).le, Real.norm_eq_abs, WithLp.sub_snd] at h5
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos hδ hc).le)
  have := WithLp.prod_norm_le_norm_fst_add_norm_snd (w - w')
  rwa [WithLp.sub_fst, WithLp.sub_snd] at this

/-- **Local graph.** If `h` has the strict derivative `c dz` at a zero `w₀`, `c > 0`, then near
`w₀` the set `{h < 0}` lies below the graph of an `η`-Lipschitz function and `{h = 0}` is the graph.
-/
theorem exists_lipschitz_graph {h : WithLp 2 (F × ℝ) → ℝ} {w₀ : WithLp 2 (F × ℝ)} {c : ℝ}
    (hc : 0 < c) {h' : WithLp 2 (F × ℝ) →L[ℝ] ℝ} (hh' : ∀ w, h' w = c * w.snd)
    (hd : HasStrictFDerivAt h h' w₀) (h0 : h w₀ = 0) {η : ℝ≥0} (hη : 0 < η)
    {U : Set (WithLp 2 (F × ℝ))} (hU : U ∈ 𝓝 w₀) :
    ∃ g : F → ℝ, LipschitzWith η g ∧ g w₀.fst = w₀.snd ∧ ∃ a > 0,
      ∀ w : WithLp 2 (F × ℝ), dist w.fst w₀.fst < a → dist w.snd w₀.snd ≤ a →
        w ∈ U ∧ (h w < 0 ↔ w.snd < g w.fst) ∧ (h w = 0 ↔ w.snd = g w.fst) := by
  wlog hη1 : η < 1 generalizing η
  · obtain ⟨g, hg, hg'⟩ := this (η := 1 / 2) (by norm_num) (NNReal.half_lt_self one_ne_zero)
    exact ⟨g, hg.weaken ((NNReal.half_lt_self one_ne_zero).le.trans (not_lt.1 hη1)), hg'⟩
  have : (0 : ℝ) < η := hη
  have : (η : ℝ) < 1 := hη1
  set δ : ℝ := η / (1 + η) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ < 1 / 2 := by
    rw [hδdef, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hδη : δ = η * (1 - δ) := by
    rw [hδdef]
    field_simp
    ring
  obtain ⟨a, ha, haU, hcont, hest⟩ := exists_cylinder_almost_vertical hc hδ hh' hd hU
  obtain ⟨hmono, hzero⟩ := exists_zero_of_almost_vertical hc hδ hδ2 h0 ha hcont hest
  choose! g hg hg0 using hzero
  have hlip : LipschitzOnWith η g (Metric.ball w₀.fst a) :=
    lipschitzOnWith_of_almost_vertical hc (hδ2.trans (by norm_num)) hδη
      (fun y hy ↦ ⟨hg y hy, hg0 y hy⟩) hest
  obtain ⟨g', hg', heq⟩ := hlip.extend_real
  have hself : dist w₀.fst w₀.fst < a := by rwa [dist_self]
  have hg'0 : g' w₀.fst = w₀.snd := by
    rw [← heq (Metric.mem_ball_self ha)]
    have h1 : h (WithLp.toLp 2 (w₀.fst, w₀.snd)) = 0 := h0
    exact (hmono _ hself.le).injOn (hg _ hself).le (Metric.mem_closedBall_self ha.le)
      ((hg0 _ hself).trans h1.symm)
  refine ⟨g', hg', hg'0, a, ha, fun w hw1 hw2 ↦ ⟨haU w hw1.le hw2, ?_⟩⟩
  have hzg : g w.fst ∈ Metric.closedBall w₀.snd a := (hg _ hw1).le
  have hlt := (hmono _ hw1.le).lt_iff_lt (show w.snd ∈ Metric.closedBall w₀.snd a from hw2) hzg
  have heq0 := (hmono _ hw1.le).injOn.eq_iff (show w.snd ∈ Metric.closedBall w₀.snd a from hw2) hzg
  have hroot : h (WithLp.toLp 2 (w.fst, g w.fst)) = 0 := hg0 _ hw1
  have hwP : WithLp.toLp 2 (w.fst, w.snd) = w := rfl
  rw [hroot, hwP] at hlt heq0
  rw [← show g w.fst = g' w.fst from heq hw1]
  exact ⟨hlt, heq0⟩

/-- The local graph lemma for `f ∘ S`, where `S` is a linear change of coordinates. -/
private theorem exists_lipschitz_graph_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {q : X} {L : X →L[ℝ] ℝ} (S : WithLp 2 (F × ℝ) →L[ℝ] X) {w₀ : WithLp 2 (F × ℝ)}
    (hS : S w₀ = q) {c : ℝ} (hc : 0 < c) (hLS : ∀ w, L (S w) = c * w.snd)
    (hd : HasStrictFDerivAt f L q) (h0 : f q = 0) {η : ℝ≥0} (hη : 0 < η)
    {U : Set X} (hU : U ∈ 𝓝 q) :
    ∃ g : F → ℝ, LipschitzWith η g ∧ g w₀.fst = w₀.snd ∧ ∃ a > 0,
      ∀ w : WithLp 2 (F × ℝ), dist w.fst w₀.fst < a → dist w.snd w₀.snd ≤ a →
        S w ∈ U ∧ (f (S w) < 0 ↔ w.snd < g w.fst) ∧ (f (S w) = 0 ↔ w.snd = g w.fst) := by
  subst hS
  exact exists_lipschitz_graph hc (h' := L.comp S) hLS (hd.comp w₀ S.hasStrictFDerivAt) h0 hη
    (S.continuous.continuousAt hU)

/-- **Local graph in `ℝⁿ`.** Near a zero `q` where the strict derivative of `f` is not `0`, there
are orthonormal coordinates `(y, z)` in which `{f < 0}` lies below the graph of an `η`-Lipschitz
function and `{f = 0}` is the graph. -/
theorem exists_isometry_lipschitz_graph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt f L q) (hL : L ≠ 0) (h0 : f q = 0) {η : ℝ≥0} (hη : 0 < η)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 q) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, LipschitzWith η g ∧ g (T q).fst = (T q).snd ∧
        ∃ a > 0, ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
          dist w.fst (T q).fst < a → dist w.snd (T q).snd ≤ a →
            T.symm w ∈ U ∧ (f (T.symm w) < 0 ↔ w.snd < g w.fst) ∧
              (f (T.symm w) = 0 ↔ w.snd = g w.fst) := by
  obtain ⟨v, hv⟩ : ∃ v, ∀ x, L x = ⟪v, x⟫_ℝ :=
    ⟨(InnerProductSpace.toDual ℝ _).symm L, fun x ↦
      (InnerProductSpace.toDual_symm_apply (y := L)).symm⟩
  have hv0 : v ≠ 0 := by
    intro h
    refine hL (ContinuousLinearMap.ext fun x ↦ ?_)
    rw [hv, h, inner_zero_left]
    rfl
  have hc : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have he1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  obtain ⟨T, hT⟩ := exists_isometry_snd_eq_inner _ he1
  obtain ⟨S, hS⟩ : ∃ S : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n), ⇑S = T.symm :=
    ⟨T.symm.toContinuousLinearEquiv.toContinuousLinearMap, rfl⟩
  have hLS : ∀ w, (L.comp S) w = ‖v‖ * w.snd := by
    intro w
    have h2 : w.snd = ⟪‖v‖⁻¹ • v, T.symm w⟫_ℝ := by rw [← hT, T.apply_symm_apply]
    rw [ContinuousLinearMap.comp_apply, hS, hv, h2, real_inner_smul_left,
      mul_inv_cancel_left₀ hc.ne']
  have hsymm : S (T q) = q := by rw [hS, T.symm_apply_apply]
  have hLS' : ∀ w, L (S w) = ‖v‖ * w.snd := hLS
  obtain ⟨g, hg, hg0, a, ha, hgr⟩ := exists_lipschitz_graph_comp S hsymm hc hLS' hd h0 hη hU
  refine ⟨T, g, hg, hg0, a, ha, fun w h1 h2 ↦ ?_⟩
  have h := hgr w h1 h2
  rwa [hS] at h

end AnalysisToolkit.RiemannianManifold
