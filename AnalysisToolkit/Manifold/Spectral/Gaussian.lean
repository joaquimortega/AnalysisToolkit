/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Gaussian functions with a matrix in a basis

For a basis `e` of a finite-dimensional space `E` and a matrix `A`, the Gaussian function
`gaussian e A s v = (4πs)^{-n/2} exp (-⟨A v, v⟩ / 4s)`, where `⟨A v, v⟩ = Matrix.toBilin e A v v`.
For positive definite `A` it is, up to the factor `√(det A)`, the fundamental solution of
`∂_s = ∑ (A⁻¹)_{ij} ∂_i ∂_j`.

## Main results

* `integral_gaussian`: for `A` positive definite, the integral for the Haar measure `e.addHaar` is
  `(det A)^{-1/2}`.
* `gaussian_sq`, `hasDerivAt_gaussian`, `fderiv_gaussian`, `fderiv_fderiv_gaussian`: the square and
  the derivatives.
* `exists_gaussian_le`: uniform Gaussian bounds for a continuous family of positive definite
  matrices on a compact set.

**Provenance.** First part of `BeurlingLandau/Manifold/Gaussian.lean` of MR2956935 (same author,
Apache-2.0); the quadratic form of the source is replaced by `Matrix.toBilin`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology Matrix

namespace AnalysisToolkit.Spectral.HeatParametrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (e : Basis (Fin n) ℝ E)

/-- The Gaussian function `(4πs)^{-n/2} exp (-⟨A v, v⟩ / 4s)` of time `s` with the matrix `A`, where
`⟨A v, v⟩ = Matrix.toBilin e A v v` is the quadratic form with matrix `A` in the basis `e`. No
factor `√(det A)` is included: its integral is `(det A)^{-1/2}`. -/
noncomputable def gaussian (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (v : E) : ℝ :=
  (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-Matrix.toBilin e A v v / (4 * s))

variable {e}

/-- The quadratic form with matrix `A` in the basis `e` as a double sum. -/
private lemma toBilin_self_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (v : E) :
    Matrix.toBilin e A v v = ∑ i, ∑ j, A i j * e.repr v i * e.repr v j := by
  rw [Matrix.toBilin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The quadratic form with matrix `A` as a dot product of coordinate vectors. -/
lemma toBilin_self_eq_dotProduct (A : Matrix (Fin n) (Fin n) ℝ) (v : E) :
    Matrix.toBilin e A v v = e.equivFun v ⬝ᵥ (A *ᵥ e.equivFun v) := by
  simp only [toBilin_self_eq_sum, dotProduct, Matrix.mulVec, Basis.equivFun_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The coordinates in a basis are smooth. -/
private lemma contDiff_repr [FiniteDimensional ℝ E] (i : Fin n) :
    ContDiff ℝ ∞ (fun v : E ↦ e.repr v i) :=
  (LinearMap.toContinuousLinearMap (e.coord i)).contDiff

/-- A quadratic form is smooth. -/
private lemma contDiff_toBilin_self [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun v ↦ Matrix.toBilin e A v v) := by
  simp only [toBilin_self_eq_sum]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_repr i)).mul (contDiff_repr j)

/-- A Gaussian function is nonnegative. -/
lemma gaussian_nonneg (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    0 ≤ gaussian e A s v := by
  unfold gaussian
  positivity

/-- A positive definite matrix has a symmetric square root, whose determinant is `√(det A)`. -/
private lemma exists_sqrt_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B * B = A ∧ B.transpose = B ∧ B.det = √A.det := by
  open scoped MatrixOrder in
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A := hA.posSemidef.nonneg
  open scoped MatrixOrder in
  refine ⟨CFC.sqrt A, CFC.sqrt_mul_sqrt_self A h0, ?_, by
    rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.det_pos.le]; simp⟩
  open scoped MatrixOrder in
  have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The coordinates in the basis `e` carry the Haar measure of `e` to the Lebesgue measure. -/
private lemma map_equivFun_addHaar [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map e.equivFun e.addHaar = volume := by
  have h1 : e.map e.equivFun = Pi.basisFun ℝ (Fin n) := by
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    ext j
    simp [Pi.single_apply, eq_comm]
  have h2 := e.map_addHaar e.equivFun.toContinuousLinearEquiv
  have h3 : (Pi.basisFun ℝ (Fin n)).addHaar = volume := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
  rw [← h3, ← h1]
  exact h2

/-- The integral of `exp (-⟨y, y⟩ / 4s)` over `ℝⁿ` is `(4πs)^{n/2}`. -/
private lemma integral_exp_neg_dotProduct_self (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ y : Fin n → ℝ, Real.exp (-(y ⬝ᵥ y) / (4 * s)) = (4 * Real.pi * s) ^ ((n : ℝ) / 2) := by
  have h := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(4 * s)⁻¹ * ‖w‖ ^ 2))
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin] at h
  have h4 : Real.pi / (4 * s)⁻¹ = 4 * Real.pi * s := by
    rw [div_inv_eq_mul]; ring
  rw [h4] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hn : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  simp only [hn]
  congr 1
  ring

/-- The Gaussian function of a positive definite matrix `A` is integrable, with integral
`(det A)^{-1/2}`. -/
theorem integral_gaussian [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    Integrable (gaussian e A s) e.addHaar ∧ ∫ v, gaussian e A s v ∂e.addHaar = (√A.det)⁻¹ := by
  obtain ⟨B, hBB, hBt, hBdet⟩ := exists_sqrt_of_posDef hA
  have hdet : 0 < √A.det := Real.sqrt_pos.2 hA.det_pos
  have hB0 : B.det ≠ 0 := by rw [hBdet]; exact hdet.ne'
  set F : (Fin n → ℝ) → ℝ := fun y ↦ Real.exp (-(y ⬝ᵥ y) / (4 * s)) with hF
  have hfun : ∀ v, gaussian e A s v =
      (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * F (B.mulVecLin (e.equivFun v)) := by
    intro v
    have hq : Matrix.toBilin e A v v = (B *ᵥ e.equivFun v) ⬝ᵥ (B *ᵥ e.equivFun v) := by
      rw [toBilin_self_eq_dotProduct, ← hBB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hBt]
    simp only [gaussian, hF, Matrix.mulVecLin_apply, hq]
  have hF2 : ∫ y, F y = (4 * Real.pi * s) ^ ((n : ℝ) / 2) := integral_exp_neg_dotProduct_self n hs
  have hF3 : ∫ y, F (B.mulVecLin y) = (√A.det)⁻¹ * (4 * Real.pi * s) ^ ((n : ℝ) / 2) := by
    have hm : Measure.map B.mulVecLin volume = ENNReal.ofReal |B.det⁻¹| • volume :=
      Real.map_matrix_volume_pi_eq_smul_volume_pi hB0
    have hc : Continuous B.mulVecLin := LinearMap.continuous_of_finiteDimensional _
    have hFc : Continuous F := by simp only [hF, dotProduct]; fun_prop
    rw [← integral_map hc.aemeasurable hFc.aestronglyMeasurable, hm, integral_smul_measure, hF2,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hBdet, abs_of_pos (inv_pos.2 hdet)]
  have hint : ∫ v, gaussian e A s v ∂e.addHaar = (√A.det)⁻¹ := by
    have hemb : MeasurableEmbedding e.equivFun :=
      e.equivFun.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    simp_rw [hfun]
    rw [integral_const_mul, ← hemb.integral_map (fun y ↦ F (B.mulVecLin y)), map_equivFun_addHaar,
      hF3,
      mul_left_comm, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero,
      mul_one]
  exact ⟨Integrable.of_integral_ne_zero (by rw [hint]; exact (inv_pos.2 hdet).ne'), hint⟩

/-- The square of a Gaussian function is a Gaussian function at the time `s / 2`. -/
theorem gaussian_sq (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    gaussian e A s v ^ 2 = (8 * Real.pi * s) ^ (-(n : ℝ) / 2) * gaussian e A (s / 2) v := by
  have h1 : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (4 * Real.pi * s) ^ (-(n : ℝ) / 2) =
      (8 * Real.pi * s) ^ (-(n : ℝ) / 2) * (4 * Real.pi * (s / 2)) ^ (-(n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have h2 : Real.exp (-Matrix.toBilin e A v v / (4 * s)) *
      Real.exp (-Matrix.toBilin e A v v / (4 * s)) =
      Real.exp (-Matrix.toBilin e A v v / (4 * (s / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold gaussian
  rw [sq, mul_mul_mul_comm, h1, h2, mul_assoc]

/-- The time derivative of the Gaussian function. -/
noncomputable def gaussianDeriv (e : Basis (Fin n) ℝ E) (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (v : E) : ℝ :=
  (Matrix.toBilin e A v v / (4 * s ^ 2) - n / (2 * s)) * gaussian e A s v

/-- The derivative of the Gaussian function in the time variable. -/
theorem hasDerivAt_gaussian (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    HasDerivAt (fun s ↦ gaussian e A s v) (gaussianDeriv e A s v) s := by
  have h4 : (4 * Real.pi * s) ≠ 0 := by positivity
  have h1 := ((hasDerivAt_id s).const_mul (4 * Real.pi)).rpow_const (p := -(n : ℝ) / 2)
    (Or.inl h4)
  have h2 := ((hasDerivAt_const s (-Matrix.toBilin e A v v)).div ((hasDerivAt_id s).const_mul 4)
    (mul_ne_zero four_ne_zero hs.ne')).exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [gaussianDeriv, gaussian, id, Pi.div_apply]
  rw [Real.rpow_sub_one h4]
  field_simp [Real.pi_ne_zero, hs.ne']
  ring

/-- A Gaussian function is smooth in the space variable. -/
theorem contDiff_gaussian [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    ContDiff ℝ ∞ (gaussian e A s) :=
  contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_toBilin_self A).neg.div_const _))

/-- A Gaussian function and its time derivative are continuous in `(s, v)`. -/
lemma continuousOn_gaussian_family [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn (fun q : ℝ × E ↦ gaussian e A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun q : ℝ × E ↦ gaussianDeriv e A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hQc : Continuous (fun v ↦ Matrix.toBilin e A v v) :=
    (contDiff_toBilin_self A).continuous
  have h1 : ContinuousOn (fun q : ℝ × E ↦ gaussian e A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun q hq ↦ Or.inl ?_) ?_
    · have := hq.1.1
      positivity
    · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div
        (hQc.comp continuous_snd).neg.continuousOn (by fun_prop) fun q hq ↦ ?_)
      exact mul_ne_zero four_ne_zero hq.1.1.ne'
  refine ⟨h1, ContinuousOn.mul (ContinuousOn.sub ?_ ?_) h1⟩
  · refine ContinuousOn.div (hQc.comp continuous_snd).continuousOn (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hq.1.1.ne')
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero two_ne_zero hq.1.1.ne'

/-- Uniform Gaussian bounds for `y` in a compact set. -/
theorem exists_gaussian_le [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {G : E → Matrix (Fin n) (Fin n) ℝ}
    (hG : ContinuousOn G K) (hpos : ∀ y ∈ K, (G y).PosDef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 < s → ∀ v : E,
      gaussian e (G y) s v ≤ C * s ^ (-(n : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s) := by
  obtain ⟨c, hc, hQ⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ Matrix.toBilin e (G y) v v := by
    have hcont : ContinuousOn (fun p : E × E ↦ Matrix.toBilin e (G p.1) p.2 p.2)
        (K ×ˢ Metric.sphere (0 : E) 1) := by
      simp only [toBilin_self_eq_sum]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have h1 : ContinuousOn (fun p : E × E ↦ G p.1 i j) (K ×ˢ Metric.sphere (0 : E) 1) :=
        (continuous_id.matrix_elem i j).comp_continuousOn
          (hG.comp continuousOn_fst fun p hp ↦ hp.1)
      exact (h1.mul ((contDiff_repr i).continuous.comp continuous_snd).continuousOn).mul
        ((contDiff_repr j).continuous.comp continuous_snd).continuousOn
    have hpos' : ∀ p ∈ K ×ˢ Metric.sphere (0 : E) 1, 0 < Matrix.toBilin e (G p.1) p.2 p.2 := by
      rintro ⟨y, u⟩ ⟨hy, hu⟩
      have hu0 : e.equivFun u ≠ 0 := by
        rw [Ne, LinearEquiv.map_eq_zero_iff]
        rintro rfl
        simp at hu
      have h := (hpos y hy).dotProduct_mulVec_pos hu0
      rw [star_trivial] at h
      rwa [toBilin_self_eq_dotProduct]
    obtain ⟨c, hc, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hcont hpos'
    refine ⟨c, hc, fun y hy v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hv']
    have h := hmin (y, ‖v‖⁻¹ • v) ⟨hy, hu⟩
    have hs : Matrix.toBilin e (G y) (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) =
        ‖v‖⁻¹ ^ 2 * Matrix.toBilin e (G y) v v := by
      rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    simp only [hs] at h
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    exact h
  refine ⟨c / 4, (4 * Real.pi) ^ (-(n : ℝ) / 2), by positivity, by positivity,
    fun y hy s hs v ↦ ?_⟩
  unfold gaussian
  rw [Real.mul_rpow (by positivity) hs.le]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h := hQ y hy v
  rw [show -(c / 4) * ‖v‖ ^ 2 / s = -(c * ‖v‖ ^ 2) / (4 * s) by ring]
  gcongr

/-- The derivative of a quadratic form. -/
private lemma hasFDerivAt_toBilin_self [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ)
    (w : E) : HasFDerivAt (fun v ↦ Matrix.toBilin e A v v)
      (∑ i, ∑ j, ((A i j * e.repr w i) • LinearMap.toContinuousLinearMap (e.coord j) +
        e.repr w j • A i j • LinearMap.toContinuousLinearMap (e.coord i))) w := by
  have h : ∀ i, HasFDerivAt (fun v : E ↦ e.repr v i)
      (LinearMap.toContinuousLinearMap (e.coord i)) w :=
    fun i ↦ (LinearMap.toContinuousLinearMap (e.coord i)).hasFDerivAt
  simp only [toBilin_self_eq_sum]
  exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    ((h i).const_mul (A i j)).mul (h j)

/-- The first derivatives of a Gaussian function, for a symmetric matrix. -/
theorem fderiv_gaussian [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (s : ℝ) (w : E) (m : Fin n) :
    fderiv ℝ (gaussian e A s) w (e m) =
      -((A *ᵥ e.equivFun w) m / (2 * s)) * gaussian e A s w := by
  have h : HasFDerivAt (gaussian e A s) _ w :=
    ((hasFDerivAt_toBilin_self (e := e) A w).neg.mul_const (4 * s)⁻¹).exp.const_mul
      ((4 * Real.pi * s) ^ (-(n : ℝ) / 2))
  have hQ : (∑ i, ∑ j, ((A i j * e.repr w i) • LinearMap.toContinuousLinearMap (e.coord j) +
      e.repr w j • A i j • LinearMap.toContinuousLinearMap (e.coord i))) (e m) =
      2 * (A *ᵥ e.equivFun w) m := by
    simp only [_root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if m = i then e.repr w j * A i j else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct,
      Basis.equivFun_apply, two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hA i m]
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h.fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, hQ, smul_eq_mul,
    gaussian, Pi.neg_apply, neg_mul, ← div_eq_mul_inv]
  ring

/-- The second derivatives of a Gaussian function, for a symmetric matrix. -/
theorem fderiv_fderiv_gaussian [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (s : ℝ) (v : E) (i j : Fin n) :
    fderiv ℝ (fun w ↦ fderiv ℝ (gaussian e A s) w (e j)) v (e i) =
      ((A *ᵥ e.equivFun v) i / (2 * s) * ((A *ᵥ e.equivFun v) j / (2 * s)) - A i j / (2 * s)) *
        gaussian e A s v := by
  set l : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.proj j ∘ₗ A.mulVecLin ∘ₗ e.equivFun.toLinearMap)
  have h1 : (fun w ↦ fderiv ℝ (gaussian e A s) w (e j)) =
      fun w ↦ -(l w * (2 * s)⁻¹) * gaussian e A s w := by
    funext w
    rw [fderiv_gaussian hA, div_eq_mul_inv]
    rfl
  have h2 : HasFDerivAt (fun w ↦ -(l w * (2 * s)⁻¹) * gaussian e A s w) _ v :=
    (l.hasFDerivAt.mul_const (2 * s)⁻¹).neg.mul
      (((contDiff_gaussian (e := e) A s).differentiable (by simp)) v).hasFDerivAt
  have h3 : l (e i) = A i j := by
    have : e.equivFun (e i) = Pi.single i 1 := by
      ext k
      simp [Pi.single_apply, eq_comm]
    -- unfold `l`: it is the `j`-th coordinate of `A *ᵥ e.equivFun v`
    change (A *ᵥ e.equivFun (e i)) j = A i j
    rw [this, Matrix.mulVec_single_one]
    exact hA j i
  have h4 : l v = (A *ᵥ e.equivFun v) j := rfl
  rw [h1, h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    _root_.neg_apply, smul_eq_mul, Pi.neg_apply, fderiv_gaussian hA, h3, h4]
  ring

end AnalysisToolkit.Spectral.HeatParametrix
