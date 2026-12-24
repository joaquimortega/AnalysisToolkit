/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Determinantal.LinearStatistic

/-!
# Chernoff's bound for the number of points of a determinantal process in a set

The number `N(A)` of points of the process of a projection kernel of finite trace in `A` is
distributed as a sum of independent Bernoulli variables whose parameters are the eigenvalues of the
matrix `G = (∫_A φᵢ conj φⱼ)`. With `V = Var N(A)`, this gives a tail bound which is sub-Gaussian
for deviations `u ≤ 2 V` and exponential for larger ones. The proof does not
construct the Bernoulli variables: it computes `𝔼 e^{t N(A)} = det (1 + (e^t - 1) G)` and factors
the determinant over the eigenvalues.

## Main results

* `mgf_countIn_dppMeasure_le`: `𝔼 e^{t N(A)} ≤ e^{t 𝔼 N(A) + t² Var N(A)}` for `|t| ≤ 1`.
* `measure_le_abs_countIn_sub_le`:
  `ℙ(u ≤ |N(A) - 𝔼 N(A)|) ≤ 2 e^{-t u + t² Var N(A)}` for `0 ≤ t ≤ 1`.
* `measure_le_abs_countIn_sub_le_min`:
  `ℙ(u ≤ |N(A) - 𝔼 N(A)|) ≤ 2 e^{-min (u² / (4 Var N(A))) (u / 2)}` for `u > 0`.

**Provenance.** `HarmonicEnsemble/Dpp/Chernoff.lean` of MR3550366 (same author, Apache-2.0), on a
general measure space.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti
open scoped ENNReal ComplexOrder

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {K : X → X → ℂ}

/-- `log 𝔼 e^{t (B - p)} ≤ t² p (1 - p)` for a Bernoulli variable `B` of parameter `p`. -/
private theorem bernoulli_mgf_le {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    1 + (Real.exp t - 1) * p ≤ Real.exp (t * p + t ^ 2 * (p * (1 - p))) := by
  have key {y : ℝ} (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hy)).2
    linarith
  have hb {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : |t * c| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul ht hc1 hc zero_le_one).trans_eq (one_mul 1)
  have h0 := key (y := -(t * p)) (by rw [abs_neg]; exact hb hp hp1)
  have h1 := key (hb (sub_nonneg.2 hp1) (sub_le_self 1 hp))
  have h : (1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p)) ≤
      Real.exp (t ^ 2 * (p * (1 - p))) :=
    calc _ ≤ (1 - p) * (1 + -(t * p) + (-(t * p)) ^ 2) +
          p * (1 + t * (1 - p) + (t * (1 - p)) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hp1))
            (mul_le_mul_of_nonneg_left h1 hp)
      _ = t ^ 2 * (p * (1 - p)) + 1 := by ring
      _ ≤ _ := Real.add_one_le_exp _
  have e : Real.exp (t * (1 - p)) = Real.exp t * Real.exp (-(t * p)) := by
    rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp (t * p) * Real.exp (-(t * p)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 1 + (Real.exp t - 1) * p
      = Real.exp (t * p) * ((1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p))) := by
        rw [e]
        linear_combination (-(1 - p + p * Real.exp t)) * e1
    _ ≤ Real.exp (t * p) * Real.exp (t ^ 2 * (p * (1 - p))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- The matrix `(∫_A φᵢ conj φⱼ)`. -/
private noncomputable def gramOn (μ : Measure X) (φ : Fin n → X → ℂ) (A : Set X) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ∫ x in A, φ i x * star (φ j x) ∂μ

/-- The matrix `(∫_A φᵢ conj φⱼ)` is positive semidefinite, being a Gram matrix. -/
private theorem posSemidef_gramOn {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) (A : Set X) :
    (gramOn μ φ A).PosSemidef := by
  have hs (i : Fin n) : MemLp (star (φ i)) 2 (μ.restrict A) := (hφ i).star.restrict A
  have h : gramOn μ φ A = Matrix.gram ℂ fun i ↦ (hs i).toLp _ := by
    ext i j
    rw [Matrix.gram_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hs i).coeFn_toLp, (hs j).coeFn_toLp] with x hi hj
    rw [hi, hj, RCLike.inner_apply, Pi.star_apply, Pi.star_apply, ← RCLike.star_def, star_star,
      mul_comm]
  rw [h]
  exact Matrix.posSemidef_gram ℂ _

/-- The eigenvalues of a Hermitian matrix `0 ≤ G ≤ 1` are in `[0, 1]`. -/
private theorem eigenvalues_mem_Icc {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef)
    (hG1 : (1 - G).PosSemidef) (i : Fin n) : hG.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨hG.eigenvalues_nonneg i, ?_⟩
  set v : Fin n → ℂ := ⇑(hG.isHermitian.eigenvectorBasis i) with hv
  have hvv : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hG.isHermitian.eigenvectorBasis.orthonormal.1 i]
    simp
  have h := hG1.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, hG.isHermitian.mulVec_eigenvectorBasis i,
    ← hv, dotProduct_sub, dotProduct_smul, hvv] at h
  simpa using h

/-- Determinant of `1 + c G` for a Hermitian matrix `G` in terms of its eigenvalues. -/
private theorem det_one_add_smul_eq_prod {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (c : ℂ) : (1 + c • G).det = ∏ i, (1 + c * hG.eigenvalues i) := by
  set U := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hG.eigenvectorUnitary with hU
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  have h : 1 + c • G = U (1 + c • D) := by
    rw [map_add, map_one, map_smul, ← hG.spectral_theorem]
  have hdet (M : Matrix (Fin n) (Fin n) ℂ) : (U M).det = M.det := by
    rw [hU, Unitary.conjStarAlgAut_apply, Matrix.det_mul_right_comm,
      Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.property, one_mul]
  have hD : 1 + c • D = Matrix.diagonal fun i ↦ 1 + c * hG.eigenvalues i := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    rfl
  rw [h, hdet, hD, Matrix.det_diagonal]

/-- The trace of `G²` is the sum of the squares of the eigenvalues of `G`. -/
private theorem trace_mul_self_eq_sum {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) :
    (G * G).trace = ∑ i, (hG.eigenvalues i : ℂ) ^ 2 := by
  set U := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hG.eigenvectorUnitary with hU
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  have h : G * G = U (D * D) := by rw [map_mul, ← hG.spectral_theorem]
  have htr (M : Matrix (Fin n) (Fin n) ℂ) : (U M).trace = M.trace := by
    rw [hU, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hG.eigenvectorUnitary.property, one_mul]
  rw [h, htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [sq]

/-- `tr G² = ∫_A ∫_A |K(x, y)|²`. -/
private theorem trace_mul_self_gramOn {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ)
    {A : Set X} :
    (gramOn μ φ A * gramOn μ φ A).trace =
      ((∫ x in A, ∫ y in A, ‖finiteRankKernel φ x y‖ ^ 2 ∂μ ∂μ : ℝ) : ℂ) := by
  set ν := μ.restrict A
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * star (φ j x)) ν :=
    ((hφ i).integrable_mul (hφ j).star).restrict
  have hpt (x y : X) : ((‖finiteRankKernel φ x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (φ i x * star (φ j x)) * (φ j y * star (φ i y)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', finiteRankKernel_def, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, RCLike.star_def, Complex.conj_conj]
    ring
  have hinner (x : X) : ((∫ y, ‖finiteRankKernel φ x y‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ i, ∑ j, (φ i x * star (φ j x)) * gramOn μ φ A j i := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint j i).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint j i).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [← integral_complex_ofReal]
  simp_rw [hinner]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    integral_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm

variable [SigmaFinite μ]

/-- The mean and the variance of `N(A)` are `tr G` and `tr G - tr G²`. -/
private theorem integral_countIn_eq_trace {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {A : Set X} (hA : MeasurableSet A) :
    ((∫ x, countIn A x ∂determinantalEnsemble μ φ : ℝ) : ℂ) = (gramOn μ φ A).trace ∧
      ((variance (countIn A) (determinantalEnsemble μ φ) : ℝ) : ℂ) =
        (gramOn μ φ A).trace - (gramOn μ φ A * gramOn μ φ A).trace := by
  set χ : X → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hχ
  set K := finiteRankKernel φ with hKdef
  have hχm : Measurable χ := measurable_const.indicator hA
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * star (φ j x)) μ :=
    (hφ i).integrable_mul (hφ j).star
  have hKd : Integrable (fun x ↦ RCLike.re (K x x)) μ := (integrable_finiteRankKernel_self hφ).re
  have h1 : Integrable (fun x ↦ RCLike.re (K x x) • χ x) μ := by
    refine hKd.mul_bdd (c := 1) hχm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have h2 : Integrable (fun x ↦ RCLike.re (K x x) * χ x ^ 2) μ := by
    refine hKd.mul_bdd (c := 1) (hχm.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have htr : ((∫ x in A, RCLike.re (K x x) ∂μ : ℝ) : ℂ) = (gramOn μ φ A).trace := by
    have him (x : X) : ((RCLike.re (K x x) : ℝ) : ℂ) = ∑ i, φ i x * star (φ i x) := by
      rw [hKdef, finiteRankKernel_def]
      refine Complex.conj_eq_iff_re.1 ?_
      simp [mul_comm]
    rw [← integral_complex_ofReal]
    simp_rw [him]
    rw [integral_finsetSum _ fun i _ ↦ (hint i i).restrict]
    rfl
  have hmean : ∫ x, RCLike.re (K x x) • χ x ∂μ = ∫ x in A, RCLike.re (K x x) ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have hsq : ∫ x, RCLike.re (K x x) * χ x ^ 2 ∂μ = ∫ x in A, RCLike.re (K x x) ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have hoff : ∫ x, ∫ y, χ x * χ y * ‖K x y‖ ^ 2 ∂μ ∂μ =
      ∫ x in A, ∫ y in A, ‖K x y‖ ^ 2 ∂μ ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      rw [← integral_indicator hA]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ A <;> simp [hχ, hx, hy]
    · simp [hχ, hx]
  refine ⟨?_, ?_⟩
  · rw [show countIn A = fun x : Fin n → X ↦ ∑ i, χ (x i) from rfl,
      integral_sum_apply_determinantalEnsemble hφ ho h1, hmean, htr]
  · rw [show countIn A = fun x : Fin n → X ↦ ∑ i, χ (x i) from rfl,
      variance_sum_apply_determinantalEnsemble hφ ho hχm.aestronglyMeasurable h2, hsq, hoff,
      Complex.ofReal_sub, htr, trace_mul_self_gramOn hφ]

/-- The generating function `𝔼 e^{t N(A)} = det (1 + (e^t - 1) G)`. -/
private theorem mgf_countIn_eq_det {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {A : Set X} (hA : MeasurableSet A) (t : ℝ) :
    ((mgf (countIn A) (determinantalEnsemble μ φ) t : ℝ) : ℂ) =
      (1 + ((Real.exp t - 1 : ℝ) : ℂ) • gramOn μ φ A).det := by
  set c : ℂ := ((Real.exp t - 1 : ℝ) : ℂ)
  set g : X → ℂ := A.indicator fun _ ↦ c with hg
  have hgi (i j : Fin n) :
      (fun x ↦ φ i x * (g x * star (φ j x))) =
        A.indicator fun x ↦ c * (φ i x * star (φ j x)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hg, hx, mul_left_comm]
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * (g x * star (φ j x))) μ := by
    rw [hgi]
    exact (((hφ i).integrable_mul (hφ j).star).const_mul c).indicator hA
  have hpt (x : Fin n → X) :
      ((Real.exp (t * countIn A x) : ℝ) : ℂ) = ∏ j, (1 + g (x j)) := by
    rw [show countIn A x = ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i) from rfl, Finset.mul_sum,
      Real.exp_sum, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hx : x j ∈ A <;> simp [hg, c, hx]
  rw [mgf, ← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_prod_one_add_determinantalEnsemble hφ ho hint]
  congr 2
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, gramOn, smul_eq_mul, hgi]
  rw [integral_indicator hA, integral_const_mul]

/-- The sub-Gaussian bound for the determinantal ensemble of an orthonormal family. -/
private theorem mgf_countIn_ensemble_le {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {A : Set X} (hA : MeasurableSet A) {t : ℝ} (ht : |t| ≤ 1) :
    mgf (countIn A) (determinantalEnsemble μ φ) t ≤
      Real.exp (t * ∫ x, countIn A x ∂determinantalEnsemble μ φ +
        t ^ 2 * variance (countIn A) (determinantalEnsemble μ φ)) := by
  have hG := posSemidef_gramOn hφ A
  have hG1 : (1 - gramOn μ φ A).PosSemidef := by
    have h : 1 - gramOn μ φ A = gramOn μ φ Aᶜ := by
      ext i j
      rw [Matrix.sub_apply, Matrix.one_apply, ← ho i j, sub_eq_iff_eq_add']
      exact (integral_add_compl hA ((hφ i).integrable_mul (hφ j).star)).symm
    rw [h]
    exact posSemidef_gramOn hφ _
  set p := hG.isHermitian.eigenvalues
  have hp (i : Fin n) : p i ∈ Icc (0 : ℝ) 1 := eigenvalues_mem_Icc hG hG1 i
  obtain ⟨hm, hv⟩ := integral_countIn_eq_trace hφ ho hA
  have htr : (gramOn μ φ A).trace = ∑ i, (p i : ℂ) := hG.isHermitian.trace_eq_sum_eigenvalues
  have hm' : ∫ x, countIn A x ∂determinantalEnsemble μ φ = ∑ i, p i := by
    rw [← Complex.ofReal_inj, hm, htr, Complex.ofReal_sum]
  have hv' : variance (countIn A) (determinantalEnsemble μ φ) = ∑ i, p i * (1 - p i) := by
    rw [← Complex.ofReal_inj, hv, htr, trace_mul_self_eq_sum hG.isHermitian,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [p]
    push_cast
    ring
  have hmgf : mgf (countIn A) (determinantalEnsemble μ φ) t =
      ∏ i, (1 + (Real.exp t - 1) * p i) := by
    rw [← Complex.ofReal_inj, mgf_countIn_eq_det hφ ho hA,
      det_one_add_smul_eq_prod hG.isHermitian, Complex.ofReal_prod]
    simp [p]
  rw [hmgf, hm', hv', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦
    bernoulli_mgf_le (hp i).1 (hp i).2 ht
  have h1 : 1 + (Real.exp t - 1) * p i = (1 - p i) + p i * Real.exp t := by ring
  rw [h1]
  exact add_nonneg (sub_nonneg.2 (hp i).2) (mul_nonneg (hp i).1 (Real.exp_pos t).le)

/-- The exponential moments of the number of points in a set are bounded by those of a Gaussian
variable with the same mean and twice the variance:
`𝔼 e^{t N(A)} ≤ e^{t 𝔼 N(A) + t² Var N(A)}` for `|t| ≤ 1`. -/
theorem mgf_countIn_dppMeasure_le (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A : Set X} (hA : MeasurableSet A) {t : ℝ} (ht : |t| ≤ 1) :
    mgf (countIn A) (dppMeasure μ K n) t ≤
      Real.exp (t * ∫ x, countIn A x ∂dppMeasure μ K n +
        t ^ 2 * variance (countIn A) (dppMeasure μ K n)) := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact mgf_countIn_ensemble_le hφ ho hA ht

/-- Chernoff's method: a sub-Gaussian bound of the moment generating function at `±t` gives a
two-sided tail bound. -/
private theorem measureReal_le_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {Y : Ω → ℝ} {m V t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Y ω)) ν)
    (hp : mgf Y ν t ≤ Real.exp (t * m + t ^ 2 * V))
    (hn : mgf Y ν (-t) ≤ Real.exp (-t * m + (-t) ^ 2 * V)) (u : ℝ) :
    ν.real {ω | u ≤ |Y ω - m|} ≤ 2 * Real.exp (-(t * u) + t ^ 2 * V) := by
  have h1 : ν.real {ω | m + u ≤ Y ω} ≤ Real.exp (-(t * u) + t ^ 2 * V) := by
    refine (measure_ge_le_exp_mul_mgf _ ht (hint t)).trans ?_
    refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have h2 : ν.real {ω | Y ω ≤ m - u} ≤ Real.exp (-(t * u) + t ^ 2 * V) := by
    refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.2 ht) (hint (-t))).trans ?_
    refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have hsub : {ω | u ≤ |Y ω - m|} ⊆ {ω | m + u ≤ Y ω} ∪ {ω | Y ω ≤ m - u} := by
    intro ω (hω : u ≤ |Y ω - m|)
    rcases le_abs.1 hω with h | h
    · exact Or.inl (show m + u ≤ Y ω by linarith)
    · exact Or.inr (show Y ω ≤ m - u by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- Chernoff's bound for the number of points in a set:
`ℙ(u ≤ |N(A) - 𝔼 N(A)|) ≤ 2 e^{-t u + t² Var N(A)}` for `0 ≤ t ≤ 1`. -/
theorem measure_le_abs_countIn_sub_le (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A : Set X} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    dppMeasure μ K n {x | u ≤ |countIn A x - ∫ y, countIn A y ∂dppMeasure μ K n|} ≤
      ENNReal.ofReal
        (2 * Real.exp (-(t * u) + t ^ 2 * variance (countIn A) (dppMeasure μ K n))) := by
  have := isProbabilityMeasure_dppMeasure hK hn
  have hint (s : ℝ) : Integrable (fun x : Fin n → X ↦ Real.exp (s * countIn A x))
      (dppMeasure μ K n) := by
    refine Integrable.of_bound ((measurable_countIn hA).const_mul s).exp.aestronglyMeasurable
      (Real.exp (|s| * n)) (.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ countIn A x := by
      change 0 ≤ ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i)
      exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1 : countIn A x ≤ n := by
      change ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ n
      refine (Finset.sum_le_sum fun i _ ↦
        indicator_le_self' (s := A) (f := fun _ : X ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) (x i)).trans_eq ?_
      simp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg s))
  have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (measureReal_le_abs_sub_le ht hint
    (mgf_countIn_dppMeasure_le hK hn hA habs)
    (mgf_countIn_dppMeasure_le hK hn hA (by rwa [abs_neg])) u)

/-- Bernstein-type tail bound for the number of points in a set: for `u > 0` and `V = Var N(A)`,
`ℙ(u ≤ |N(A) - 𝔼 N(A)|) ≤ 2 e^{-min (u² / (4 V)) (u / 2)}`. If `V = 0` then `u² / (4 V)` is `0`
in Lean, and the statement is only the trivial bound `2`. -/
theorem measure_le_abs_countIn_sub_le_min (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A : Set X} (hA : MeasurableSet A) {u : ℝ} (hu : 0 < u) :
    dppMeasure μ K n {x | u ≤ |countIn A x - ∫ y, countIn A y ∂dppMeasure μ K n|} ≤
      ENNReal.ofReal (2 * Real.exp (-min (u ^ 2 / (4 * variance (countIn A) (dppMeasure μ K n)))
        (u / 2))) := by
  set V := variance (countIn A) (dppMeasure μ K n) with hV
  rcases le_total u (2 * V) with h | h
  · have hVp : 0 < V := by linarith
    refine (measure_le_abs_countIn_sub_le hK hn hA (t := u / (2 * V)) (by positivity)
      ((div_le_one (by positivity)).2 h) u).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    rw [← hV]
    have : -(u / (2 * V) * u) + (u / (2 * V)) ^ 2 * V = -(u ^ 2 / (4 * V)) := by
      field_simp
      ring
    rw [this]
    exact neg_le_neg (min_le_left _ _)
  · refine (measure_le_abs_countIn_sub_le hK hn hA (t := 1) zero_le_one le_rfl u).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    rw [← hV]
    have := min_le_right (u ^ 2 / (4 * V)) (u / 2)
    linarith

end AnalysisToolkit
