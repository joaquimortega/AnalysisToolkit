/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Defs
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# The complex Hessian

* The complex Hessian is the matrix of Tau Ceti's Levi form `TauCeti.leviForm` in the standard
  basis (`complexHessian_apply_leviForm`); sum, scalar multiple, germ invariance and positivity
  follow from it.
* A smooth function with the sub-mean value property is plurisubharmonic (`IsSubmean.isSmoothPsh`):
  the circle means `r ↦ ∫ u (z + r e^{iθ} w) dθ` have a minimum at `r = 0`, so their second
  derivative there, which is `4π` times the Levi form of `u` at `w`, is nonnegative.
* The model weight `logWeight z = log (1 + ‖z‖²)` is smooth plurisubharmonic, its Hessian is
  positive definite uniformly on bounded sets, and its Monge–Ampère density has integral `1`.
* The regularized maximum of two smooth plurisubharmonic functions is plurisubharmonic; the
  statement on the Hessian is local (`posSemidef_complexHessian_regularizedMax`).
* Translates of smooth plurisubharmonic functions are smooth plurisubharmonic.

**Provenance.** `Pluripotential/Hessian.lean` of MR4348905 (same author, Apache-2.0).
`continuous_maDensity` is for smooth functions (there `IsSmoothPsh.continuous_maDensity`);
`maDensity_logWeight` and `maDensity_congr` were private; `maDensity_add_const`,
`maDensity_const_mul`, `IsSmoothPsh.add` and `isSmoothPsh_const` are new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder ComplexConjugate

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- `complexHessian` is the conjugate of the Levi form of Tau Ceti on the basis vectors. -/
private theorem complexHessian_apply_conj (u : Cn n → ℝ) (z : Cn n) (i j : Fin n) :
    complexHessian u z i j = conj (TauCeti.leviForm u z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) := by
  apply Complex.ext
  · simp [complexHessian]
  · simp only [complexHessian, Complex.conj_im, TauCeti.im_leviForm_apply,
      Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.sub_im, Complex.I_im, Complex.sub_re, Complex.ofReal_re]
    ring

/-- The entries of the complex Hessian of a `C²` function are those of Tau Ceti's Levi form:
`∂²u/∂zᵢ∂z̄ⱼ = L(eⱼ, eᵢ)`. -/
theorem complexHessian_apply_leviForm {u : Cn n → ℝ} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u z) (i j : Fin n) :
    complexHessian u z i j = TauCeti.leviForm u z (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1) := by
  rw [complexHessian_apply_conj]
  exact (LinearMap.isSymm_def.1 (TauCeti.isSymm_leviForm hu)) _ _

/-- The Hermitian form of the complex Hessian of a `C²` function is the diagonal of Tau Ceti's Levi
form: `∑ vᵢ v̄ⱼ ∂²u/∂zᵢ∂z̄ⱼ = L_u(v, v)`. -/
theorem sum_mul_complexHessian_eq_leviForm {u : Cn n → ℝ} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u z) (v : Cn n) :
    ∑ i, ∑ j, v i * conj (v j) * complexHessian u z i j = TauCeti.leviForm u z v v := by
  have hv : ∑ i, v i • EuclideanSpace.single i (1 : ℂ) = v := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v
  conv_rhs => rw [← hv]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, complexHessian_apply_leviForm hu]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The quadratic form `x* H x` of the complex Hessian `H` is the Levi form on the conjugate
vector of `x`. -/
private theorem dotProduct_complexHessian_mulVec {u : Cn n → ℝ} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u z) (x : Fin n → ℂ) :
    star x ⬝ᵥ (complexHessian u z).mulVec x =
      TauCeti.leviForm u z (WithLp.toLp 2 (star x)) (WithLp.toLp 2 (star x)) := by
  rw [← sum_mul_complexHessian_eq_leviForm hu]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def, Complex.conj_conj]
  ring

/-- The Levi form: `∑ vᵢ v̄ⱼ ∂²u/∂zᵢ∂z̄ⱼ = ¼ (D²u(v, v) + D²u(iv, iv))`. -/
theorem sum_mul_complexHessian {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (v : Cn n) :
    ∑ i, ∑ j, v i * starRingEnd ℂ (v j) * complexHessian u z i j =
      (((fderiv ℝ (fderiv ℝ u) z v v +
        fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 4 : ℝ) : ℂ) := by
  rw [sum_mul_complexHessian_eq_leviForm hu, TauCeti.leviForm_apply_self hu]
  simp

/-- The complex Hessian of a `C²` function is Hermitian. -/
theorem isHermitian_complexHessian {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) :
    (complexHessian u z).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  rw [complexHessian_apply_leviForm hu j i, complexHessian_apply_conj u z i j]
  rfl

/-- The complex Hessian is positive semidefinite if and only if
`D²u(v, v) + D²u(iv, iv) ≥ 0` for every `v`. -/
theorem posSemidef_complexHessian_iff {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) :
    (complexHessian u z).PosSemidef ↔ ∀ v : Cn n, 0 ≤ fderiv ℝ (fderiv ℝ u) z v v +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v) := by
  have key : ∀ x : Fin n → ℂ, star x ⬝ᵥ (complexHessian u z).mulVec x =
      (((fderiv ℝ (fderiv ℝ u) z (WithLp.toLp 2 (star x)) (WithLp.toLp 2 (star x)) +
        fderiv ℝ (fderiv ℝ u) z (Complex.I • WithLp.toLp 2 (star x))
          (Complex.I • WithLp.toLp 2 (star x))) / 4 : ℝ) : ℂ) := fun x ↦ by
    rw [dotProduct_complexHessian_mulVec hu, ← sum_mul_complexHessian_eq_leviForm hu,
      sum_mul_complexHessian hu]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨isHermitian_complexHessian hu, fun x ↦ ?_⟩⟩
  · have h1 := h.2 (star v.ofLp)
    rw [key, star_star, WithLp.toLp_ofLp, Complex.zero_le_real] at h1
    linarith
  · rw [key, Complex.zero_le_real]
    exact div_nonneg (h _) (by norm_num)

/-- If the complex Hessian of a `C²` function `u` at `z` is at least `c` times the identity, then
the Levi form of `u` at `z` satisfies `c ‖v‖² ≤ L_u(v, v)`. This is the hypothesis on the weight in
Hörmander's theorem
(`AnalysisToolkit.exists_contDiff_conjWirtingerDeriv_eq_of_const_le_leviForm`). -/
theorem mul_sq_norm_le_re_leviForm_of_posSemidef {u : Cn n → ℝ} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u z) {c : ℝ}
    (h : (complexHessian u z - (c : ℂ) • 1).PosSemidef) (v : Cn n) :
    c * ‖v‖ ^ 2 ≤ (TauCeti.leviForm u z v v).re := by
  have h1 := h.dotProduct_mulVec_nonneg (star v.ofLp)
  have h2 : v.ofLp ⬝ᵥ star v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Complex.mul_conj' _
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_complexHessian_mulVec hu, star_star, WithLp.toLp_ofLp, h2, smul_eq_mul] at h1
  have h3 := (Complex.le_def.1 h1).1
  rw [Complex.zero_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  linarith

/-- The complex Hessian of a sum of `C²` functions is the sum of the complex Hessians. -/
theorem complexHessian_add {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) :
    complexHessian (fun w ↦ u w + v w) z = complexHessian u z + complexHessian v z := by
  ext i j
  have h : (fun w ↦ u w + v w) = u + v := rfl
  simp only [Matrix.add_apply, complexHessian_apply_conj, h, TauCeti.leviForm_add hu hv,
    LinearMap.add_apply, map_add]

/-- The complex Hessian commutes with real scalar factors. -/
theorem complexHessian_const_mul (a : ℝ) {u : Cn n → ℝ} {z : Cn n} :
    complexHessian (fun w ↦ a * u w) z = (a : ℂ) • complexHessian u z := by
  ext i j
  have h : (fun w ↦ a * u w) = a • u := rfl
  simp only [Matrix.smul_apply, complexHessian_apply_conj, h, TauCeti.leviForm_smul]
  simp

/-- Adding a constant does not change the complex Hessian. -/
theorem complexHessian_add_const (u : Cn n → ℝ) (a : ℝ) (z : Cn n) :
    complexHessian (fun w ↦ u w + a) z = complexHessian u z := by
  have h : fderiv ℝ (fun w ↦ u w + a) = fderiv ℝ u := funext fun _ ↦ fderiv_add_const a
  ext i j
  simp only [complexHessian, h]

/-- The complex Hessian at a point depends only on the germ of the function there. -/
theorem complexHessian_congr {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) :
    complexHessian u z = complexHessian v z := by
  ext i j
  simp only [complexHessian_apply_conj, TauCeti.leviForm_congr_of_eventuallyEq h]

/-- The entries of the complex Hessian of a smooth function are smooth. -/
theorem contDiff_complexHessian_apply {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    ContDiff ℝ ∞ fun z ↦ complexHessian u z i j := by
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := ∞) le_rfl).fderiv_right le_rfl
  have h : ∀ v w : Cn n, ContDiff ℝ ∞ fun z ↦ ((fderiv ℝ (fderiv ℝ u) z v w : ℝ) : ℂ) :=
    fun v w ↦ Complex.ofRealCLM.contDiff.comp
      ((h2.clm_apply contDiff_const).clm_apply contDiff_const)
  exact (((h _ _).add (h _ _)).add (contDiff_const.mul ((h _ _).sub (h _ _)))).div_const 4

/-- The determinant of the complex Hessian of a smooth function is smooth. -/
theorem contDiff_det_complexHessian {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun z ↦ (complexHessian u z).det := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ ↦
    (contDiff_prod fun i _ ↦ contDiff_complexHessian_apply hu _ _).const_smul _

/-- The complex Hessian vanishes outside the support. -/
theorem complexHessian_eq_zero_of_notMem_tsupport {u : Cn n → ℝ} {z : Cn n} (h : z ∉ tsupport u) :
    complexHessian u z = 0 := by
  rw [complexHessian_congr (notMem_tsupport_iff_eventuallyEq.1 h)]
  ext i j
  simp [complexHessian, show fderiv ℝ (0 : Cn n → ℝ) = 0 from fderiv_zero]

/-- The Monge–Ampère density of a smooth plurisubharmonic function is nonnegative. -/
theorem IsSmoothPsh.maDensity_nonneg {u : Cn n → ℝ} (hu : IsSmoothPsh u) (z : Cn n) :
    0 ≤ maDensity u z := by
  have h := (Complex.le_def.1 (hu.posSemidef z).det_nonneg).1
  exact mul_nonneg (by positivity) (by simpa using h)

/-- The Monge–Ampère density of a smooth function is continuous. -/
theorem continuous_maDensity {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (maDensity u) :=
  continuous_const.mul (Complex.continuous_re.comp (contDiff_det_complexHessian hu).continuous)

/-- The Monge–Ampère density at a point depends only on the germ of the function there. -/
theorem maDensity_congr {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) :
    maDensity u z = maDensity v z := by
  rw [maDensity, maDensity, complexHessian_congr h]

/-- Adding a constant does not change the Monge–Ampère density. -/
theorem maDensity_add_const (u : Cn n → ℝ) (a : ℝ) (z : Cn n) :
    maDensity (fun w ↦ u w + a) z = maDensity u z := by
  rw [maDensity, maDensity, complexHessian_add_const]

/-- The Monge–Ampère density is homogeneous of degree `n`: that of `a u` is `aⁿ` times that
of `u`. -/
theorem maDensity_const_mul (a : ℝ) (u : Cn n → ℝ) (z : Cn n) :
    maDensity (fun w ↦ a * u w) z = a ^ n * maDensity u z := by
  rw [maDensity, complexHessian_const_mul, Matrix.det_smul, Fintype.card_fin,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, maDensity]
  ring

/-- The constants are smooth plurisubharmonic. -/
theorem isSmoothPsh_const (a : ℝ) : IsSmoothPsh fun _ : Cn n ↦ a := by
  refine ⟨contDiff_const, fun z ↦ ?_⟩
  have h : complexHessian (fun _ : Cn n ↦ a) z = 0 := by
    ext i j
    simp [complexHessian]
  rw [h]
  exact Matrix.PosSemidef.zero

/-- Adding a constant preserves smooth plurisubharmonicity. -/
theorem IsSmoothPsh.add_const {u : Cn n → ℝ} (hu : IsSmoothPsh u) (a : ℝ) :
    IsSmoothPsh fun z ↦ u z + a := by
  refine ⟨hu.contDiff.add contDiff_const, fun z ↦ ?_⟩
  rw [complexHessian_add_const]
  exact hu.posSemidef z

/-- The combination `a u + b v`, `a, b ≥ 0`, of smooth plurisubharmonic functions is smooth
plurisubharmonic. -/
theorem IsSmoothPsh.combo {u v : Cn n → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsSmoothPsh fun z ↦ a * u z + b * v z := by
  have hu2 : ContDiff ℝ 2 u := hu.contDiff.of_le (by norm_cast)
  have hv2 : ContDiff ℝ 2 v := hv.contDiff.of_le (by norm_cast)
  refine ⟨(contDiff_const.mul hu.contDiff).add (contDiff_const.mul hv.contDiff), fun z ↦ ?_⟩
  rw [complexHessian_add (contDiff_const.mul hu2).contDiffAt (contDiff_const.mul hv2).contDiffAt,
    complexHessian_const_mul a, complexHessian_const_mul b]
  exact ((hu.posSemidef z).smul (by exact_mod_cast ha : (0 : ℂ) ≤ a)).add
    ((hv.posSemidef z).smul (by exact_mod_cast hb : (0 : ℂ) ≤ b))

/-- The sum of two smooth plurisubharmonic functions is smooth plurisubharmonic. -/
theorem IsSmoothPsh.add {u v : Cn n → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v) :
    IsSmoothPsh fun z ↦ u z + v z := by
  simpa only [one_mul] using hu.combo hv zero_le_one zero_le_one

/-- Differentiation under an interval integral when the integrand and its derivative in the
parameter are jointly continuous. -/
private theorem hasDerivAt_intervalIntegral_of_continuous {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (h : ∀ r θ, HasDerivAt (fun s ↦ F s θ) (F' r θ) r) {a b : ℝ} (r : ℝ) :
    HasDerivAt (fun s ↦ ∫ θ in a..b, F s θ) (∫ θ in a..b, F' r θ) r := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  have hc : ∀ s, Continuous (F s) := fun s ↦ hF.comp (Continuous.prodMk_right s)
  have hc' : Continuous (F' r) := hF'.comp (Continuous.prodMk_right r)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ ↦ C) (ball_mem_nhds r one_pos)
    (Eventually.of_forall fun s ↦ (hc s).aestronglyMeasurable)
    ((hc r).intervalIntegrable _ _) hc'.aestronglyMeasurable
    (Eventually.of_forall fun θ hθ s hs ↦
      hC (s, θ) ⟨ball_subset_closedBall hs, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ s _ ↦ h s θ)).2

/-- A point of the circle of radius one through `w` in the complex line of `w`. -/
private theorem exp_ofReal_mul_I_smul (θ : ℝ) (w : Cn n) :
    Complex.exp (θ * Complex.I) • w = Real.cos θ • w + Real.sin θ • (Complex.I • w) := by
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_smul, mul_smul,
    Complex.coe_smul]

/-- The integral of a bilinear form `B` over the circle `e^{iθ} w` is
`π (B(w, w) + B(iw, iw))`. -/
private theorem integral_circle_apply_apply (B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (w : Cn n) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        B (Complex.exp (θ * Complex.I) • w) (Complex.exp (θ * Complex.I) • w) =
      Real.pi * (B w w + B (Complex.I • w) (Complex.I • w)) := by
  have h1 : ∀ θ : ℝ, B (Complex.exp (θ * Complex.I) • w) (Complex.exp (θ * Complex.I) • w) =
      Real.cos θ ^ 2 * B w w +
        Real.sin θ * Real.cos θ * (B w (Complex.I • w) + B (Complex.I • w) w) +
        Real.sin θ ^ 2 * B (Complex.I • w) (Complex.I • w) := by
    intro θ
    rw [exp_ofReal_mul_I_smul]
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const, integral_cos_sq, integral_sin_sq,
    integral_sin_mul_cos₁, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  ring

/-- A smooth function with the sub-mean value property is plurisubharmonic. -/
theorem IsSubmean.isSmoothPsh {u : Cn n → ℝ} (h : IsSubmean u) (hu : ContDiff ℝ ∞ u) :
    IsSmoothPsh u := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_cast)
  refine ⟨hu, fun z ↦ (posSemidef_complexHessian_iff hu2.contDiffAt).2 fun w ↦ ?_⟩
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu2.fderiv_right (by norm_num)
  have hD : Continuous (fderiv ℝ u) := hu1.continuous
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hu1.continuous_fderiv one_ne_zero
  set e : ℝ → Cn n := fun θ ↦ Complex.exp (θ * Complex.I) • w with he
  have hec : Continuous e := by fun_prop
  set F0 : ℝ → ℝ → ℝ := fun r θ ↦ u (z + r • e θ)
  set F1 : ℝ → ℝ → ℝ := fun r θ ↦ fderiv ℝ u (z + r • e θ) (e θ)
  set F2 : ℝ → ℝ → ℝ := fun r θ ↦ fderiv ℝ (fderiv ℝ u) (z + r • e θ) (e θ) (e θ)
  have hp : Continuous fun q : ℝ × ℝ ↦ z + q.1 • e q.2 := by fun_prop
  have h0c : Continuous (Function.uncurry F0) := hu.continuous.comp hp
  have h1c : Continuous (Function.uncurry F1) := (hD.comp hp).clm_apply (hec.comp continuous_snd)
  have h2c : Continuous (Function.uncurry F2) :=
    ((hDD.comp hp).clm_apply (hec.comp continuous_snd)).clm_apply (hec.comp continuous_snd)
  have hline : ∀ r θ : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • e θ) (e θ) r := by
    intro r θ
    simpa using ((hasDerivAt_id r).smul_const (e θ)).const_add z
  have d0 : ∀ r θ, HasDerivAt (fun s ↦ F0 s θ) (F1 r θ) r := fun r θ ↦
    ((hu2.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt r (hline r θ)
  have d1 : ∀ r θ, HasDerivAt (fun s ↦ F1 s θ) (F2 r θ) r := by
    intro r θ
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ u (z + s • e θ))
        (fderiv ℝ (fderiv ℝ u) (z + r • e θ) (e θ)) r :=
      ((hu1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r (hline r θ)
    simpa using h1.clm_apply (hasDerivAt_const r (e θ))
  set φ0 : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F0 r θ
  set φ1 : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F1 r θ
  set φ2 : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F2 r θ
  have D0 : ∀ r, HasDerivAt φ0 (φ1 r) r := hasDerivAt_intervalIntegral_of_continuous h0c h1c d0
  have D1 : ∀ r, HasDerivAt φ1 (φ2 r) r := hasDerivAt_intervalIntegral_of_continuous h1c h2c d1
  have hφ20 : φ2 0 = Real.pi * (fderiv ℝ (fderiv ℝ u) z w w +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • w) (Complex.I • w)) := by
    simp only [φ2, F2, zero_smul, add_zero]
    exact integral_circle_apply_apply _ w
  have hmin : ∀ r : ℝ, φ0 0 ≤ φ0 r := by
    intro r
    have h1 : φ0 0 = 2 * Real.pi * u z := by simp [φ0, F0]
    have h2 : φ0 r = ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (z + Complex.exp (θ * Complex.I) • ((r : ℂ) • w)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [F0, he, Complex.coe_smul]
      rw [smul_comm]
    have h3 := mul_le_mul_of_nonneg_left (h z ((r : ℂ) • w)) Real.two_pi_pos.le
    rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne', ← h1, ← h2] at h3
  have h := TauCeti.deriv_deriv_nonneg_of_isLocalMin (D0 0).continuousAt
    (Eventually.of_forall hmin)
  rw [show deriv φ0 = φ1 from funext fun r ↦ (D0 r).deriv, (D1 0).deriv, hφ20] at h
  exact nonneg_of_mul_nonneg_right h Real.pi_pos

/-- The regularized maximum at a point: if `v` and `w` are `C²` at `z` with positive semidefinite
complex Hessians and `θ` is smooth and convex with `0 ≤ θ' ≤ 1`, then the complex Hessian of
`v + θ (w - v)` at `z` is positive semidefinite. -/
theorem posSemidef_complexHessian_regularizedMax {v w : Cn n → ℝ} {z : Cn n}
    (hv : ContDiffAt ℝ 2 v z) (hw : ContDiffAt ℝ 2 w z)
    (hvp : (complexHessian v z).PosSemidef) (hwp : (complexHessian w z).PosSemidef)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) :
    (complexHessian (fun z ↦ v z + θ (w z - v z)) z).PosSemidef := by
  have hθ2 : ContDiff ℝ 2 θ := hθ.of_le (by norm_cast)
  have hg : ContDiffAt ℝ 2 (w - v) z := hw.sub hv
  have hc : ContDiffAt ℝ 2 (θ ∘ (w - v)) z := hθ2.contDiffAt.comp z hg
  have hsum : ContDiffAt ℝ 2 (fun z ↦ v z + θ (w z - v z)) z := hv.add hc
  refine (posSemidef_complexHessian_iff hsum).2 fun x ↦ ?_
  have hV := (posSemidef_complexHessian_iff hv).1 hvp x
  have hW := (posSemidef_complexHessian_iff hw).1 hwp x
  have hD : fderiv ℝ (fderiv ℝ (w - v)) z =
      fderiv ℝ (fderiv ℝ w) z - fderiv ℝ (fderiv ℝ v) z := by
    have h := TauCeti.fderiv_fderiv_add (𝕜 := ℝ) (x := z) hg hv
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hfun : (fun z ↦ v z + θ (w z - v z)) = v + θ ∘ (w - v) := rfl
  have hit : iteratedDeriv 2 θ ((w - v) z) = deriv (deriv θ) ((w - v) z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfun, TauCeti.fderiv_fderiv_add hv hc]
  simp only [add_apply,
    TauCeti.fderiv_fderiv_scalar_comp_apply (𝕜 := ℝ) hθ2.contDiffAt hg, hD, hit,
    sub_apply, smul_eq_mul]
  set s := (w - v) z
  set a := fderiv ℝ (w - v) z x
  set b := fderiv ℝ (w - v) z (Complex.I • x)
  nlinarith [mul_nonneg (sub_nonneg.2 (h1 s)) hV, mul_nonneg (h0 s) hW,
    mul_nonneg (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) (h2 s)]

/-- The regularized maximum: if `θ` is smooth and convex with `0 ≤ θ' ≤ 1`, then `v + θ (w - v)` is
plurisubharmonic. -/
theorem IsSmoothPsh.regularizedMax {v w : Cn n → ℝ} (hv : IsSmoothPsh v) (hw : IsSmoothPsh w)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) : IsSmoothPsh fun z ↦ v z + θ (w z - v z) :=
  ⟨hv.contDiff.add (hθ.comp (hw.contDiff.sub hv.contDiff)), fun z ↦
    posSemidef_complexHessian_regularizedMax (hv.contDiff.contDiffAt.of_le (by norm_cast))
      (hw.contDiff.contDiffAt.of_le (by norm_cast)) (hv.posSemidef z) (hw.posSemidef z)
      hθ h0 h1 h2⟩

/-- A translate of a smooth plurisubharmonic function is smooth plurisubharmonic. -/
theorem IsSmoothPsh.comp_sub {u : Cn n → ℝ} (hu : IsSmoothPsh u) (a : Cn n) :
    IsSmoothPsh fun z ↦ u (z - a) := by
  refine ⟨hu.contDiff.comp (contDiff_id.sub contDiff_const), fun z ↦ ?_⟩
  have h1 : fderiv ℝ (fun z ↦ u (z - a)) = fun z ↦ fderiv ℝ u (z - a) :=
    funext fun _ ↦ fderiv_comp_sub a
  have h2 : complexHessian (fun z ↦ u (z - a)) z = complexHessian u (z - a) := by
    ext i j
    simp only [complexHessian, h1, fderiv_comp_sub (f := fderiv ℝ u) a]
  rw [h2]
  exact hu.posSemidef _

/-- The weight `log (1 + ‖z‖²)` is smooth. -/
private theorem contDiff_logWeight : ContDiff ℝ ∞ (logWeight : Cn n → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℂ)).log fun z ↦
    (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'

/-- The Levi form of `log (1 + ‖z‖²)`, that of the Fubini–Study metric. -/
private theorem leviForm_logWeight (z v w : Cn n) :
    TauCeti.leviForm logWeight z v w = inner ℂ v w / (1 + ‖z‖ ^ 2 : ℂ) -
      inner ℂ v z * inner ℂ z w / (1 + ‖z‖ ^ 2 : ℂ) ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hφ : ContDiffAt ℝ 2 (fun t ↦ Real.log (1 + t)) (‖z‖ ^ 2) :=
    (contDiffAt_const.add contDiffAt_id).log hpos.ne'
  have hd1 : deriv (fun t ↦ Real.log (1 + t)) = fun t ↦ (1 + t)⁻¹ := by
    funext t
    rw [deriv_comp_const_add, Real.deriv_log]
  have hd2 : iteratedDeriv 2 (fun t ↦ Real.log (1 + t)) (‖z‖ ^ 2) =
      -((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((hasDerivAt_inv hpos.ne').comp_const_add 1 (‖z‖ ^ 2)).deriv
  have h := TauCeti.leviForm_scalar_comp_apply (f := fun z : Cn n ↦ ‖z‖ ^ 2) (x := z) hφ
    (contDiff_norm_sq ℂ).contDiffAt v w
  rw [show (logWeight : Cn n → ℝ) =
    (fun t ↦ Real.log (1 + t)) ∘ (fun z : Cn n ↦ ‖z‖ ^ 2) from rfl, h, hd2, hd1,
    TauCeti.leviForm_norm_sq, TauCeti.extendRCLike_fderiv_norm_sq,
    TauCeti.extendRCLike_fderiv_norm_sq]
  simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
    innerₛₗ_apply_apply, Complex.ofReal_neg, map_mul, map_ofNat, inner_conj_symm, neg_mul]
  ring

/-- The Levi form of `logWeight` is bounded below by `(1 + ‖z‖²)⁻²`. -/
private theorem sq_norm_le_re_leviForm_logWeight (z v : Cn n) :
    ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ (TauCeti.leviForm logWeight z v v).re := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : inner ℂ v z * inner ℂ z v = ((‖inner ℂ v z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm z v, Complex.mul_conj']
    norm_cast
  have h2 : TauCeti.leviForm logWeight z v v =
      ((‖v‖ ^ 2 / (1 + ‖z‖ ^ 2) - ‖inner ℂ v z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [leviForm_logWeight, h1, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h3 : ‖inner ℂ v z‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  rw [h2, Complex.ofReal_re, div_sub_div _ _ hpos.ne' (by positivity), inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ‖v‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 - (1 + ‖z‖ ^ 2) * ‖inner ℂ v z‖ ^ 2 ≥
      ‖v‖ ^ 2 * (1 + ‖z‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le]
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (1 + ‖z‖ ^ 2))]

/-- The Hessian of `logWeight` at `z` is at least `a` times the identity if
`a ≤ (1 + ‖z‖²)⁻²`. -/
private theorem posSemidef_complexHessian_logWeight_sub {a : ℝ} {z : Cn n}
    (ha : a ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) :
    (complexHessian logWeight z - (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have hu : ContDiffAt ℝ 2 (logWeight : Cn n → ℝ) z :=
    (contDiff_logWeight.of_le (by norm_cast)).contDiffAt
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x ↦ ?_⟩
  · exact (isHermitian_complexHessian hu).sub
      (Matrix.isHermitian_one.smul (Complex.conj_ofReal a))
  set v : Cn n := WithLp.toLp 2 (star x) with hv
  have h1 : star x ⬝ᵥ (complexHessian logWeight z).mulVec x =
      TauCeti.leviForm logWeight z v v := dotProduct_complexHessian_mulVec hu x
  have h2 : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hv, Complex.conj_mul']
  have h3 : (TauCeti.leviForm logWeight z v v).im = 0 := by
    rw [TauCeti.leviForm_apply_self hu, Complex.ofReal_im]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    h1, h2, sub_nonneg, Complex.le_def]
  rw [smul_eq_mul, ← Complex.ofReal_mul]
  refine ⟨?_, by rw [Complex.ofReal_im, h3]⟩
  rw [Complex.ofReal_re]
  exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
    (sq_norm_le_re_leviForm_logWeight z v)

/-- The weight `log (1 + ‖z‖²)` is smooth plurisubharmonic. -/
theorem isSmoothPsh_logWeight : IsSmoothPsh (logWeight : Cn n → ℝ) := by
  refine ⟨contDiff_logWeight, fun z ↦ ?_⟩
  simpa using posSemidef_complexHessian_logWeight_sub (a := 0) (z := z) (by positivity)

/-- The complex Hessian of `logWeight` is at least `a I` on the ball of radius `R`, for an `a > 0`.
-/
theorem exists_smul_one_le_complexHessian_logWeight (R : ℝ) :
    ∃ a > (0 : ℝ), ∀ z : Cn n, ‖z‖ ≤ R →
      (complexHessian logWeight z - (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  refine ⟨((1 + R ^ 2) ^ 2)⁻¹, by positivity, fun z hz ↦
    posSemidef_complexHessian_logWeight_sub ?_⟩
  gcongr

/-- The determinant of the Hessian of `log (1 + ‖z‖²)` is `(1 + ‖z‖²)^{-(n+1)}`. -/
theorem det_complexHessian_logWeight (z : Cn n) :
    (complexHessian logWeight z).det = (((1 + ‖z‖ ^ 2) ^ (n + 1))⁻¹ : ℝ) := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hne : (1 + ‖z‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hM : complexHessian logWeight z = (1 + ‖z‖ ^ 2 : ℂ)⁻¹ • (1 - Matrix.vecMulVec
      ((1 + ‖z‖ ^ 2 : ℂ)⁻¹ • star z.ofLp) z.ofLp) := by
    ext i j
    rw [complexHessian_apply_conj, leviForm_logWeight]
    simp only [map_sub, map_div₀, map_mul, map_pow, map_add, map_one, Complex.conj_ofReal,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      one_mul, PiLp.single_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, Matrix.one_apply, RCLike.star_def,
      Complex.conj_conj]
    generalize (1 + (‖z‖ : ℂ) ^ 2) = t
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]
      ring
    · simp only [hij, hij.symm, ↓reduceIte]
      ring
  have hz : z.ofLp ⬝ᵥ star z.ofLp = (‖z‖ ^ 2 : ℂ) := by
    have := EuclideanSpace.inner_eq_star_dotProduct z z
    rw [inner_self_eq_norm_sq_to_K] at this
    exact this.symm
  rw [hM, Matrix.det_smul, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, hz, Fintype.card_fin,
    smul_eq_mul]
  have h1 : 1 - (1 + ‖z‖ ^ 2 : ℂ)⁻¹ * (‖z‖ ^ 2 : ℂ) = (1 + ‖z‖ ^ 2 : ℂ)⁻¹ := by
    field_simp
    ring
  rw [h1, ← pow_succ]
  push_cast
  rw [inv_pow]

/-- The Monge–Ampère density of `log (1 + ‖z‖²)` is `(n! / πⁿ) (1 + ‖z‖²)^{-(n+1)}`. -/
theorem maDensity_logWeight (z : Cn n) :
    maDensity logWeight z = n.factorial / Real.pi ^ n * ((1 + ‖z‖ ^ 2) ^ (n + 1))⁻¹ := by
  rw [maDensity, det_complexHessian_logWeight, Complex.ofReal_re]

/-- The Monge–Ampère density of `logWeight` is integrable. -/
theorem integrable_maDensity_logWeight : Integrable (maDensity (logWeight : Cn n → ℝ)) := by
  have h : (Module.finrank ℝ (Cn n) : ℝ) < 2 * n + 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Cn n)]
    simp
  refine ((integrable_rpow_neg_one_add_norm_sq (μ := volume) h).const_mul
    (n.factorial / Real.pi ^ n)).congr (Eventually.of_forall fun z ↦ ?_)
  have h2 : -(2 * (n : ℝ) + 2) / 2 = -((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  simp only [maDensity_logWeight, h2]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- The derivative of `(r² / (1 + r²)) ^ n`. -/
private theorem hasDerivAt_one_sub_inv_one_add_sq_pow {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 - (1 + r ^ 2)⁻¹) ^ n)
      (2 * n * (r ^ (2 * n - 1) * ((1 + r ^ 2) ^ (n + 1))⁻¹)) r := by
  have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 - (1 + r ^ 2)⁻¹) (2 * r / (1 + r ^ 2) ^ 2) r := by
    have := (((hasDerivAt_pow 2 r).const_add 1).inv hpos.ne').const_sub 1
    refine this.congr_deriv ?_
    push_cast
    ring
  refine (h1.pow n).congr_deriv ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h3 : 1 - (1 + r ^ 2)⁻¹ = r ^ 2 / (1 + r ^ 2) := by
    field_simp
    ring
  have h4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  simp only [h3, h4, Nat.succ_eq_add_one, add_tsub_cancel_right, div_pow, ← pow_mul]
  field_simp
  ring

/-- The Monge–Ampère density of `logWeight` has total mass `1`. -/
theorem integral_maDensity_logWeight : ∫ z : Cn n, maDensity logWeight z = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h := (stdOrthonormalBasis ℝ (Cn 0)).volume_parallelepiped
    have h2 : parallelepiped ℝ (⇑(stdOrthonormalBasis ℝ (Cn 0))) = univ := by
      refine Subsingleton.eq_univ_of_nonempty ⟨0, ?_⟩
      rw [mem_parallelepiped_iff]
      exact ⟨0, by simp, by simp⟩
    rw [h2] at h
    simp [maDensity, Measure.real, h]
  have : NeZero n := ⟨hn⟩
  have h2 : Module.finrank ℝ (Cn n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Cn n)]
    simp
  have hvol : (volume : Measure (Cn n)).real (ball 0 1) = Real.pi ^ n / n.factorial := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even h2, h2, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  -- the radial integral, with primitive `(r² / (1 + r²)) ^ n`
  set G : ℝ → ℝ := fun r ↦ (1 - (1 + r ^ 2)⁻¹) ^ n
  set G' : ℝ → ℝ := fun r ↦ 2 * n * (r ^ (2 * n - 1) * ((1 + r ^ 2) ^ (n + 1))⁻¹)
  have hG : ∀ r : ℝ, HasDerivAt G (G' r) r := hasDerivAt_one_sub_inv_one_add_sq_pow hn
  have hlim : Tendsto G atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
    simpa using (h1.const_sub 1).pow n
  have hint : ∫ r in Ioi (0 : ℝ), G' r = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hG r)
      (fun r (hr : 0 < r) ↦ by positivity) hlim]
    simp [G, hn]
  simp only [maDensity_logWeight]
  rw [integral_const_mul,
    integral_fun_norm_addHaar volume (fun r : ℝ ↦ ((1 + r ^ 2) ^ (n + 1))⁻¹), h2, hvol]
  simp only [G', integral_const_mul] at hint
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ^ n ≠ 0 := by positivity
  linear_combination (norm := (field_simp; ring)) hint

end AnalysisToolkit.Pluripotential
