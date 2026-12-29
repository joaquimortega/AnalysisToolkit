/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Measure.Weighted
public import AnalysisToolkit.Disc.Bergman.ForelliRudin
public import AnalysisToolkit.Sphere.Complex.Monomials
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The Forelli–Rudin estimates in the unit ball of `ℂⁿ` and on its sphere

For `α > -1`, `t` real and `|z| < 1` the integrals `∫ |1 - ⟨z,ζ⟩|^(-(n+t)) dσ(ζ)` over the
sphere, `n ≥ 1`, and `∫ |1 - ⟨z,w⟩|^(-(n+1+α+t)) dν_α(w)` over the ball are `₂F₁(b, b; γ; |z|²)`
with `b = (γ+t)/2` and `γ = n`, `γ = n+α+1`. Hence they are comparable with `1` if `t < 0`, with
`1 + log (1/(1-|z|²))` if `t = 0` and with `(1-|z|²)^(-t)` if `t > 0`. For `t ≠ 0` the constants
are explicit and sharp. Here `⟨z,w⟩` is `inner ℂ w z`.

## Main results

* `lintegral_norm_one_sub_inner_rpow_sphere`,
  `lintegral_norm_one_sub_inner_rpow_ballWeightedVolume`: the exact formulas.
* `forelliRudin_sphere_of_neg`, `forelliRudin_sphere_of_pos`, `exists_forelliRudin_sphere_zero`:
  the bounds on the sphere.
* `forelliRudin_ball_of_neg`, `forelliRudin_ball_of_pos`, `exists_forelliRudin_ball_zero`: the
  bounds in the ball.

The form with the Lebesgue measure is in `AnalysisToolkit.Ball.ForelliRudinVolume`.

**Provenance.** New: the estimates come from the exact formula. The exact formula in the ball for
two general exponents is stated in MR1675972 (`integral_ball_cpow`,
`CanonicalHomotopy/BoundaryKernel/BallIntegrals.lean`). General references: W. Rudin, *Function
Theory in the Unit Ball of `ℂⁿ`*, 1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit
Ball*, 2005.
-/

public section

open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal Real ComplexConjugate

namespace AnalysisToolkit

variable {n : ℕ} {α t b : ℝ} {z : EuclideanSpace ℂ (Fin n)}

private theorem norm_sq_mem_Ico (hz : ‖z‖ < 1) : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_lt_one₀ (norm_nonneg _) hz two_ne_zero⟩

/-! ## One coordinate on the sphere -/

/-- A unitary map that carries `z` to `‖z‖ e_i`. -/
private theorem exists_linearIsometryEquiv_eq_single (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ∃ e : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      e z = EuclideanSpace.single i ((‖z‖ : ℝ) : ℂ) := by
  classical
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨.refl ℂ _, ?_⟩
    ext j
    simp
  set η : EuclideanSpace ℂ (Fin n) := ((‖z‖ : ℝ) : ℂ)⁻¹ • z with hη
  have hz' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hon : Orthonormal ℂ (({i} : Set (Fin n)).domRestrict fun _ ↦ η) := by
    refine ⟨fun _ ↦ ?_, fun j k hjk ↦ (hjk (Subsingleton.elim _ _)).elim⟩
    -- the restriction of the constant family is `η`
    change ‖η‖ = 1
    rw [hη, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨c, hc⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  refine ⟨c.repr, ?_⟩
  have e : z = ((‖z‖ : ℝ) : ℂ) • c i := by rw [hc i rfl, hη, smul_inv_smul₀ hz']
  conv_lhs => rw [e]
  rw [map_smul, c.repr_self, ← PiLp.single_smul, smul_eq_mul, mul_one]

/-- The mixed moments of one coordinate of a uniform point of the sphere of `ℂⁿ`. -/
private theorem integral_apply_pow_mul_conj (hn : 1 ≤ n) (i : Fin n) (j k : ℕ) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (ζ : EuclideanSpace ℂ (Fin n)) i ^ j * conj ((ζ : EuclideanSpace ℂ (Fin n)) i ^ k)
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if j = k then (((Ring.multichoose (n : ℝ) j)⁻¹ : ℝ) : ℂ) else 0 := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hp (m : ℕ) (x : EuclideanSpace ℂ (Fin n)) : ∏ l, x l ^ (Pi.single i m : Fin n → ℕ) l =
      x i ^ m := by
    rw [Finset.prod_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp), Pi.single_eq_same]
  have h := integral_uniformSphereMeasure_monomial_mul_conj (ι := Fin n) (Pi.single i j)
    (Pi.single i k)
  simp only [hp, Pi.single_inj, Fintype.card_fin] at h
  rw [h]
  refine if_congr Iff.rfl ?_ rfl
  have hf : ∏ l, ((Pi.single i j : Fin n → ℕ) l).factorial = j.factorial := by
    rw [Finset.prod_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp), Pi.single_eq_same]
  have hs : ∑ l, (Pi.single i j : Fin n → ℕ) l = j := Finset.sum_pi_single' i j _ |>.trans
    (ite_eq_left (Finset.mem_univ _))
  have hn2 : (-2 : ℝ) < (n : ℝ) - 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm := factorial_mul_Gamma_div_Gamma_eq_inv_multichoose hn2 j
  have h1 : Real.Gamma ((n : ℝ) - 2 + 2) = (n - 1).factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Nat.cast_sub hn]
    ring_nf
  have h2 : Real.Gamma ((j : ℝ) + ((n : ℝ) - 2) + 2) = (j + (n - 1)).factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_sub hn]
    ring_nf
  rw [h1, h2, sub_add_cancel] at hm
  rw [hs, ← hm, hf]
  push_cast
  ring

/-- **Parseval's identity** for a power series in one coordinate of the sphere. -/
private theorem lintegral_eNorm_sq_of_hasSum_apply (hn : 1 ≤ n) (i : Fin n) {c : ℕ → ℂ}
    (hc : Summable fun k ↦ ‖c k‖) {F : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hF : ∀ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      HasSum (fun k ↦ c k * (ζ : EuclideanSpace ℂ (Fin n)) i ^ k) (F ζ)) :
    ∫⁻ ζ, ‖F ζ‖ₑ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∑' k, ENNReal.ofReal (‖c k‖ ^ 2 * (Ring.multichoose (n : ℝ) k)⁻¹) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  set g : ℕ → C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) := fun k ↦
    ⟨fun ζ ↦ c k * (ζ : EuclideanSpace ℂ (Fin n)) i ^ k, by fun_prop⟩ with hg
  have hgn (k : ℕ) : ‖g k‖ ≤ ‖c k‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun ζ ↦ ?_
    -- the value of `g k` at `ζ`
    change ‖c k * (ζ : EuclideanSpace ℂ (Fin n)) i ^ k‖ ≤ ‖c k‖
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      ((PiLp.norm_apply_le _ i).trans_eq (norm_eq_of_mem_sphere ζ)))
  have hs : Summable g := Summable.of_norm (hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgn)
  have hsum : HasSum g F := by
    convert hs.hasSum
    ext ζ
    have h := hs.hasSum.map (ContinuousMap.evalCLM ℂ ζ) (ContinuousMap.evalCLM ℂ ζ).continuous
    exact (hF ζ).unique (by simpa [Function.comp_def, hg] using h)
  set T := ContinuousMap.toLp (E := ℂ) 2 σ ℂ
  have hL : HasSum (fun k ↦ T (g k)) (T F) := hsum.map T T.continuous
  have hin (j k : ℕ) : inner ℂ (T (g j)) (T (g k)) =
      c k * conj (c j) * if k = j then (((Ring.multichoose (n : ℝ) k)⁻¹ : ℝ) : ℂ) else 0 := by
    rw [ContinuousMap.inner_toLp, ← integral_apply_pow_mul_conj hn i k j, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [hg, ContinuousMap.coe_mk, map_mul]
    ring
  have hnorm (k : ℕ) : ‖T (g k)‖ ^ 2 = ‖c k‖ ^ 2 * (Ring.multichoose (n : ℝ) k)⁻¹ := by
    have h := hin k k
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, Complex.mul_conj'] at h
    apply Complex.ofReal_injective
    push_cast at h ⊢
    exact h
  have hsq : HasSum (fun k ↦ ‖T (g k)‖ ^ 2) (‖T F‖ ^ 2) :=
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ)
      (fun j k hjk ↦ (hin j k).trans (by rw [ite_eq_right (Ne.symm hjk), mul_zero])) hL
  have hF2 : ∫⁻ ζ, ‖F ζ‖ₑ ^ 2 ∂σ = ENNReal.ofReal (‖T F‖ ^ 2) := by
    rw [TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero
      F.continuous.aestronglyMeasurable, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      Lp.eNorm_def]
    exact congrArg (· ^ 2) (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp σ F)).symm
  simp only [hnorm] at hsq
  rw [hF2, ← hsq.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ ?_) hsq.summable]
  rw [← hnorm]
  exact sq_nonneg _

/-! ## The sphere -/

private theorem hasSum_multichoose_mul_cpow (b : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ ((Ring.multichoose b k : ℝ) : ℂ) * x ^ k) ((1 - x) ^ ((-b : ℝ) : ℂ)) := by
  rw [Complex.ofReal_neg]
  refine (TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := (b : ℂ))
    hx).congr_fun fun k ↦ ?_
  rw [show Ring.multichoose (b : ℂ) k = ((Ring.multichoose b k : ℝ) : ℂ) from
    (Ring.map_multichoose (algebraMap ℝ ℂ) b k).symm]

private theorem hasSum_sq (γ b : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ Ring.multichoose b k ^ 2 / Ring.multichoose γ k * x ^ k)
      (₂F₁ b b γ x) := by
  simpa only [sq] using hasSum_multichoose_mul_multichoose_div_mul_pow b b γ
    (by rw [abs_of_nonneg hx.1]; exact hx.2 : |x| < 1)

/-- The integral of `|1 - ⟨ζ,z⟩|^(-2b)` over the sphere, for every real `b`. -/
private theorem lintegral_sphere_eq_tsum (hn : 1 ≤ n) (b : ℝ) (hz : ‖z‖ < 1) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (‖1 - inner ℂ z (ζ : EuclideanSpace ℂ (Fin n))‖ ^ (-(2 * b)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∑' k : ℕ, ENNReal.ofReal (Ring.multichoose b k ^ 2 / Ring.multichoose (n : ℝ) k *
        (‖z‖ ^ 2) ^ k) := by
  set i : Fin n := ⟨0, hn⟩
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_eq_single z i
  set r := ‖z‖
  have hx (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖(r : ℂ) * (ζ : EuclideanSpace ℂ (Fin n)) i‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg z)]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((PiLp.norm_apply_le _ i).trans_eq (norm_eq_of_mem_sphere ζ))).trans_lt hz
  have hFc : Continuous fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (1 - (r : ℂ) * (ζ : EuclideanSpace ℂ (Fin n)) i) ^ ((-b : ℝ) : ℂ) := by
    refine Continuous.cpow (by fun_prop) continuous_const fun ζ ↦ Or.inl ?_
    have := (Complex.re_le_norm _).trans_lt (hx ζ)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  set c : ℕ → ℂ := fun k ↦ ((Ring.multichoose b k : ℝ) : ℂ) * (r : ℂ) ^ k
  have hc : Summable fun k ↦ ‖c k‖ :=
    (hasSum_multichoose_mul_cpow b (x := r)
      (by rwa [Complex.norm_of_nonneg (norm_nonneg z)])).summable.norm
  have h := lintegral_eNorm_sq_of_hasSum_apply hn i hc (F := ⟨_, hFc⟩) fun ζ ↦
    (hasSum_multichoose_mul_cpow b (hx ζ)).congr_fun fun k ↦ by simp only [c, mul_pow, mul_assoc]
  set G : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ζ ↦
    ‖(1 - (r : ℂ) * (ζ : EuclideanSpace ℂ (Fin n)) i) ^ ((-b : ℝ) : ℂ)‖ₑ ^ 2
  have hrot (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ENNReal.ofReal (‖1 - inner ℂ z (ζ : EuclideanSpace ℂ (Fin n))‖ ^ (-(2 * b))) =
        G (Subtype.map e (fun x hx ↦ by simpa using hx) ζ) := by
    simp only [G, Subtype.map_coe]
    rw [← e.inner_map_map, he, EuclideanSpace.inner_single_left, Complex.conj_ofReal,
      ← ofReal_norm, Complex.norm_cpow_real, ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_mul_natCast (norm_nonneg _)]
    ring_nf
  have hGm : Measurable G := hFc.eNorm.measurable.pow_const 2
  have hem : Measurable (Subtype.map e (fun x hx ↦ by simpa using hx) :
      sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    e.continuous.measurable.subtype_map _
  rw [lintegral_congr hrot, ← lintegral_map hGm hem,
    map_linearIsometryEquiv_uniformSphereMeasure e]
  refine h.trans (tsum_congr fun k ↦ congrArg ENNReal.ofReal ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_of_nonneg (norm_nonneg z), mul_pow,
    Real.norm_eq_abs, sq_abs, pow_right_comm]
  ring

private theorem norm_one_sub_inner_comm (z w : EuclideanSpace ℂ (Fin n)) :
    ‖1 - inner ℂ w z‖ = ‖1 - inner ℂ z w‖ := by
  rw [← inner_conj_symm, ← RCLike.norm_conj, map_sub, map_one, Complex.conj_conj]

/-- **The exact formula on the sphere**: for `n ≥ 1`, `t` real and `|z| < 1`,
`∫ |1 - ⟨z,ζ⟩|^(-(n+t)) dσ(ζ) = ₂F₁(b, b; n; |z|²)` with `b = (n+t)/2`. -/
theorem lintegral_norm_one_sub_inner_rpow_sphere (hn : 1 ≤ n) (t : ℝ) (hz : ‖z‖ < 1) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-((n : ℝ) + t)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ENNReal.ofReal (₂F₁ (((n : ℝ) + t) / 2) (((n : ℝ) + t) / 2) n (‖z‖ ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := hasSum_sq n (((n : ℝ) + t) / 2) (norm_sq_mem_Ico hz)
  simp only [norm_one_sub_inner_comm z,
    show -((n : ℝ) + t) = -(2 * (((n : ℝ) + t) / 2)) by ring]
  rw [lintegral_sphere_eq_tsum hn _ hz, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ ?_) hsum.summable]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (multichoose_pos hn0 k).le) (by positivity)

/-! ## The ball -/

/-- The radial moments of `ν_α` as quotients of binomial coefficients. -/
private theorem lintegral_ballWeightedVolume_moment (hn : 1 ≤ n) (hα : -1 < α) (k : ℕ) :
    ∫⁻ w : EuclideanSpace ℂ (Fin n), ENNReal.ofReal ((‖w‖ ^ 2) ^ k) ∂ballWeightedVolume n α =
      ENNReal.ofReal (Ring.multichoose (n : ℝ) k / Ring.multichoose ((n : ℝ) + α + 1) k) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [← pow_mul]
  rw [lintegral_norm_pow_ballWeightedVolume hn hα]
  have ha := factorial_mul_Gamma_div_Gamma_eq_inv_multichoose
    (α := (n : ℝ) - 2) (by linarith) k
  have hb := factorial_mul_Gamma_div_Gamma_eq_inv_multichoose
    (α := (n : ℝ) + α - 1) (by linarith) k
  rw [show (n : ℝ) - 2 + 2 = n by ring, show (k : ℝ) + ((n : ℝ) - 2) + 2 = n + k by ring] at ha
  rw [show (n : ℝ) + α - 1 + 2 = n + α + 1 by ring,
    show (k : ℝ) + ((n : ℝ) + α - 1) + 2 = n + k + α + 1 by ring] at hb
  rw [div_eq_mul_inv (Ring.multichoose (n : ℝ) k), ← hb, ← inv_inv (Ring.multichoose (n : ℝ) k),
    ← ha]
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n)).ne'
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + k)).ne'
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + k + α + 1)).ne'
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  congr 1
  field_simp

/-- The integral of `|1 - ⟨r ζ,z⟩|^(-2b)` over the sphere, `0 < r < 1`. -/
private theorem lintegral_sphere_smul_eq_tsum (hn : 1 ≤ n) (b : ℝ) (hz : ‖z‖ < 1) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (‖1 - inner ℂ z (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ (-(2 * b)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∑' k : ℕ, ENNReal.ofReal (Ring.multichoose b k ^ 2 / Ring.multichoose (n : ℝ) k *
        (‖z‖ ^ 2) ^ k) * ENNReal.ofReal ((r ^ 2) ^ k) := by
  have hrz : ‖(r : ℂ) • z‖ = r * ‖z‖ := by rw [norm_smul, Complex.norm_of_nonneg hr.1.le]
  have hi (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      inner ℂ z (r • (ζ : EuclideanSpace ℂ (Fin n))) =
        inner ℂ ((r : ℂ) • z) (ζ : EuclideanSpace ℂ (Fin n)) := by
    rw [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hlt : ‖(r : ℂ) • z‖ < 1 := by
    rw [hrz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt hz
  simp only [hi]
  rw [lintegral_sphere_eq_tsum hn b hlt]
  refine tsum_congr fun k ↦ ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (sq_nonneg _)
    (multichoose_pos hn0 k).le) (by positivity)), hrz]
  congr 1
  ring

private theorem lintegral_ball_of_one_le (hn : 1 ≤ n) (hα : -1 < α) (t : ℝ) (hz : ‖z‖ < 1) :
    ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α + t)))
        ∂ballWeightedVolume n α =
      ENNReal.ofReal (₂F₁ (((n : ℝ) + α + 1 + t) / 2) (((n : ℝ) + α + 1 + t) / 2)
        (n + α + 1) (‖z‖ ^ 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ : (0 : ℝ) < n + α + 1 := by linarith
  set b := ((n : ℝ) + α + 1 + t) / 2 with hb
  have hsum := hasSum_sq (n + α + 1) b (norm_sq_mem_Ico hz)
  set a : ℕ → ℝ := fun k ↦ Ring.multichoose b k ^ 2 / Ring.multichoose (n : ℝ) k * (‖z‖ ^ 2) ^ k
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg
    (div_nonneg (sq_nonneg _) (multichoose_pos (by linarith) k).le) (by positivity)
  simp only [norm_one_sub_inner_comm z,
    show -((n : ℝ) + 1 + α + t) = -(2 * b) by rw [hb]; ring]
  rw [lintegral_ballWeightedVolume_polar hn α (by fun_prop)]
  set D : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (ballWeightConst n α * (1 - r ^ 2) ^ α)
  have h1 : (fun r : ℝ ↦ D r * ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (‖1 - inner ℂ z (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ (-(2 * b)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) =ᵐ[ballRadiusMeasure n]
      fun r ↦ ∑' k, ENNReal.ofReal (a k) * (D r * ENNReal.ofReal ((r ^ 2) ^ k)) := by
    refine (ae_ballRadiusMeasure_mem n).mono fun r hr ↦ ?_
    dsimp only
    rw [lintegral_sphere_smul_eq_tsum hn b hz hr, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ mul_left_comm _ _ _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h2 (k : ℕ) : ∫⁻ r, D r * ENNReal.ofReal ((r ^ 2) ^ k) ∂ballRadiusMeasure n =
      ENNReal.ofReal (Ring.multichoose (n : ℝ) k / Ring.multichoose ((n : ℝ) + α + 1) k) := by
    rw [← lintegral_ballWeightedVolume_moment hn hα k,
      lintegral_ballWeightedVolume_polar hn α (by fun_prop)]
    refine lintegral_congr_ae ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦ ?_)
    have h (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
        ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr.1.le]
    simp only [h, lintegral_const, measure_univ, mul_one, D]
  have : Measurable D := by fun_prop
  rw [lintegral_congr_ae h1, lintegral_tsum (fun k ↦ by fun_prop),
    ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
      (div_nonneg (sq_nonneg _) (multichoose_pos hγ k).le) (by positivity)) hsum.summable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, ← ENNReal.ofReal_mul (ha k)]
  have := (multichoose_pos (by linarith : (0 : ℝ) < n) k).ne'
  simp only [a]
  congr 1
  field_simp

/-- **The exact formula in the ball**: for every `n`, `α > -1`, `t` real and `|z| < 1`,
`∫ |1 - ⟨z,w⟩|^(-(n+1+α+t)) dν_α(w) = ₂F₁(b, b; n+α+1; |z|²)` with `b = (n+α+1+t)/2`. -/
theorem lintegral_norm_one_sub_inner_rpow_ballWeightedVolume (hα : -1 < α) (t : ℝ)
    (hz : ‖z‖ < 1) :
    ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α + t)))
        ∂ballWeightedVolume n α =
      ENNReal.ofReal (₂F₁ (((n : ℝ) + α + 1 + t) / 2) (((n : ℝ) + α + 1 + t) / 2)
        (n + α + 1) (‖z‖ ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := isProbabilityMeasure_ballWeightedVolume 0 hα
    have h0 : z = 0 := Subsingleton.elim z 0
    simp [h0]
  · exact lintegral_ball_of_one_le hn hα t hz

/-! ## The bounds on the sphere -/

/-- **Forelli–Rudin, sphere, `t < 0`**: for `n ≥ 1` and `|z| < 1`,
`1 ≤ ∫ |1 - ⟨z,ζ⟩|^(-(n+t)) dσ(ζ) ≤ Γ(n) Γ(-t) / Γ((n-t)/2)²`. The constants are sharp and
depend on `n` and `t` only. -/
theorem forelliRudin_sphere_of_neg (hn : 1 ≤ n) (ht : t < 0) (hz : ‖z‖ < 1) :
    1 ≤ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-((n : ℝ) + t)))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ∧
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-((n : ℝ) + t)))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ≤
        ENNReal.ofReal (Real.Gamma n * Real.Gamma (-t) / Real.Gamma (((n : ℝ) - t) / 2) ^ 2) := by
  rw [lintegral_norm_one_sub_inner_rpow_sphere hn t hz, ← ENNReal.ofReal_one]
  exact (ordinaryHypergeometric_bounds_of_neg (by exact_mod_cast hn) ht
    (norm_sq_mem_Ico hz)).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, sphere, `t > 0`**: for `n ≥ 1` and `|z| < 1`,
`(1-|z|²)^(-t) ≤ ∫ |1 - ⟨z,ζ⟩|^(-(n+t)) dσ(ζ) ≤ Γ(n) Γ(t) / Γ((n+t)/2)² (1-|z|²)^(-t)`.
The constants are sharp and depend on `n` and `t` only. -/
theorem forelliRudin_sphere_of_pos (hn : 1 ≤ n) (ht : 0 < t) (hz : ‖z‖ < 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-t)) ≤
        ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-((n : ℝ) + t)))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ∧
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-((n : ℝ) + t)))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ≤
        ENNReal.ofReal (Real.Gamma n * Real.Gamma t / Real.Gamma (((n : ℝ) + t) / 2) ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (-t)) := by
  rw [lintegral_norm_one_sub_inner_rpow_sphere hn t hz]
  exact (ordinaryHypergeometric_bounds_of_pos (by exact_mod_cast hn) ht
    (norm_sq_mem_Ico hz)).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, sphere, `t = 0`**: `∫ |1 - ⟨z,ζ⟩|^(-n) dσ(ζ)` is comparable with
`1 + log (1/(1-|z|²))`, for `n ≥ 1` and `|z| < 1`, with constants that depend on `n` only. -/
theorem exists_forelliRudin_sphere_zero (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) ≤
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-(n : ℝ)))
              ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ∧
        ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            ENNReal.ofReal (‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) z‖ ^ (-(n : ℝ)))
              ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ≤
          ENNReal.ofReal (C * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_ordinaryHypergeometric_bounds_zero (by exact_mod_cast hn : (0 : ℝ) < n)
  refine ⟨c, C, hc, hC, fun z hz ↦ ?_⟩
  have e := lintegral_norm_one_sub_inner_rpow_sphere hn 0 hz
  rw [add_zero] at e
  rw [e]
  exact (h _ (norm_sq_mem_Ico hz)).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-! ## The bounds in the ball -/

/-- **Forelli–Rudin, ball, `t < 0`**: for `α > -1` and `|z| < 1`,
`1 ≤ ∫ |1 - ⟨z,w⟩|^(-(n+1+α+t)) dν_α(w) ≤ Γ(n+α+1) Γ(-t) / Γ((n+α+1-t)/2)²`. The constants are
sharp and depend on `n`, `α` and `t` only. -/
theorem forelliRudin_ball_of_neg (hα : -1 < α) (ht : t < 0) (hz : ‖z‖ < 1) :
    1 ≤ ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α + t)))
          ∂ballWeightedVolume n α ∧
      ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α + t)))
          ∂ballWeightedVolume n α ≤
        ENNReal.ofReal (Real.Gamma (n + α + 1) * Real.Gamma (-t) /
          Real.Gamma (((n : ℝ) + α + 1 - t) / 2) ^ 2) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [lintegral_norm_one_sub_inner_rpow_ballWeightedVolume hα t hz, ← ENNReal.ofReal_one]
  exact (ordinaryHypergeometric_bounds_of_neg (by linarith) ht (norm_sq_mem_Ico hz)).imp
    ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, ball, `t > 0`**: for `α > -1` and `|z| < 1`,
`(1-|z|²)^(-t) ≤ ∫ |1 - ⟨z,w⟩|^(-(n+1+α+t)) dν_α(w) ≤`
`Γ(n+α+1) Γ(t) / Γ((n+α+1+t)/2)² (1-|z|²)^(-t)`. The constants are sharp and depend on `n`, `α`
and `t` only. -/
theorem forelliRudin_ball_of_pos (hα : -1 < α) (ht : 0 < t) (hz : ‖z‖ < 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-t)) ≤
        ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α + t)))
          ∂ballWeightedVolume n α ∧
      ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α + t)))
          ∂ballWeightedVolume n α ≤
        ENNReal.ofReal (Real.Gamma (n + α + 1) * Real.Gamma t /
          Real.Gamma (((n : ℝ) + α + 1 + t) / 2) ^ 2 * (1 - ‖z‖ ^ 2) ^ (-t)) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [lintegral_norm_one_sub_inner_rpow_ballWeightedVolume hα t hz]
  exact (ordinaryHypergeometric_bounds_of_pos (by linarith) ht (norm_sq_mem_Ico hz)).imp
    ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- **Forelli–Rudin, ball, `t = 0`**: `∫ |1 - ⟨z,w⟩|^(-(n+1+α)) dν_α(w)` is comparable with
`1 + log (1/(1-|z|²))`, for `α > -1` and `|z| < 1`, with constants that depend on `n` and `α`
only. -/
theorem exists_forelliRudin_ball_zero (n : ℕ) (hα : -1 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 →
      ENNReal.ofReal (c * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) ≤
          ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α)))
            ∂ballWeightedVolume n α ∧
        ∫⁻ w, ENNReal.ofReal (‖1 - inner ℂ w z‖ ^ (-((n : ℝ) + 1 + α)))
            ∂ballWeightedVolume n α ≤
          ENNReal.ofReal (C * (1 + Real.log (1 - ‖z‖ ^ 2)⁻¹)) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_ordinaryHypergeometric_bounds_zero (by linarith : (0 : ℝ) < n + α + 1)
  refine ⟨c, C, hc, hC, fun z hz ↦ ?_⟩
  have e := lintegral_norm_one_sub_inner_rpow_ballWeightedVolume hα 0 hz
  rw [add_zero, add_zero] at e
  rw [e]
  exact (h _ (norm_sq_mem_Ico hz)).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

end AnalysisToolkit
