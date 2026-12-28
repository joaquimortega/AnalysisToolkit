/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Complex.Measure
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# The law of a coordinate on the unit sphere of `ℂⁿ`

For the uniform probability measure `σ` of the unit sphere of a complex space of dimension
`n ≥ 2`, the law of `|⟨η, ζ⟩|²` is the Beta distribution of parameters `1` and `n - 1`.

## Main results

* `map_sum_norm_sq_uniformSphereMeasure`: the law of `∑ i ∈ s, ‖ζ i‖²`, the squared norm of a
  block of complex coordinates, is `betaMeasure s.card sᶜ.card`.
* `map_norm_inner_sq_uniformSphereMeasure`: the law of `‖⟪η, ζ⟫‖²` is `betaMeasure 1 (n - 1)`.
* `uniformSphereMeasure_real_setOf_lt_norm_inner_sq`: for `0 ≤ r < 1` the measure of the cap
  `{r < ‖⟪η, ζ⟫‖²}` is `(1 - r)^(n - 1)`, in every dimension `n`.

The law comes from the Dirichlet law of the real coordinates of Tau Ceti
(`TauCeti.Probability.map_sum_sq_uniformSphereMeasure`).

**Provenance.** The statement on the caps is from arXiv 2603.14568, `Sphere.lean`; the
proof is new (there it is by a decomposition in complex lines). The laws of blocks of coordinates
are new.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace AnalysisToolkit

/-- The law of the squared norm of a proper nonempty block `s` of complex coordinates of a uniform
point of the unit sphere of `ℂⁿ` is the Beta distribution of parameters `#s` and `n - #s`. -/
theorem map_sum_norm_sq_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    (uniformSphereMeasure (EuclideanSpace ℂ ι)).map
        (fun ζ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦ ∑ i ∈ s, ‖(ζ : EuclideanSpace ℂ ι) i‖ ^ 2) =
      betaMeasure s.card sᶜ.card := by
  -- the real coordinates
  let b : OrthonormalBasis (Σ _ : ι, Fin 2) ℝ (EuclideanSpace ℂ ι) :=
    Pi.orthonormalBasis fun _ : ι ↦ Complex.orthonormalBasisOneI
  set t : Finset (Σ _ : ι, Fin 2) := s.sigma fun _ ↦ Finset.univ with ht
  have htc : tᶜ = sᶜ.sigma fun _ ↦ Finset.univ := by
    ext ⟨i, k⟩
    simp [ht]
  have hcard (u : Finset ι) : (u.sigma fun _ ↦ (Finset.univ : Finset (Fin 2))).card =
      u.card * 2 := by simp
  have h := map_sum_sq_uniformSphereMeasure (ι := Σ _ : ι, Fin 2) (s := t)
    (Finset.sigma_nonempty.2 (hs.imp fun _ h ↦ ⟨h, Finset.univ_nonempty⟩))
    (htc ▸ Finset.sigma_nonempty.2 (hsc.imp fun _ h ↦ ⟨h, Finset.univ_nonempty⟩))
  rw [htc, ht, hcard, hcard] at h
  push_cast at h
  rw [mul_div_cancel_right₀ _ two_ne_zero, mul_div_cancel_right₀ _ two_ne_zero] at h
  rw [← h, ← b.repr.map_uniformSphereMeasure, Measure.map_map (by fun_prop)
    (b.repr.continuous.measurable.subtype_map _)]
  congr 1
  funext ζ
  rw [Function.comp_apply, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h0 : (b.repr (ζ : EuclideanSpace ℂ ι)) ⟨i, 0⟩ = ((ζ : EuclideanSpace ℂ ι) i).re := rfl
  have h1 : (b.repr (ζ : EuclideanSpace ℂ ι)) ⟨i, 1⟩ = ((ζ : EuclideanSpace ℂ ι) i).im := rfl
  simp only [Subtype.map_coe, h0, h1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The law of `|⟨η, ζ⟩|²`** for a unit vector `η` and a uniform point `ζ` of the unit sphere of
a complex space of dimension `n ≥ 2` is the Beta distribution of parameters `1` and `n - 1`. -/
theorem map_norm_inner_sq_uniformSphereMeasure (η : sphere (0 : E) 1)
    (hE : 2 ≤ Module.finrank ℂ E) :
    (uniformSphereMeasure E).map (fun ζ : sphere (0 : E) 1 ↦ ‖⟪(η : E), (ζ : E)⟫_ℂ‖ ^ 2) =
      betaMeasure 1 (Module.finrank ℂ E - 1 : ℕ) := by
  classical
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  set n := Module.finrank ℂ E with hn
  let i₀ : Fin n := ⟨0, by omega⟩
  have hη : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ (η : E)) := by
    refine ⟨fun _ ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim _ _)).elim⟩
    exact norm_eq_of_mem_sphere η
  obtain ⟨b, hb⟩ := hη.exists_orthonormalBasis_extension_of_card_eq (by rw [← hn, Fintype.card_fin])
  have hsc : ({i₀} : Finset (Fin n))ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  have h := map_sum_norm_sq_uniformSphereMeasure (Finset.singleton_nonempty i₀) hsc
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.cast_one] at h
  rw [← h, ← map_linearIsometryEquiv_uniformSphereMeasure b.repr, Measure.map_map (by fun_prop)
    (b.repr.continuous.measurable.subtype_map _)]
  congr 1
  funext ζ
  simp [OrthonormalBasis.repr_apply_apply, hb i₀ rfl]

/-- The mass of `(r, ∞)` for the Beta distribution of parameters `1` and `m`. -/
private theorem betaMeasure_one_Ioi {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    betaMeasure 1 m (Ioi r) = ENNReal.ofReal ((1 - r) ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hbeta : beta 1 (k + 1 : ℕ) = ((k : ℝ) + 1)⁻¹ := by
    have := Real.Gamma_pos_of_pos (s := (k : ℝ) + 1) (by positivity)
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [beta, Real.Gamma_one, Nat.cast_add_one, add_comm (1 : ℝ),
      Real.Gamma_add_one (s := (k : ℝ) + 1) h2]
    field_simp
  have hpdf : ∀ x ∈ Ioi r, betaPDF 1 (k + 1 : ℕ) x =
      (Ioo r 1).indicator (fun x ↦ ENNReal.ofReal (((k : ℝ) + 1) * (1 - x) ^ k)) x := by
    intro x (hx : r < x)
    by_cases h1 : x < 1
    · rw [indicator_of_mem (show x ∈ Ioo r 1 from ⟨hx, h1⟩),
        betaPDF_of_pos_lt_one (hr.1.trans_lt hx) h1, hbeta, sub_self, Real.rpow_zero,
        Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast]
      congr 1
      field_simp
    · rw [indicator_of_notMem (s := Ioo r 1) fun h ↦ h1 h.2,
        betaPDF_eq_zero_of_one_le (not_lt.1 h1)]
  have hc : Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * (1 - x) ^ k := by fun_prop
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi hpdf, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioi_self), Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ by
        have : 0 ≤ 1 - x := sub_nonneg.2 hx.2
        positivity)),
    ← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ k), sub_self, integral_pow,
    zero_pow k.succ_ne_zero, sub_zero]
  congr 1
  field_simp

/-- **The measure of a cap**: in complex dimension `n`, for a unit vector `η` and `0 ≤ r < 1`,
`σ {ζ | r < |⟨η, ζ⟩|²} = (1 - r)^(n - 1)`. -/
theorem uniformSphereMeasure_real_setOf_lt_norm_inner_sq (η : sphere (0 : E) 1) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (uniformSphereMeasure E).real {ζ | r < ‖⟪(η : E), (ζ : E)⟫_ℂ‖ ^ 2} =
      (1 - r) ^ (Module.finrank ℂ E - 1) := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have hη0 : (η : E) ≠ 0 := ne_zero_of_mem_unit_sphere η
  have : Nontrivial E := ⟨⟨η, 0, hη0⟩⟩
  rcases le_or_gt 2 (Module.finrank ℂ E) with hE | hE
  · have hm : Measurable fun ζ : sphere (0 : E) 1 ↦ ‖⟪(η : E), (ζ : E)⟫_ℂ‖ ^ 2 := by fun_prop
    have h := Measure.map_apply (μ := uniformSphereMeasure E) hm (measurableSet_Ioi (a := r))
    rw [map_norm_inner_sq_uniformSphereMeasure η hE,
      betaMeasure_one_Ioi (by omega) ⟨hr₀, hr₁.le⟩] at h
    change _ = uniformSphereMeasure E {ζ | r < ‖⟪(η : E), (ζ : E)⟫_ℂ‖ ^ 2} at h
    rw [measureReal_def, ← h, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hr₁.le) _)]
  -- on a line every point of the sphere is a multiple of `η`
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
  have h1 : Module.finrank ℂ E = 1 := by omega
  have hu : {ζ : sphere (0 : E) 1 | r < ‖⟪(η : E), (ζ : E)⟫_ℂ‖ ^ 2} = univ := by
    refine eq_univ_of_forall fun ζ ↦ ?_
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (η : E) hη0).1 h1 ζ
    have hηn : ‖(η : E)‖ = 1 := norm_eq_of_mem_sphere η
    have hζ : ‖(ζ : E)‖ = 1 := norm_eq_of_mem_sphere ζ
    have hcn : ‖c‖ = 1 := by rwa [← hc, norm_smul, hηn, mul_one] at hζ
    simp only [mem_ofPred_eq, ← hc, inner_smul_right, norm_mul, hcn, inner_self_eq_norm_sq_to_K,
      hηn]
    simpa using hr₁
  rw [hu, h1]
  simp

end AnalysisToolkit
