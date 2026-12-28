/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.SmoothApprox
public import AnalysisToolkit.Manifold.Spectral.Laplace

/-!
# Finite propagation speed

Finite propagation speed of `cos (t √(-Δ))` on a compact Riemannian manifold without boundary, by
the energy method: there is `c > 0` such that `∑ cos (t λ_i) f̂_i v̂_i = 0` if `c |t| < r` and the
supports of `f` and `v` are `r` apart.

## Main results

* `SpectralSystem.IsLaplace.energy_le`: the energy estimate.
* `SpectralSystem.IsLaplace.exists_hasPropagation`.

## Implementation notes

* The energy `∫ θ(ψ - at) (u_t² + |∇u|²)` is differentiated under the integral sign. The sign of the
  derivative is a separate lemma, `integral_energyDeriv_nonpos`, stated for general functions
  `w = u_t`, `u`, `Δu`.
* The speed obtained is the gradient bound of `exists_contMDiff_norm_mgradient_le_of_lipschitzWith`,
  not the optimal speed `1`.

**Provenance.** Second part of `BeurlingLandau/Manifold/Propagation.lean` of MR2956935 (same author,
Apache-2.0); long proofs divided.
-/

public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- If `|⟨Ψ, V⟩| ≤ a |V|` then `a (w² + |V|²) + 2 w ⟨Ψ, V⟩ ≥ 0`, with `n = |V|`. -/
private theorem nonneg_mul_sq_add_sq_add {a w n R : ℝ} (ha : 0 ≤ a) (hR : |R| ≤ a * n) :
    0 ≤ a * (w ^ 2 + n ^ 2) + 2 * w * R := by
  have h3 : |w * R| ≤ |w| * (a * n) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  have h4 := mul_nonneg ha (sq_nonneg (|w| - n))
  have h5 := neg_abs_le (w * R)
  rw [sub_sq, sq_abs] at h4
  linarith

/-- Green's formula with the cut-off `χ = θ (ψ - β)`:
`∫ χ w Δu = -∫ (χ ⟨∇w, ∇u⟩ + w θ'(ψ - β) ⟨∇ψ, ∇u⟩)`. -/
private theorem integral_cutoff_mul_laplaceBeltrami {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {w u : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (β : ℝ) :
    ∫ x, θ (ψ x - β) * w x * laplaceBeltrami I u x ∂riemannianVolume I M =
      -∫ x, (θ (ψ x - β) * inner ℝ (mgradient I w x) (mgradient I u x) +
        w x * deriv θ (ψ x - β) * inner ℝ (mgradient I ψ x) (mgradient I u x))
        ∂riemannianVolume I M := by
  set χ : M → ℝ := fun x ↦ θ (ψ x - β)
  have hχ1 : ContMDiff I 𝓘(ℝ) 1 χ :=
    ((hθ.comp (contDiff_id.sub contDiff_const)).contMDiff.comp hψ).of_le (by simp)
  have hgχ : ∀ x, mgradient I χ x = deriv θ (ψ x - β) • mgradient I ψ x := fun x ↦
    mgradient_comp_hasDerivAt (g := fun y ↦ θ (y - β)) (f := ψ)
      (((hθ.differentiable (by simp)) (ψ x - β)).hasDerivAt.comp_sub_const (ψ x) β)
      ((hψ x).mdifferentiableAt (by simp))
  have hgreen := integral_mul_laplaceBeltrami (I := I) (f := χ * w) (g := u)
    (hχ1.mul hw) (HasCompactSupport.of_compactSpace _) hu
  have hprod : ∀ x, inner ℝ (mgradient I (χ * w) x) (mgradient I u x) =
      χ x * inner ℝ (mgradient I w x) (mgradient I u x) +
        w x * deriv θ (ψ x - β) * inner ℝ (mgradient I ψ x) (mgradient I u x) := by
    intro x
    rw [mgradient_mul_apply ((hχ1 x).mdifferentiableAt one_ne_zero)
      ((hw x).mdifferentiableAt one_ne_zero), hgχ, inner_add_left]
    simp only [real_inner_smul_left, mul_assoc]
  simp only [hprod, Pi.mul_apply] at hgreen
  exact hgreen

/-- The sign of the derivative of the energy: Green's formula and `|⟨∇ψ, ∇u⟩| ≤ a |∇u|`. -/
private theorem integral_energyDeriv_nonpos {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ}
    (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ)
    {w u L : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hΔu : ∀ x, laplaceBeltrami I u x = L x) (β : ℝ) :
    ∫ x, (deriv θ (ψ x - β) * (-a) * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) +
      θ (ψ x - β) * (2 * w x * L x + 2 * inner ℝ (mgradient I w x) (mgradient I u x)))
      ∂riemannianVolume I M ≤ 0 := by
  let μ := riemannianVolume I M
  set χ : M → ℝ := fun x ↦ θ (ψ x - β)
  set χ' : M → ℝ := fun x ↦ deriv θ (ψ x - β)
  set P : M → ℝ := fun x ↦ inner ℝ (mgradient I w x) (mgradient I u x)
  set R : M → ℝ := fun x ↦ inner ℝ (mgradient I ψ x) (mgradient I u x)
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le one_le_two
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
  have hgreen : ∫ x, χ x * w x * L x ∂μ = -∫ x, (χ x * P x + w x * χ' x * R x) ∂μ := by
    simp only [← hΔu]
    exact integral_cutoff_mul_laplaceBeltrami hψ hθ hw hu β
  have hχc : Continuous χ := hθ.continuous.comp (hψ.continuous.sub continuous_const)
  have hχ'c : Continuous χ' :=
    (hθ.continuous_deriv (WithTop.coe_le_coe.2 le_top)).comp
      (hψ.continuous.sub continuous_const)
  have hwc : Continuous w := hw.continuous
  have hLc : Continuous L := by
    rw [← funext hΔu]
    exact continuous_laplaceBeltrami hu
  have hQc : Continuous fun x ↦ ‖mgradient I u x‖ ^ 2 := continuous_norm_sq_mgradient hu1
  have hPc : Continuous P := continuous_inner_mgradient hw hu1
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun x ↦ χ x * w x * L x) μ := hint _ ((hχc.mul hwc).mul hLc)
  have i2 : Integrable (fun x ↦ χ x * P x + w x * χ' x * R x) μ :=
    hint _ ((hχc.mul hPc).add ((hwc.mul hχ'c).mul (continuous_inner_mgradient hψ1 hu1)))
  set N : M → ℝ := fun x ↦
    -(χ' x * (a * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) + 2 * w x * R x)) with hNdef
  have iN : Integrable N μ := hint _ (hχ'c.mul
    ((continuous_const.mul ((hwc.pow 2).add hQc)).add
    ((continuous_const.mul hwc).mul (continuous_inner_mgradient hψ1 hu1)))).neg
  have hsplit : ∀ x, χ' x * (-a) * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) +
      χ x * (2 * w x * L x + 2 * P x) = N x + (2 * (χ x * w x * L x) +
      2 * (χ x * P x + w x * χ' x * R x)) := by
    intro x
    simp only [hNdef]
    ring
  have hzero : ∫ x, (2 * (χ x * w x * L x) + 2 * (χ x * P x + w x * χ' x * R x)) ∂μ = 0 := by
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
      integral_const_mul, hgreen]
    ring
  rw [integral_congr_ae (ae_of_all _ hsplit),
    integral_add iN (by exact (i1.const_mul 2).add (i2.const_mul 2)), hzero, add_zero]
  refine integral_nonpos fun x ↦ ?_
  have hχ'0 : 0 ≤ χ' x := hθm.deriv_nonneg
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha x)
  have hR : |R x| ≤ a * ‖mgradient I u x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
  have hkey : 0 ≤ a * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) + 2 * w x * R x :=
    nonneg_mul_sq_add_sq_add ha0 hR
  exact neg_nonpos.2 (mul_nonneg hχ'0 hkey)

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- The primitive of `s ↦ cos (s l)` that vanishes at `0`. -/
private noncomputable def cosPrimitive (l s : ℝ) : ℝ := if l = 0 then s else Real.sin (s * l) / l

/-- The derivative of `cosPrimitive`. -/
private theorem hasDerivAt_cosPrimitive (l s : ℝ) :
    HasDerivAt (cosPrimitive l) (Real.cos (s * l)) s := by
  unfold cosPrimitive
  by_cases hl : l = 0
  · simp only [hl, ite_true, mul_zero, Real.cos_zero]
    exact hasDerivAt_id' s
  · simp only [ite_eq_right hl]
    have := (((hasDerivAt_id' s).mul_const l).sin).div_const l
    rwa [one_mul, mul_div_cancel_right₀ _ hl] at this

/-- `cosPrimitive` vanishes at `0`. -/
private theorem cosPrimitive_zero (l : ℝ) : cosPrimitive l 0 = 0 := by simp [cosPrimitive]

/-- The derivative of `s ↦ cos (s l)` is `-l²` times the primitive of the cosine. -/
private theorem hasDerivAt_cos_mul (l s : ℝ) :
    HasDerivAt (fun τ ↦ Real.cos (τ * l)) (-l ^ 2 * cosPrimitive l s) s := by
  refine (((hasDerivAt_id' s).mul_const l).cos).congr_deriv ?_
  unfold cosPrimitive
  by_cases hl : l = 0
  · simp [hl]
  · simp only [ite_eq_right hl]
    field_simp

/-- The energy does not increase: the integral of its derivative, for the finite sums of
eigenfunctions with coefficients `d` and `e`, is nonpositive. -/
private theorem integral_energyDeriv_sum_nonpos (h : S.IsLaplace I) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ} (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (F : Finset S.ι) (d e : S.ι → ℝ) (β : ℝ) :
    ∫ x, (deriv θ (ψ x - β) * (-a) * ((∑ i ∈ F, d i * S.φ i x) ^ 2 +
        ‖∑ i ∈ F, e i • mgradient I (S.φ i) x‖ ^ 2) +
      θ (ψ x - β) * (2 * (∑ i ∈ F, d i * S.φ i x) *
          (∑ i ∈ F, e i * (-S.freq i ^ 2) * S.φ i x) +
        2 * inner ℝ (∑ i ∈ F, d i • mgradient I (S.φ i) x)
          (∑ i ∈ F, e i • mgradient I (S.φ i) x))) ∂riemannianVolume I M ≤ 0 := by
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 (S.φ i) := fun i ↦ (h.contMDiff i).of_le (by simp)
  have h2 : ∀ i, ContMDiff I 𝓘(ℝ) 2 (S.φ i) := fun i ↦
    (h.contMDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  set u : M → ℝ := fun x ↦ ∑ i ∈ F, e i * S.φ i x with hudef
  set w : M → ℝ := fun x ↦ ∑ i ∈ F, d i * S.φ i x
  have hws : ContMDiff I 𝓘(ℝ) 1 w :=
    contMDiff_finsetSum fun i _ ↦ (contMDiff_const (c := d i)).mul (h1 i)
  have hus : ContMDiff I 𝓘(ℝ) 2 u :=
    contMDiff_finsetSum fun i _ ↦ (contMDiff_const (c := e i)).mul (h2 i)
  have hΔu : ∀ x, laplaceBeltrami I u x = ∑ i ∈ F, e i * (-S.freq i ^ 2) * S.φ i x := by
    intro x
    rw [hudef, h.laplaceBeltrami_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad : ∀ (b : S.ι → ℝ) x, mgradient I (fun y ↦ ∑ i ∈ F, b i * S.φ i y) x =
      ∑ i ∈ F, b i • mgradient I (S.φ i) x := fun b x ↦
    mgradient_sum_mul F b fun i _ ↦ (h1 i x).mdifferentiableAt one_ne_zero
  have eu : ∀ x, mgradient I u x = ∑ i ∈ F, e i • mgradient I (S.φ i) x := hgrad e
  have ew : ∀ x, mgradient I w x = ∑ i ∈ F, d i • mgradient I (S.φ i) x := hgrad d
  have key := integral_energyDeriv_nonpos hψ ha hθ hθm hws hus hΔu β
  simp only [eu, ew] at key
  exact key

omit [T2Space M] in
/-- The inner product of the gradients of two finite sums of eigenfunctions whose coefficients
depend continuously on the time is continuous in time and space. -/
private theorem continuous_inner_sum_mgradient (h : S.IsLaplace I) (F : Finset S.ι)
    {a b : ℝ → S.ι → ℝ} (ha : ∀ i, Continuous fun s ↦ a s i)
    (hb : ∀ i, Continuous fun s ↦ b s i) :
    Continuous fun p : ℝ × M ↦ inner ℝ (∑ i ∈ F, a p.1 i • mgradient I (S.φ i) p.2)
      (∑ i ∈ F, b p.1 i • mgradient I (S.φ i) p.2) := by
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 (S.φ i) := fun i ↦ (h.contMDiff i).of_le (by simp)
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact continuous_finsetSum F fun i _ ↦ continuous_finsetSum F fun j _ ↦
    ((hb i).comp continuous_fst).mul (((ha j).comp continuous_fst).mul
      ((continuous_inner_mgradient (h1 j) (h1 i)).comp continuous_snd))

/-- Differentiation in time of the energy `∫ θ(ψ - at) (w² + Q)`, where `∂_t w = L` and
`∂_t Q = 2P`. -/
private theorem hasDerivAt_weighted_energy {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {ψ : X → ℝ}
    (hψ : Continuous ψ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (a : ℝ) {w L Q P : ℝ → X → ℝ}
    (hw : Continuous fun p : ℝ × X ↦ w p.1 p.2) (hL : Continuous fun p : ℝ × X ↦ L p.1 p.2)
    (hQ : Continuous fun p : ℝ × X ↦ Q p.1 p.2) (hP : Continuous fun p : ℝ × X ↦ P p.1 p.2)
    (hwd : ∀ s x, HasDerivAt (fun τ ↦ w τ x) (L s x) s)
    (hQd : ∀ s x, HasDerivAt (fun τ ↦ Q τ x) (2 * P s x) s) (s : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, θ (ψ x - a * s) * (w s x ^ 2 + Q s x) ∂μ)
      (∫ x, (deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
        θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x)) ∂μ) s := by
  have hθc : Continuous θ := hθ.continuous
  have hθ' : Continuous (deriv θ) := hθ.continuous_deriv (WithTop.coe_le_coe.2 le_top)
  have harg : Continuous fun p : ℝ × X ↦ ψ p.2 - a * p.1 :=
    (hψ.comp continuous_snd).sub (continuous_const.mul continuous_fst)
  have hE : Continuous fun p : ℝ × X ↦ θ (ψ p.2 - a * p.1) * (w p.1 p.2 ^ 2 + Q p.1 p.2) :=
    (hθc.comp harg).mul ((hw.pow 2).add hQ)
  refine hasDerivAt_integral_of_compactSpace μ
    (F := fun s x ↦ θ (ψ x - a * s) * (w s x ^ 2 + Q s x))
    (F' := fun s x ↦ deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
      θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x))
    Filter.univ_mem (fun t _ ↦ hE.comp (Continuous.prodMk_right t))
    (Continuous.continuousOn ?_) fun s _ x ↦ ?_
  · exact (((hθ'.comp harg).mul continuous_const).mul ((hw.pow 2).add hQ)).add
      ((hθc.comp harg).mul (((continuous_const.mul hw).mul hL).add (continuous_const.mul hP)))
  · have harg : HasDerivAt (fun τ ↦ ψ x - a * τ) (-a) s := by
      simpa using ((hasDerivAt_id' s).const_mul a).const_sub (ψ x)
    have hθa := ((hθ.differentiable (by simp) (ψ x - a * s)).hasDerivAt).comp s harg
    have hw2 := ((hwd s x).fun_pow 2).add (hQd s x)
    refine (hθa.mul hw2).congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]

/-- The energy `∫ θ(ψ - a s) (w² + |∇u|²)` of `w(s) = ∑ c_i cos (s λ_i) φ_i`, `∂_s u = w`,
`u(0) = 0`, is nonincreasing in `s`. -/
private theorem antitone_energy (h : S.IsLaplace I) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ} (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (F : Finset S.ι) (c : S.ι → ℝ) :
    Antitone fun s ↦ ∫ x, θ (ψ x - a * s) *
      ((∑ i ∈ F, c i * Real.cos (s * S.freq i) * S.φ i x) ^ 2 +
        ‖∑ i ∈ F, (c i * cosPrimitive (S.freq i) s) • mgradient I (S.φ i) x‖ ^ 2)
      ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  set σ : S.ι → ℝ → ℝ := fun i ↦ cosPrimitive (S.freq i)
  have hσ : ∀ i s, HasDerivAt (σ i) (Real.cos (s * S.freq i)) s := fun i s ↦
    hasDerivAt_cosPrimitive _ s
  have hσc : ∀ i, Continuous (σ i) := fun i ↦
    continuous_iff_continuousAt.2 fun s ↦ (hσ i s).continuousAt
  -- `w = ∂_t u`, `L = Δ u`, `Q = |∇u|²`, `P = ⟨∇u_t, ∇u⟩`
  set w : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, c i * Real.cos (s * S.freq i) * S.φ i x
  set L : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, (c i * σ i s) * (-S.freq i ^ 2) * S.φ i x
  set V : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * σ i s) • mgradient I (S.φ i) x with hVdef
  set W : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * Real.cos (s * S.freq i)) • mgradient I (S.φ i) x
  set Q : ℝ → M → ℝ := fun s x ↦ ‖V s x‖ ^ 2 with hQdef
  set P : ℝ → M → ℝ := fun s x ↦ inner ℝ (W s x) (V s x)
  have hQd : ∀ s x, HasDerivAt (fun τ ↦ Q τ x) (2 * P s x) s := by
    intro s x
    have hV : HasDerivAt (fun τ ↦ V τ x) (W s x) s :=
      HasDerivAt.fun_sum fun i _ ↦ ((hσ i s).const_mul (c i)).smul_const _
    refine hV.norm_sq.congr_deriv ?_
    rw [real_inner_comm]
  have hwd : ∀ s x, HasDerivAt (fun τ ↦ w τ x) (L s x) s := fun s x ↦
    (HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_cos_mul (S.freq i) s).const_mul (c i)).mul_const (S.φ i x)).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  -- continuity
  have hcosc : ∀ i, Continuous fun s ↦ c i * Real.cos (s * S.freq i) := fun i ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hσc' : ∀ i, Continuous fun s ↦ c i * σ i s := fun i ↦ continuous_const.mul (hσc i)
  have hφc : ∀ i, Continuous fun p : ℝ × M ↦ S.φ i p.2 := fun i ↦
    (S.continuous_φ i).comp continuous_snd
  have hwc : Continuous fun p : ℝ × M ↦ w p.1 p.2 :=
    continuous_finsetSum F fun i _ ↦ ((hcosc i).comp continuous_fst).mul (hφc i)
  have hLc : Continuous fun p : ℝ × M ↦ L p.1 p.2 :=
    continuous_finsetSum F fun i _ ↦
      (((hσc' i).comp continuous_fst).mul continuous_const).mul (hφc i)
  have hQc : Continuous fun p : ℝ × M ↦ Q p.1 p.2 := by
    simp only [hQdef, hVdef, ← real_inner_self_eq_norm_sq]
    exact continuous_inner_sum_mgradient h F hσc' hσc'
  have hPc : Continuous fun p : ℝ × M ↦ P p.1 p.2 :=
    continuous_inner_sum_mgradient h F hcosc hσc'
  -- the energy and its derivative
  set 𝓔 : ℝ → ℝ := fun s ↦ ∫ x, θ (ψ x - a * s) * (w s x ^ 2 + Q s x) ∂μ
  set D : ℝ → M → ℝ := fun s x ↦ deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
    θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x)
  have h𝓔d : ∀ s, HasDerivAt 𝓔 (∫ x, D s x ∂μ) s :=
    hasDerivAt_weighted_energy μ hψ.continuous hθ a hwc hLc hQc hPc hwd hQd
  have hD : ∀ s, ∫ x, D s x ∂μ ≤ 0 := fun s ↦
    integral_energyDeriv_sum_nonpos h hψ ha hθ hθm F (fun i ↦ c i * Real.cos (s * S.freq i))
      (fun i ↦ c i * σ i s) (a * s)
  exact antitone_of_hasDerivAt_nonpos h𝓔d fun s ↦ hD s

/-- The energy estimate: if `ψ` is smooth with `‖∇ψ‖ ≤ a` and `θ ≥ 0` is smooth and nondecreasing,
then for `w(t) = ∑ c_i cos (t λ_i) φ_i` (a finite sum) and `t ≥ 0`,
`∫ θ(ψ - a t) w(t)² ≤ ∫ θ(ψ) w(0)²`. -/
theorem SpectralSystem.IsLaplace.energy_le (h : S.IsLaplace I) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ} (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (hθ0 : ∀ x, 0 ≤ θ x)
    (F : Finset S.ι) (c : S.ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, θ (ψ x - a * t) * (∑ i ∈ F,
      c i * Real.cos (t * S.freq i) * S.φ i x) ^ 2 ∂riemannianVolume I M ≤
      ∫ x, θ (ψ x) * (∑ i ∈ F, c i * S.φ i x) ^ 2 ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  let μ := riemannianVolume I M
  set w : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, c i * Real.cos (s * S.freq i) * S.φ i x with hwdef
  set V : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * cosPrimitive (S.freq i) s) • mgradient I (S.φ i) x with hVdef
  set Q : ℝ → M → ℝ := fun s x ↦ ‖V s x‖ ^ 2 with hQdef
  set 𝓔 : ℝ → ℝ := fun s ↦ ∫ x, θ (ψ x - a * s) * (w s x ^ 2 + Q s x) ∂μ with h𝓔
  have hmono : 𝓔 t ≤ 𝓔 0 := antitone_energy h hψ ha hθ hθm F c ht
  have hQ0 : ∀ x, Q 0 x = 0 := fun x ↦ by simp [hQdef, hVdef, cosPrimitive_zero]
  have hw0 : ∀ x, w 0 x = ∑ i ∈ F, c i * S.φ i x := fun x ↦ by simp [hwdef]
  have h0 : 𝓔 0 = ∫ x, θ (ψ x) * (∑ i ∈ F, c i * S.φ i x) ^ 2 ∂μ := by
    simp only [h𝓔, hQ0, hw0, mul_zero, sub_zero, add_zero]
  refine le_trans ?_ (hmono.trans_eq h0)
  have hwt : Continuous (w t) := continuous_finsetSum F fun i _ ↦
    continuous_const.mul (S.continuous_φ i)
  have hQt : Continuous (Q t) := by
    simp only [hQdef, hVdef, ← real_inner_self_eq_norm_sq]
    exact (continuous_inner_sum_mgradient h F
      (a := fun _ i ↦ c i * cosPrimitive (S.freq i) t)
      (b := fun _ i ↦ c i * cosPrimitive (S.freq i) t)
      (fun _ ↦ continuous_const) fun _ ↦ continuous_const).comp (Continuous.prodMk_right (0 : ℝ))
  have hθt : Continuous fun x ↦ θ (ψ x - a * t) :=
    hθ.continuous.comp (hψ.continuous.sub continuous_const)
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (hint _ (hθt.mul (hwt.pow 2)))
    (hint _ (hθt.mul ((hwt.pow 2).add hQt))) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hθ0 _)

/-- The error of a partial sum of the expansion of `f`, as in Bessel's identity. -/
private theorem integral_sq_partialSum_sub {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (S : SpectralSystem X μ) {f : X → ℝ} (hf : MemLp f 2 μ)
    (F : Finset S.ι) :
    ∫ x, ((∑ i ∈ F, S.coef f i * S.φ i x) - f x) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, S.coef f i ^ 2 := by
  set g : X → ℝ := fun x ↦ ∑ i ∈ F, S.coef f i * S.φ i x
  have hg : MemLp g 2 μ := memLp_finsetSum F fun i _ ↦ (SpectralSystem.memLp_φ i).const_mul _
  have hcross : ∫ x, g x * f x ∂μ = ∑ i ∈ F, S.coef f i ^ 2 := by
    rw [S.integral_sum_mul_eq_sum_coef F _ fun i _ ↦ SpectralSystem.integrable_mul_φ hf i]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have e : ∀ x, (g x - f x) ^ 2 = g x ^ 2 - 2 * (g x * f x) + f x ^ 2 := fun x ↦ by ring
  have i2 : Integrable (fun x ↦ g x * f x) μ := hg.integrable_mul hf
  have i3 : Integrable (fun x ↦ g x ^ 2 - 2 * (g x * f x)) μ :=
    hg.integrable_sq.sub (i2.const_mul 2)
  rw [integral_congr_ae (ae_of_all _ e), integral_add i3 hf.integrable_sq,
    integral_sub hg.integrable_sq (i2.const_mul 2), integral_const_mul, S.integral_sq_sum, hcross]
  ring

/-- If `|d| ≤ (q⁻¹ e + q V) / 2` for all `q > 0` and `e` tends to `0`, then so does `d`. -/
private theorem tendsto_zero_of_forall_abs_le {α : Type*} {l : Filter α} {d e : α → ℝ} {V : ℝ}
    (hV : 0 ≤ V) (he : Tendsto e l (𝓝 0))
    (h : ∀ q : ℝ, 0 < q → ∀ i, |d i| ≤ (q⁻¹ * e i + q * V) / 2) : Tendsto d l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set q : ℝ := ε / (V + 1) with hqdef
  have hq : 0 < q := div_pos hε (by linarith)
  have hqV : q * V ≤ ε := by
    rw [hqdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  filter_upwards [he.eventually_lt_const (mul_pos hq hε)] with i hi
  rw [Real.dist_eq, sub_zero]
  have h1 : q⁻¹ * e i < ε := (inv_mul_lt_iff₀ hq).2 hi
  exact (h q hq i).trans_lt (by linarith)

/-- A weighted Young inequality: if the weight `χ ≥ 0` is `1` where `v ≠ 0`, then
`|∫ w v| ≤ (q⁻¹ ∫ χ w² + q ∫ v²) / 2`. -/
private theorem abs_integral_mul_le_of_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {χ w v : X → ℝ} (hw : Integrable (fun x ↦ χ x * w x ^ 2) μ) (hv : MemLp v 2 μ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, v x ≠ 0 → χ x = 1) {q : ℝ} (hq : 0 < q) :
    |∫ x, w x * v x ∂μ| ≤ (q⁻¹ * ∫ x, χ x * w x ^ 2 ∂μ + q * ∫ x, v x ^ 2 ∂μ) / 2 := by
  have i1 : Integrable (fun x ↦ q⁻¹ * (χ x * w x ^ 2)) μ := hw.const_mul _
  have i2 : Integrable (fun x ↦ q * v x ^ 2) μ := hv.integrable_sq.const_mul _
  have hle : ∀ x, ‖w x * v x‖ ≤ (q⁻¹ * (χ x * w x ^ 2) + q * v x ^ 2) / 2 := by
    intro x
    by_cases hx : v x = 0
    · rw [hx, mul_zero, norm_zero]
      have := mul_nonneg (inv_nonneg.2 hq.le) (mul_nonneg (hχ0 x) (sq_nonneg (w x)))
      positivity
    · rw [hχ1 x hx, one_mul, Real.norm_eq_abs, abs_mul, le_div_iff₀ two_pos]
      have h1 := mul_nonneg (inv_nonneg.2 hq.le) (sq_nonneg (|w x| - q * |v x|))
      have h2 : q⁻¹ * (|w x| - q * |v x|) ^ 2 =
          q⁻¹ * w x ^ 2 + q * v x ^ 2 - |w x| * |v x| * 2 := by
        rw [← sq_abs (w x), ← sq_abs (v x)]
        field_simp
        ring
      linarith
  have i3 : Integrable (fun x ↦ (q⁻¹ * (χ x * w x ^ 2) + q * v x ^ 2) / 2) μ :=
    (i1.add i2).div_const 2
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 (ae_of_all _ hle)).trans_eq ?_
  rw [integral_div, integral_add i1 i2, integral_const_mul, integral_const_mul]

omit [I.Boundaryless] in
/-- A smooth cut-off `θ ∘ ψ` adapted to the distance to a set `A`, with `‖∇ψ‖ ≤ C`: it vanishes on
`A`, and `θ (ψ - b) = 1` where the distance to `A` is at least `b + 3δ`. -/
private theorem exists_cutoff_of_smooth_approx {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {C : ℝ}
    (happ : ∀ f : M → ℝ, LipschitzWith 1 f → ∀ δ : ℝ, 0 < δ →
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, |ψ x - f x| ≤ δ) ∧ ∀ x, ‖mgradient I ψ x‖ ≤ C)
    (A : Set M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : M → ℝ) (θ : ℝ → ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, ‖mgradient I ψ x‖ ≤ C) ∧
      ContDiff ℝ ∞ θ ∧ Monotone θ ∧ (∀ y, 0 ≤ θ y) ∧ (∀ y, θ y ≤ 1) ∧
      (∀ x ∈ A, θ (ψ x) = 0) ∧ ∀ x b, b + 3 * δ ≤ Metric.infDist x A → θ (ψ x - b) = 1 := by
  obtain ⟨ψ₀, hψ₀, happrox, hgrad⟩ :=
    happ (fun x ↦ Metric.infDist x A) (Metric.lipschitz_infDist_pt A) δ hδ
  refine ⟨fun x ↦ ψ₀ x - δ, fun y ↦ Real.smoothTransition (y / δ), hψ₀.sub contMDiff_const,
    fun x ↦ ?_, Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ),
    fun a b hab ↦ Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hδ.le),
    fun y ↦ Real.smoothTransition.nonneg _, fun y ↦ Real.smoothTransition.le_one _,
    fun x hx ↦ ?_, fun x b hb ↦ ?_⟩
  · rw [mgradient_sub_const]
    exact hgrad x
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
    have := (abs_le.1 (happrox x)).2
    rw [Metric.infDist_zero_of_mem hx] at this
    linarith
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)
    have h1 := (abs_le.1 (happrox x)).1
    linarith

/-- A product of two square summable families and a bounded one is summable. -/
private theorem summable_mul_mul_of_abs_le_one {ι : Type*} {c a b : ι → ℝ}
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) (hc : ∀ i, |c i| ≤ 1) :
    Summable fun i ↦ c i * a i * b i := by
  refine Summable.of_norm_bounded ((ha.add hb).div_const 2) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |c i| * |a i| * |b i| ≤ |a i| * |b i| :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hc i)) (abs_nonneg _)
  have h2 := two_mul_le_add_sq (|a i|) (|b i|)
  rw [sq_abs, sq_abs] at h2
  linarith

/-- If the cut-off `θ ∘ ψ` vanishes where `f ≠ 0`, the energy outside `θ (ψ - a s)` of the
partial sums of `cos (s √(-Δ)) f` tends to zero. -/
private theorem tendsto_integral_cutoff_energy (h : S.IsLaplace I) {f : M → ℝ}
    (hf : MemLp f 2 (riemannianVolume I M)) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ}
    (hψa : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ)
    (hθ0 : ∀ y, 0 ≤ θ y) (hθ1 : ∀ y, θ y ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hθf : ∀ x, f x ≠ 0 → θ (ψ x) = 0) :
    Tendsto (fun F : Finset S.ι ↦ ∫ x, θ (ψ x - a * s) *
      (∑ i ∈ F, S.coef f i * Real.cos (s * S.freq i) * S.φ i x) ^ 2 ∂riemannianVolume I M)
      atTop (𝓝 0) := by
  have he0 : ∀ F : Finset S.ι, 0 ≤ ∫ x, θ (ψ x - a * s) *
      (∑ i ∈ F, S.coef f i * Real.cos (s * S.freq i) * S.φ i x) ^ 2 ∂riemannianVolume I M :=
    fun F ↦ integral_nonneg fun x ↦ mul_nonneg (hθ0 _) (sq_nonneg _)
  have hele : ∀ F : Finset S.ι, ∫ x, θ (ψ x - a * s) *
      (∑ i ∈ F, S.coef f i * Real.cos (s * S.freq i) * S.φ i x) ^ 2 ∂riemannianVolume I M ≤
      (∫ x, f x ^ 2 ∂riemannianVolume I M) - ∑ i ∈ F, S.coef f i ^ 2 := by
    intro F
    refine (h.energy_le hψ hψa hθ hθm hθ0 F (S.coef f) hs).trans ?_
    rw [← integral_sq_partialSum_sub S hf F]
    have hSfc : Continuous fun x ↦ ∑ i ∈ F, S.coef f i * S.φ i x :=
      continuous_finsetSum F fun i _ ↦ continuous_const.mul (S.continuous_φ i)
    have hle : ∀ x, θ (ψ x) * (∑ i ∈ F, S.coef f i * S.φ i x) ^ 2 ≤
        ((∑ i ∈ F, S.coef f i * S.φ i x) - f x) ^ 2 := by
      intro x
      by_cases hx : f x = 0
      · rw [hx, sub_zero]
        exact mul_le_of_le_one_left (sq_nonneg _) (hθ1 _)
      · rw [hθf x hx, zero_mul]
        exact sq_nonneg _
    have hi := ((hθ.continuous.comp hψ.continuous).mul
      (hSfc.pow 2)).integrable_of_hasCompactSupport (μ := riemannianVolume I M)
      (HasCompactSupport.of_compactSpace _)
    exact integral_mono hi ((hSfc.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).sub hf).integrable_sq hle
  have h1 : Tendsto (fun F : Finset S.ι ↦ ∑ i ∈ F, S.coef f i ^ 2) atTop
      (𝓝 (∫ x, f x ^ 2 ∂riemannianVolume I M)) := h.complete f hf
  have hsub := h1.const_sub (∫ x, f x ^ 2 ∂riemannianVolume I M)
  rw [sub_self] at hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub he0 hele

/-- The vanishing of `∑ cos (s λ_i) f̂_i v̂_i` when a cut-off `θ ∘ (ψ - a s)` separates the
supports of `f` and `v`. -/
private theorem hasSum_cos_mul_coef_zero (h : S.IsLaplace I) {f v : M → ℝ}
    (hf : MemLp f 2 (riemannianVolume I M)) (hv : MemLp v 2 (riemannianVolume I M))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ} (hψa : ∀ x, ‖mgradient I ψ x‖ ≤ a)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (hθ0 : ∀ y, 0 ≤ θ y)
    (hθ1 : ∀ y, θ y ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hθf : ∀ x, f x ≠ 0 → θ (ψ x) = 0)
    (hθv : ∀ x, v x ≠ 0 → θ (ψ x - a * s) = 1) :
    HasSum (fun i ↦ Real.cos (s * S.freq i) * S.coef f i * S.coef v i) 0 := by
  let μ := riemannianVolume I M
  -- the partial sums
  set α : S.ι → ℝ := fun i ↦ S.coef f i
  set b : S.ι → ℝ := fun i ↦ S.coef v i
  set w : Finset S.ι → M → ℝ := fun F x ↦
    ∑ i ∈ F, α i * Real.cos (s * S.freq i) * S.φ i x with hwdef
  have hint : ∀ g : M → ℝ, Continuous g → Integrable g μ := fun g hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcφ : ∀ i, Continuous (S.φ i) := S.continuous_φ
  have hwc : ∀ F, Continuous (w F) := fun F ↦ by simp only [hwdef]; fun_prop
  set e : Finset S.ι → ℝ := fun F ↦ ∫ x, θ (ψ x - a * s) * w F x ^ 2 ∂μ
  have hθt : Continuous fun x ↦ θ (ψ x - a * s) :=
    hθ.continuous.comp (hψ.continuous.sub continuous_const)
  have hetend : Tendsto e atTop (𝓝 0) :=
    tendsto_integral_cutoff_energy h hf hψ hψa hθ hθm hθ0 hθ1 hs hθf
  set V : ℝ := ∫ x, v x ^ 2 ∂μ
  have hV : 0 ≤ V := integral_nonneg fun x ↦ sq_nonneg _
  have hbound : ∀ q : ℝ, 0 < q → ∀ F : Finset S.ι,
      |∑ i ∈ F, Real.cos (s * S.freq i) * α i * b i| ≤ (q⁻¹ * e F + q * V) / 2 := by
    intro q hq F
    have hsumeq : ∑ i ∈ F, Real.cos (s * S.freq i) * α i * b i = ∫ x, w F x * v x ∂μ := by
      rw [S.integral_sum_mul_eq_sum_coef F (fun i ↦ α i * Real.cos (s * S.freq i))
        fun i _ ↦ SpectralSystem.integrable_mul_φ hv i]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * b i) (mul_comm _ _)
    rw [hsumeq]
    exact abs_integral_mul_le_of_cutoff (hint _ (hθt.mul ((hwc F).pow 2))) hv
      (fun x ↦ hθ0 _) hθv hq
  have htend : Tendsto (fun F : Finset S.ι ↦ ∑ i ∈ F, Real.cos (s * S.freq i) * α i * b i)
      atTop (𝓝 0) := tendsto_zero_of_forall_abs_le hV hetend hbound
  have hsummable : Summable fun i ↦ Real.cos (s * S.freq i) * α i * b i :=
    summable_mul_mul_of_abs_le_one (h.complete f hf).summable (h.complete v hv).summable
      fun i ↦ Real.abs_cos_le_one _
  have h0 := tendsto_nhds_unique hsummable.hasSum htend
  exact h0 ▸ hsummable.hasSum

/-- Finite propagation speed for `cos (t √(-Δ))`. -/
theorem SpectralSystem.IsLaplace.exists_hasPropagation {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] {S : SpectralSystem M (riemannianVolume I M)}
    (h : S.IsLaplace I) :
    ∃ c : ℝ, 0 < c ∧ S.HasPropagation c := by
  obtain ⟨C, hC, happ⟩ := exists_contMDiff_norm_mgradient_le_of_lipschitzWith I M
  refine ⟨C, hC, fun f v hf hv t r htr hsep ↦ ?_⟩
  -- the cosine is even
  obtain ⟨s, hs, hsr, hcos⟩ : ∃ s : ℝ, 0 ≤ s ∧ C * s < r ∧
      ∀ i, Real.cos (t * S.freq i) = Real.cos (s * S.freq i) := by
    refine ⟨|t|, abs_nonneg t, htr, fun i ↦ ?_⟩
    rcases abs_choice t with e | e
    · rw [e]
    · rw [e, neg_mul, Real.cos_neg]
  simp only [hcos]
  rcases Set.eq_empty_or_nonempty {x | f x ≠ 0} with hA | hA
  · have hf0 : ∀ x, f x = 0 := fun x ↦ by
      by_contra hx
      exact Set.notMem_empty x (hA ▸ hx)
    simp [SpectralSystem.coef, hf0]
  set A : Set M := {x | f x ≠ 0}
  set δ : ℝ := (r - C * s) / 4 with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  obtain ⟨ψ, θ, hψ, hψa, hθ, hθm, hθ0, hθ1, hθψ, hθψv⟩ :=
    exists_cutoff_of_smooth_approx happ A hδ
  have hθf : ∀ x, f x ≠ 0 → θ (ψ x) = 0 := hθψ
  have hθv : ∀ x, v x ≠ 0 → θ (ψ x - C * s) = 1 := fun x hx ↦
    hθψv x (C * s) ((Metric.le_infDist hA).2 fun y hy ↦ by
      have := hsep y x hy hx
      rw [dist_comm]
      linarith)
  exact (hasSum_cos_mul_coef_zero h hf hv hψ hψa hθ hθm hθ0 hθ1 hs hθf hθv).tsum_eq

end AnalysisToolkit.Spectral
