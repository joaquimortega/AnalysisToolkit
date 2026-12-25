/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Weights, envelopes and Monge–Ampère densities on `ℂⁿ`

Definitions for the convergence of Bergman measures (theorem of Berman, Boucksom and Witt Nyström)
in `ℂⁿ`, in terms of Mathlib only. The names are in the namespace `AnalysisToolkit.Pluripotential`,
because some of them are short (`Rn`, `Cn`, `gram`).

## Conventions

* Weights have the normalization `|p|² e^{-kφ}`, so that the model weight is
  `logWeight z = log (1 + ‖z‖²)`.
* Only Monge–Ampère densities of smooth functions appear:
  `maDensity u = (n! / πⁿ) det (∂²u/∂zᵢ∂z̄ⱼ)`.
  The constant is chosen so that `maDensity logWeight` has integral `1`.
* The envelope is defined with polynomials: `polyEnvelope S φ` is the supremum of
  `m⁻¹ log |p|²`, `deg p ≤ m`, `|p|² ≤ e^{mφ}` on `S`. Because of the square, for `φ = 0` it is
  twice the usual extremal function of `S`.

**Provenance.** `Pluripotential/Defs.lean` of MR4348905 (same author, Apache-2.0), used also in
MR3805019. The definitions are the same; the docstrings are new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

@[expose] public noncomputable section

namespace AnalysisToolkit.Pluripotential

/-- The space `ℝⁿ` with its Euclidean norm. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The space `ℂⁿ` with its Euclidean norm. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-- The inclusion of `ℝⁿ` in `ℂⁿ`. -/
def toCn (x : Rn n) : Cn n := WithLp.toLp 2 fun i ↦ (x i : ℂ)

/-- The value of a polynomial at a point of `ℂⁿ`. -/
def polyEval (p : MvPolynomial (Fin n) ℂ) (z : Cn n) : ℂ := MvPolynomial.eval (fun i ↦ z i) p

/-- The complex Hessian `∂²u / ∂zᵢ∂z̄ⱼ`. -/
def complexHessian (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
  let D (v w : Cn n) : ℂ := (fderiv ℝ (fderiv ℝ u) z v w : ℝ)
  let e (i : Fin n) : Cn n := EuclideanSpace.single i 1
  (D (e i) (e j) + D (Complex.I • e i) (Complex.I • e j) +
    Complex.I * (D (e i) (Complex.I • e j) - D (Complex.I • e i) (e j))) / 4

/-- The weight `log (1 + ‖z‖²)` of the Fubini–Study metric. -/
def logWeight (z : Cn n) : ℝ := Real.log (1 + ‖z‖ ^ 2)

/-- `u` is a smooth plurisubharmonic function on `ℂⁿ`. -/
structure IsSmoothPsh (u : Cn n → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  posSemidef : ∀ z, (complexHessian u z).PosSemidef

/-- The growth at infinity `u ≤ L log (1 + ‖z‖²) + C`. Since `log (1 + ‖z‖²)` is asymptotic to
`2 log ‖z‖`, the usual Lelong class is `L = 1 / 2`; `L = 1` is the growth of the envelopes for the
normalization `|p|² ≤ e^{mφ}`. -/
def HasLogGrowth (L : ℝ) (u : Cn n → ℝ) : Prop := ∃ C : ℝ, ∀ z, u z ≤ L * logWeight z + C

/-- The density `(n! / πⁿ) det (∂²u / ∂zᵢ∂z̄ⱼ)` of the Monge–Ampère measure of a smooth function. -/
def maDensity (u : Cn n → ℝ) (z : Cn n) : ℝ :=
  n.factorial / Real.pi ^ n * (complexHessian u z).det.re

/-- The sub-mean value property on the circles of the complex lines: `u z` is at most the mean of
`u (z + e^{iθ} w)`. It is meant for functions that are integrable on the circles, for instance
continuous ones: the integral of a function that is not integrable is `0` in Lean. -/
def IsSubmean (u : Cn n → ℝ) : Prop :=
  ∀ z w : Cn n,
    u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w)

/-- The class of weights on `ℂⁿ` for which the Bergman measures are computed directly: smooth
plurisubharmonic functions with `(1 + ε) log (1 + ‖z‖²) - C ≤ φ ≤ L log (1 + ‖z‖²) + C`. -/
structure IsGoodWeight (φ : Cn n → ℝ) (ε L : ℝ) : Prop where
  isSmoothPsh : IsSmoothPsh φ
  lower : ∃ C : ℝ, ∀ z, (1 + ε) * logWeight z - C ≤ φ z
  upper : HasLogGrowth L φ

/-- `(m, p)` is a competitor of the envelope of `φ` on `S`: `deg p ≤ m` and `|p|² ≤ e^{mφ}` on
`S`. -/
structure IsCompetitor (S : Set (Cn n)) (φ : Cn n → ℝ) (m : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    Prop where
  one_le : 1 ≤ m
  totalDegree_le : p.totalDegree ≤ m
  sq_norm_le : ∀ w ∈ S, ‖polyEval p w‖ ^ 2 ≤ Real.exp (m * φ w)

/-- The polynomial envelope: the supremum of `m⁻¹ log |p(z)|²` over the competitors with
`p(z) ≠ 0`. For `φ = 0` it is twice the usual extremal function of `S`, because of the square. Where
the supremum is infinite the value in Lean is `0`: for `S = {0}` and `φ = 0` it is the function `0`.
So its continuity alone does not say that the supremum is finite; that is `HasGrowthBound S φ`. -/
def polyEnvelope (S : Set (Cn n)) (φ : Cn n → ℝ) (z : Cn n) : ℝ :=
  sSup {t | ∃ m p, IsCompetitor S φ m p ∧ polyEval p z ≠ 0 ∧
    t = Real.log (‖polyEval p z‖ ^ 2) / m}

/-- The multi-indices of degree at most `k`. -/
abbrev Idx (n k : ℕ) : Type := {s : Fin n → Fin (k + 1) // ∑ i, (s i : ℕ) ≤ k}

/-- The monomial `z ^ s`. -/
def monom {k : ℕ} (s : Idx n k) : MvPolynomial (Fin n) ℂ := ∏ i, MvPolynomial.X i ^ (s.val i : ℕ)

/-- The scalar product `∫ p q̄ e^{-kφ} dν`. -/
def polyInner (ν : Measure (Cn n)) (φ : Cn n → ℝ) (k : ℕ) (p q : MvPolynomial (Fin n) ℂ) : ℂ :=
  ∫ z, polyEval p z * starRingEnd ℂ (polyEval q z) * (Real.exp (-(k * φ z)) : ℂ) ∂ν

/-- `e` is an orthonormal basis of the polynomials of degree at most `k` in `L²(e^{-kφ} ν)`. The
basis has the same index set as the monomials. -/
structure IsPolyONB (ν : Measure (Cn n)) (φ : Cn n → ℝ) (k : ℕ)
    (e : Idx n k → MvPolynomial (Fin n) ℂ) : Prop where
  totalDegree_le : ∀ i, (e i).totalDegree ≤ k
  orthonormal : ∀ i j, polyInner ν φ k (e i) (e j) = if i = j then 1 else 0

/-- The Bergman function `B_k = ∑ |eᵢ|² e^{-kφ}` of an orthonormal basis. It is the diagonal of
the reproducing kernel of the polynomials of degree at most `k` in `L²(e^{-kφ} ν)`; the module
`AnalysisToolkit.Kernels.FiniteDimensional` has the general theory of these kernels. -/
def bergmanFun (φ : Cn n → ℝ) (k : ℕ) (e : Idx n k → MvPolynomial (Fin n) ℂ) (z : Cn n) : ℝ :=
  (∑ i, ‖polyEval (e i) z‖ ^ 2) * Real.exp (-(k * φ z))

/-- The Gram matrix of the monomials in `L²(e^{-kφ} ν)`. -/
def gram (ν : Measure (Cn n)) (φ : Cn n → ℝ) (k : ℕ) : Matrix (Idx n k) (Idx n k) ℂ :=
  fun s t ↦ polyInner ν φ k (monom t) (monom s)

/-- `L_k(ν, φ) = -(k N_k)⁻¹ log det` of the Gram matrix. -/
def logGram (ν : Measure (Cn n)) (φ : Cn n → ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) * Fintype.card (Idx n k))⁻¹ * Real.log (gram ν φ k).det.re

/-- All the polynomials of degree at most `k` are square integrable for the weight `e^{-kφ}`, and
the norm is not zero for `p ≠ 0`. The second condition is enough: `IsAdmissible.of_pos`. -/
structure IsAdmissible (ν : Measure (Cn n)) (φ : Cn n → ℝ) (k : ℕ) : Prop where
  integrable : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
    Integrable (fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) ν
  pos : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → p ≠ 0 →
    0 < ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν

end AnalysisToolkit.Pluripotential
