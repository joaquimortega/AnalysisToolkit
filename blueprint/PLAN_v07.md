# Plan of v0.7.0

Same rules as `GUIDE_port.md`, `PLAN_v04.md`, `PLAN_v05.md` and `PLAN_v06.md`. In short: extraction and porting, not new mathematics; the sources are read, never modified; search Mathlib, Tau Ceti and `INDEX.md` by content before keeping a lemma; names say what the theorem says, without the paper; every public declaration has a docstring with the statement; linter warnings are corrected, not suppressed; the module docstring has a provenance line (MR number and file).
Public names of v0.6.0 do not change. **The repository is public**: no local paths, addresses, names of private projects or texts of papers in committed files and messages.

| Group | Modules | Source | Branch |
|---|---|---|---|
| 1 | `Disc/Hardy/` | MR3858278 (most complete), MR3240999, MR4289270, MR4198688 | `hardydisc` |
| 2 | `Disc/Bergman/` | MR3858278, MR3885157, MR4289270 | `bergman` |
| 3 | `Ball/` | new, with tools of `Sphere/Complex/` | `ball` |
| 4 | `Special/HypergeometricBounds`, `Disc/Bergman/{ForelliRudin, KernelNorm, Projection}`, `Measures/SchurTestWeight`, `Ball/{ForelliRudin, ForelliRudinVolume}` | new; compared with MR1405591 and MR2006561 | `forelli` |

## 1. Hardy spaces of the unit disc

Three finished papers have their own `H^p` of the disc: MR3858278 (all exponents in `ℝ≥0∞`), MR3240999 (`p` real) and MR4289270 (`p = 2`). The norm is the same one, the supremum over `0 < r < 1` of the `L^p` norms on the circles of radius `r` with the normalized measure.

- **Definitions** (`Disc/Hardy/Defs`, namespace `AnalysisToolkit`): `hardyNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞`, with `UnitAddCircle` and `haarAddCircle`; `MemHardy p f` (holomorphic in the disc and finite norm); `radialLimit f t`. The form of MR3858278 is kept. `Torus.MemHardy` is another object (functions on the torus with a condition on the Fourier coefficients): both docstrings say so. Look at Tau Ceti's `HardySpace` (`p = 2`, a subspace of `L²` of the circle) and give the relation if it is short: the norm of `HardySpace.diskFunction x` is `‖x‖`.
- **Bridges** for the other two sources: `hardyNorm (ENNReal.ofReal p) f ^ p` as a supremum of `Real.circleAverage` (`hardyNorm_ofReal_eq_iSup`), for `0 < p`, with `Ico 0 1` and `Ioo 0 1`; the case `p = 2`.
- **Main statements.**
  1. `Basic`: the means increase with `r` and tend to the norm; the norm of a function continuous or analytic on the closed disc; dilations; comparison of exponents; multiplication by constants; norm zero.
  2. `Coefficients`: Taylor coefficients of a holomorphic function in the disc (only what Mathlib and Tau Ceti do not have), `‖f‖₂² = ∑ ‖a_n‖²`, the estimate `‖f z‖² (1 - ‖z‖²) ≤ ‖f‖₂²`, density of the Taylor polynomials in `H²`.
  3. `Factorization`: F. Riesz: `f = B g` with the zeros removed and the same norm, for every `p > 0`, in the general form `exists_riesz_factorization`.
  4. `RadialLimit`: the radial maximal function is in `L^p` for every `p > 0`; radial limits almost everywhere; their norm is the norm of `f`. Add the convergence `f(r ·) → f^*` in `L^p`, `0 < p < ∞`, which follows by dominated convergence.
  5. `Poisson` (MR3858278 `Riesz/Poisson.lean`, MR4198688 `Vanishing.lean`; compare the two): the Poisson integral of a function on `UnitAddCircle`, contraction in `L^r`, convergence in `L¹` and almost everywhere along a sequence. Compare first with Tau Ceti's `Analysis/Complex/Poisson` and `Analysis/PDE/PoissonIntegral`, and with `Torus/CircleUniqueness`.
  6. `Kernel` (MR4289270 `HardyKernels.lean`, MR3240999 `Hardy/Norm.lean`): the Szegő kernel `(1 - z conj w)⁻¹`, its norm in `H²`, the reproducing formula. Compare with Tau Ceti's `HardySpace.reproducingKernel`. The two-sided estimates of its norm in `H^p` have one user: out.
- **Out:** weak type estimates, the Riesz projection, inner functions and Clark measures (one user each); Hardy spaces of the polydisc.

## 2. Bergman spaces of the unit disc

MR3858278, MR3885157, MR4289270 and other projects define `A^p_α` separately, with different normalizations.

- **Normalization**, that of the textbooks: `dA_α = (α+1)/π (1-|z|²)^α dA`, `α > -1`, a probability measure on the disc. The papers above write `α - 2` for this exponent (`α > 1` there): the docstring gives the translation, and there is a lemma for the measure in their form. The unweighted space is `α = 0`.
- **Definitions** (`Disc/Bergman/Defs`): `bergmanMeasure α`, `bergmanNorm (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) := eLpNorm f p (bergmanMeasure α)`, `MemBergman`. The Möbius invariant measure of the disc: use `hyperbolicArea` of `Disc/Area`, with the factor.
- **Main statements.** `bergmanMeasure` is a probability; polar coordinates and `∫|z|^{2k} dA_α = k! Γ(α+2)/Γ(k+α+2)`; `‖f‖²` in `A²_α` by the Taylor coefficients; the pointwise estimate `|f(z)|^p (1-|z|²)^{α+2} ≤ ‖f‖^p` (Möbius invariance and the sub-mean value property) if it is in a source or short; dilations and density of the polynomials; completeness in the form of the sources; the kernel `(1 - z conj w)^{-(α+2)}` with its reproducing formula in `A²_α`.
- **Tau Ceti** has the `L²` spaces with a weight on an open subset of `ℂ` (`TauCeti.weightedBergmanSpace`, its kernel and projection, compiled): give the bridge (`A²_α` is the space of the measure `bergmanMeasure α`, `IsBergmanMeasure`), and do not repeat what it has.
- **With group 1**, in a module of its own that is written when group 1 is merged (`Disc/Bergman/Hardy`): `‖f‖_{A^p_α} ≤ ‖f‖_{H^p}` and the limit `α ↓ -1`.
- **Out:** weak type and contractive inequalities, spaces of the polydisc, sampling.

## 3. The unit ball of `ℂⁿ`: basic notions of several complex variables

Mathlib and Tau Ceti have the general theory: holomorphic maps on finite dimensional spaces are analytic and smooth (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`), Cauchy's formula on polydiscs, Hartogs, Montel, Riemann's extension theorem, the Levi form, strictly plurisubharmonic functions, pseudoconvexity, the polynomial hull. The library has the `∂̄` equation on `ℂⁿ`, pluripotential theory, and the measure and the monomials of the sphere. The function spaces of the unit ball and explicit formulas for its involutions are missing; Tau Ceti has the action of `U(1, n)` on the ball. Space: `EuclideanSpace ℂ (Fin n)`; `⟨w, z⟩` is `inner ℂ z w`, linear in `w`. All `n ≥ 1`, and `n = 0` where it is free.

- **Statements use `1 - ‖z‖ ^ 2` and `1 - inner ℂ z w` written out**; abbreviations for them are private.
- `Ball/Involution`: `ballInvolution a z`, the involution that interchanges `0` and `a`; the square root `ballMetricRoot z` of `(1-‖z‖²)(I - z z^*)`, positive, self-adjoint, its inverse and determinant; `1 - ⟨φ_a w, φ_a z⟩` and `1 - ‖φ_a z‖²`; involution; the ball and the sphere are preserved; holomorphic; the differential is an isometry of the invariant metric; `‖φ_z w‖` is symmetric (the pseudohyperbolic distance of the ball) with `1 - ‖φ_z w‖² = (1-‖z‖²)(1-‖w‖²)/‖1-⟨w,z⟩‖²`; the case `n = 1` against `pseudoHyperbolicExpr`.
- `Ball/Measure`: the normalized volume; polar coordinates; the invariant measure `(1-‖z‖²)^{-n-1} dν` and its invariance; the weighted probability measures `c_α (1-‖z‖²)^α dν`, `α > -1`, `c_α = Γ(n+α+1)/(n! Γ(α+1))`.
- `Ball/Sphere`: the non-isotropic balls `{ζ : ‖1 - ⟨ζ, ξ⟩‖ < s}`: measure comparable to `s^n`, the distance `‖1 - ⟨ζ, ξ⟩‖^{1/2}` (triangle inequality, topology), doubling.
- `Ball/Expansion`: homogeneous expansion of a holomorphic map in the ball; mean over spheres; `∫‖h(rζ)‖² dσ = ∑ r^{2j}∫‖h_j‖² dσ`.
- `Ball/PoissonSzego`: the kernel `(1-‖a‖²)^n/‖1-⟨ζ,a⟩‖^{2n}`, total mass one, the image of `σ` under `φ_a`, the formula for functions continuous on the closed ball and holomorphic inside, the approximate identity in `L¹(σ)`.
- `Ball/Spaces`: definitions of `H^p`, of the weighted Bergman spaces `A^p_α` and of the Bloch space of the ball, with the first properties that follow from the modules above (invariance under `φ_a` where it holds, `H²` by the homogeneous expansion). For `n = 1` the measures agree with those of group 2.
- **Out for now:** the polydisc, automorphisms in general (all are `U ∘ φ_a`), the kernels of the Bergman spaces of the ball.
- **Index**: a paragraph "Several complex variables: where things are", with the names in Mathlib and Tau Ceti.

## 4. Forelli–Rudin estimates and the Bergman projection

For `α > -1`, `t` real, `z` in the disc: `∫ |1 - z w̄|^{-(2+α+t)} dA_α(w)` is comparable with `1` if `t < 0`, `1 + log (1/(1-|z|²))` if `t = 0`, `(1-|z|²)^{-t}` if `t > 0`, with constants that depend on `α` and `t` only. The same for the circle (`|1 - z ζ̄|^{-(1+t)}`), for
the ball of `ℂⁿ` (`|1 - ⟨z,w⟩|^{-(n+1+α+t)}` and `ν_α`) and for its sphere (`|1 - ⟨z,ζ⟩|^{-(n+t)}` and `σ`), `n ≥ 1`. MR1405591 has the upper bound for `t > 0` in the disc, MR2006561 the case `α = 0`, `t = 1`; both by a splitting of the disc. Here one proof gives everything.

### 4.1 The exact formula

Write `m(b,k)` for `Ring.multichoose b k = b(b+1)…(b+k-1)/k!`. Let `γ > 0`, `b = (γ+t)/2`, and `S(γ,t;x) = ₂F₁(b, b; γ; x) = ∑_k m(b,k)² / m(γ,k) x^k`, `0 ≤ x < 1` (Mathlib's `ordinaryHypergeometric`). Then the four integrals are **equal** to `S(γ,t;|z|²)`, with `γ = 1` (circle), `α+2` (disc), `n` (sphere), `n+α+1` (ball). (Checked numerically to 14 digits in the four cases.)

- `|1 - z w̄|^{-2b} = |(1 - z w̄)^{-b}|²`, and `w ↦ (1 - w z̄)^{-b} = ∑ m(b,k) z̄^k w^k` is holomorphic in the disc (`hasSum_bergmanKernel` with `b = α' + 2`, for every real `α'`). *Disc*: `bergmanNorm_two_sq_of_hasSum`, and `k! Γ(γ)/Γ(k+γ) = 1/m(γ,k)` (`factorial_mul_Gamma_div_Gamma_eq_inv_multichoose`).
  *Circle*: `hardyNorm_two_sq_of_hasSum` with `hardyNorm_eq_eLpNorm`; `m(1,k) = 1`.
- *Sphere*: `h(w) = (1 - ⟨w,z⟩)^{-b}` with `|z| < 1`. Take `r` with `|z| < r < 1` and `h` for the point `z/r`: at `rζ` it has the value `(1 - ⟨ζ,z⟩)^{-b}`. Parseval in homogeneous parts (`hasSum_integral_norm_sq_sphere`), or directly the orthogonality of `⟨ζ,z⟩^j` and `⟨ζ,z⟩^k`, `j ≠ k` (invariance under `ζ ↦ e^{iθ}ζ`)
  and `∫ |⟨ζ,z⟩|^{2k} dσ = |z|^{2k} k!(n-1)!/(n-1+k)! = |z|^{2k}/m(n,k)` (unitary invariance and the integrals of monomials, or the law of `|⟨ζ,e⟩|²` in `Sphere/Complex/CoordinateLaw`).
- *Ball*: polar coordinates and the radial moment `∫ |w|^{2k} dν_α = Γ(n+k)Γ(n+α+1)/(Γ(n)Γ(n+k+α+1))`; the product with the previous integral is `1/m(n+α+1,k)`. All the terms are nonnegative, so sums and integrals may be exchanged.

### 4.2 The bounds of the series (`Special/HypergeometricBounds`)

- (a) If `b` is not one of `0, -1, -2, …`: there are `0 < c ≤ C` with `c (k+1)^{b-1} ≤ |m(b,k)| ≤ C (k+1)^{b-1}` for all `k ≥ 0`. From Gauss's formula `Real.GammaSeq_tendsto_Gamma`: `m(b,k)/(k+1)^{b-1} → 1/Γ(b) ≠ 0`, all the terms are `≠ 0`, and a sequence of nonzero numbers with a nonzero limit is bounded above and below.
  If `b ∈ {0, -1, …}` the upper bound holds, because `m(b,k) = 0` for large `k`.
- (b) `t ≠ 0`: explicit sharp constants. Euler's transformation gives `S(γ,t;x) = (1-x)^{-t} S(γ,-t;x)`, and for `t < 0` the sum `S` increases from `1` to `Γ(γ)Γ(-t)/Γ((γ-t)/2)²` (Gauss's summation theorem); both theorems are in Tau Ceti.
- (c) `t = 0`: by (a) the coefficients `m(γ/2,k)²/m(γ,k)` are between multiples of `(k+1)^{-1}`.
- (d) `t = 0`: `L(x) = ∑ x^k/(k+1)` satisfies `(1/2)(1 - log(1-x)) ≤ L(x) ≤ 1 - log(1-x)`: `L ≥ 1`; `L ≥ ∑_{k≥1} x^k/k = -log(1-x)`, because `L(x) = -log(1-x)/x` for `x > 0`; and `L ≤ 1 + ∑_{k≥1} x^k/k` (`Real.hasSum_pow_div_log_of_abs_lt_one`).

**Statement of the bounds**: three theorems for each integral (`t < 0`, `t = 0`, `t > 0`), with explicit constants for `t ≠ 0` and `∃ c C` for `t = 0`, in `ℝ≥0∞` with `ENNReal.ofReal`; and the exact formula of 4.1 as a public theorem. Also the form with the Lebesgue measure and a free exponent, `∫ (1-|w|²)^α / |1 - z w̄|^β dA`, for every `β`, in the disc and in the ball.
**Corollary**: `‖K_α(·,w)‖` in `A^p_β`, `0 < p < ∞`, `β > -1`: comparable with `(1-|w|²)^{(β+2)/p-(α+2)}` if `p(α+2) > β+2`, bounded if `<`, a power `1/p` of the logarithm if `=`; for `p = ∞` it is `(1-|w|)^{-(α+2)}`.

### 4.3 The Bergman projection (`Disc/Bergman/Projection`)

- `bergmanProjection α f z = ∫ bergmanKernel α z w • f w ∂(bergmanMeasure α)(w)`, for functions with values in a complex Banach space.
- For `f ∈ L¹(A_α)` the integral converges for `|z| < 1` (`norm_bergmanKernel_le`), `bergmanProjection α f` is holomorphic in the disc, and it is `f` in the disc if `f` is holomorphic (`integral_mul_conj_bergmanKernel`, `conj_bergmanKernel`).
- **Schur's test with a weight** (`Measures/SchurTestWeight`, general measures `μ`, `ν`): `k ≥ 0` measurable, `h` measurable with values in `(0,∞)`, `1 < p < ∞`, `1/p + 1/q = 1`, `∫ k(x,y) h(y)^q dν(y) ≤ A h(x)^q` and `∫ k(x,y) h(x)^p dμ(x) ≤ B h(y)^p`. Then `‖∫ k(·,y) g(y) dν(y)‖_{L^p(μ)} ≤ A^{1/q} B^{1/p} ‖g‖_{L^p(ν)}`.
  *Proof* from the test without weight, `TauCeti.eLpNorm_lintegral_mul_le` (`TauCeti.MeasureTheory.Integral.SchurTest`, compiled): apply it to the measures `h^{pq} μ`, `h^{pq} ν`, the kernel `k(x,y) h(x)^{-q} h(y)^{q-pq}` and the function `g h^{-q}`. The integrals in `y` are `h(x)^{-q} ∫ k h(y)^q dν ≤ A`; those in `x` are `h(y)^{q-pq} ∫ k h(x)^{pq-q} dμ ≤ B h(y)^{q-pq+p}`,
  with `pq - q = p`, so they are `≤ B`.
- **Theorem.** Let `β > -1`, `1 ≤ p`, `β + 1 < p(α+1)` (for `p = 1` by Tonelli and the case `t = α - β > 0`; below `1 < p`). There is `C` with `‖P_α f‖ ≤ C ‖f‖` in `L^p(dA_β)` for all `f` in it, and the same for the operator with `|K_α|` and `|f|`. In particular (`β = α`) `P_α` is bounded in `L^p(dA_α)`, `1 < p < ∞`, and it is a projection onto `A^p_α`.
  *Proof.* The operator is `∫ k(z,w) |f(w)| dA_β(w)`, `k(z,w) = c |1 - z w̄|^{-(2+α)} (1-|w|²)^{α-β}`. Take `h = (1-|·|²)^{-ε}`. By 4.2, case `t > 0`: `∫ k h(w)^q dA_β(w) = c' ∫ (1-|w|²)^{α-εq}/|1 - z w̄|^{2+α} dA ≤ C h(z)^q` if `εq > 0` and `α - εq > -1`; and
  `∫ k h(z)^p dA_β(z) = c' (1-|w|²)^{α-β} ∫ (1-|z|²)^{β-εp}/|1 - z w̄|^{2+α} dA(z) ≤ C (1-|w|²)^{α-β-(α-β+εp)} = C h(w)^p` if `β - εp > -1` and `α - β + εp > 0`. Such an `ε` exists if and only if `max(0, (β-α)/p) < min((α+1)/q, (β+1)/p)`, and this is `β + 1 < p(α+1)`, `α, β > -1`.
  The functions in `L^p(dA_β)` are in `L¹(dA_α)` under this condition (Hölder), so that `P_α f` is defined.
- For `p = 2`, `β = α` it is the orthogonal projection of Tau Ceti (`TauCeti.WeightedBergmanSpace.representative_orthogonalProjectionOnto`, `kernel_weightedBergmanSpace_bergmanMeasure`).
- **Out:** the necessity of `β + 1 < p(α+1)`, `p = ∞` (Bloch space), duality, the projection of the ball.
