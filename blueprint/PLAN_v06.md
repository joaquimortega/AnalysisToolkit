# Plan of v0.6.0

Same rules as `GUIDE_port.md`, `PLAN_v04.md` and `PLAN_v05.md`. In short: extraction and porting, not new mathematics; the sources are read, never modified; search Mathlib, Tau Ceti and `INDEX.md` by content before keeping a
lemma; names say what the theorem says, without the paper; every public declaration has a docstring with the statement; linter warnings are corrected, not suppressed; the module docstring has a provenance line (MR or arXiv number and file).
Public names of v0.5.0 do not change. **The repository is public**: no local paths, addresses, links to private repositories or texts of papers in committed files and messages.

| Group | Modules | Source | Branch |
|---|---|---|---|
| 1 | `Dbar/Several/` | MR2217685 (six identical copies; the variant of MR3805019 is a subset) | `dbarn` |
| 2 | `Kernels/{Lagrange,Fekete}` | MR3459956, MR2956935, MR3831027, MR2726443 | `fekete` |
| 3 | `Sphere/Complex/` | arXiv 2603.14568, MR3403969 | `csphere` |
| 4 | `FinitePerimeter/` | MR4805837 | `perimeter` |
| 5 | `GaussianAnalytic/` | MR3254523 | `gaf` |
| 6 | `Complex/HarmonicComp`, `Analysis/Cutoff`, one corollary in `Sequences/Separated`; `consumer/make_challenge.py` | many | `tools`, scripts in `v06` |
| 8 | `HalfPlane/` | MR2500512, MR2036925 | `halfplane` (distance, products, interpolation, Jones for values), `halfplane-dbar` (Jones for a measure) |
| 9 | `Sphere/Jacobi/`, `Sphere/Euclidean/{Zonal,Peak,ReproducingKernel}` | MR3550366, MR2726443 | `jacobi` |
| 7 | `Spectral/`, `Manifold/{Charts,Spectral/}` | MR2956935, MR3010851 | `spectral` |
| 10 | `Manifold/{Hausdorff,Coarea,Minkowski/,Superlevel/}`, `Isoperimetry/` | MR4929479, MR4895872 | `coarea` |
| 11 | the isoperimetric inequality on the sphere: `Isoperimetry/`, spherical part of `FinitePerimeter/` | MR4895872, MR4805837 | `isosphere` |

## 1. Hörmander's L² theorem for ∂̄ in ℂⁿ

- **Space**: `EuclideanSpace ℂ (Fin n)`, written out in the statements. **∂̄**: Tau Ceti's `conjWirtingerDeriv`. **Levi form**: `(TauCeti.leviForm φ z v v).re`; there is no new `levi`.
  Bridge to `Pluripotential.complexHessian`: `(complexHessian φ z - c • 1).PosSemidef` gives `c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re`; the identity it needs is private in `Pluripotential/Hessian` and becomes public.
- **New definitions**: `IsDbarClosed g` (smooth, `∂̄(g·w) z v = ∂̄(g·v) z w`), `dbarAdj φ α` (the formal adjoint in `L²(e^{-φ})`, sign in the docstring). Everything else private.
- **Main statements**: Hörmander's theorem for `φ` smooth on `ℂⁿ`, Levi form `≥ c > 0`, smooth closed data, with a smooth solution and the constant `c⁻¹`; the basic estimate, smooth and weak; the adjoint formula; the weak solution; the regularity
  theorem (a locally integrable function with weak `∂̄ = 0` is holomorphic a.e.); integration by parts for `∂̄` and for the Levi form; the sub-mean value inequality on circles when the Levi form is `≥ 0`.
- **Form of the bound**: `Integrable` and Bochner integrals, as in the source.
- **One variable**: `Dbar.Hormander` has any open set, a `C²` weight, a variable lower bound and measurable data; together with Weyl's lemma it contains the case `n = 1` of this theorem, and not conversely. The index says so.
- **Out**: weights of the Fock papers (`IsCircledKernel`, `weighted_submean`, …), what Tau Ceti has on `leviForm` (sum, composition, `‖z‖²`, local maximum).

## 2. Fekete points and Lagrange functions

- `V : Submodule 𝕜 (X → 𝕜)`, `𝕜` with `RCLike`, finite dimensional; points are tuples `x : ι → X`.
- **Definitions**: `IsFekete V x` (for some basis, `x` maximizes the absolute value of the determinant) and `lagrangeFunction f x j y` (quotient of determinants). Only tuples: sets of points stay in the papers.
- **Main statements**: `det ≠ 0` for some tuple, over any field and any `X`; independence of the basis; existence on a compact space if `s · conj t` is continuous for `s, t ∈ V` (it contains the continuous functions, and sections in unit frames);
  Fekete points are distinct and give `det ≠ 0`; Lagrange functions are in `V`, dual to the points, interpolate, and have modulus `≤ 1` at Fekete points; `‖f y‖ ≤ card · max ‖f (x j)‖`;
  if the functions of `V` bounded by `1` are `K`-Lipschitz, distinct Fekete points are at distance `≥ 1/K`. Bridge to Mathlib's `Lagrange.basis`.
- **Weights** need no second definition: use the space `{p · w}`. **Out**: noncompact existence with a weight, sampling and interpolation, β-ensembles.
- Tau Ceti's `Matrix.exists_det_ne_zero_cols_of_forall_dotProduct_eq_zero` is not compiled in the store: proof from Mathlib, and its name in the docstring. In Mathlib and Tau Ceti "Fekete" is the subadditive lemma.

## 3. The unit sphere of `ℂⁿ` and `ℂℙⁿ`

- **Measure**: Tau Ceti's `Probability.uniformSphereMeasure E`; no new definition. `normSphereMeasure` of the library is the same for `E = ℝ^{d+1}`: the name stays, with the lemma `normSphereMeasure_eq_uniformSphereMeasure`.
- **Model**: `Metric.sphere (0 : E) 1` with `E` a finite dimensional complex inner product space for what has no coordinates; `EuclideanSpace ℂ ι`, `ι` a finite type, for coordinates. No abbreviations for these spaces.
- **`ℂℙⁿ`**: the image measure on Tau Ceti's `ComplexProjectiveSpace n` (sphere modulo circle). Mathlib's `Projectivization` is another model; Tau Ceti's bridge is not compiled in the store: only named in the docstring.
- **New definition**: `fubiniStudyMeasure`, on `EuclideanSpace ℂ (Fin d)`: `d!/π^d (1 + ‖z‖²)^{-(d+1)} dz`, a probability measure.
- **Main statements**: a finite measure on the sphere invariant under unitary maps is a multiple of the uniform one; integrals of `∏ |ζ_i|^{2α_i}` and orthogonality of different monomials; law of `|⟨η, ζ⟩|²` (the measure of a cap, and as `betaMeasure 1 d`);
  direction and norm are independent for a radial density; change of variables between circle-invariant functions on the sphere and functions on the affine chart; the measure of `ℂℙⁿ`: probability, invariance, uniqueness.
- **From Tau Ceti, not ported**: polar coordinates, area of the sphere, direction of a Gaussian vector, Dirichlet laws of the real coordinates (use them for the law of `|⟨η, ζ⟩|²` if it is shorter).
- **Out**: decomposition in complex lines through a point (one user), caps and asymmetries, norms of polynomials with binomial factors, the manifold structure of `ℂℙⁿ`.

## 4. Sets of finite perimeter

- **Definitions of Tau Ceti**: `totalVariationOn`, `perimeter`, `MemBV`, `essentialBoundary`, all with `volume` and the whole space. Those of the source are equal to them and are dropped. The weak gradient is `HasWeakFDerivOn` if the
  bridge with vector fields as test functions is short; otherwise `IsWeakGradient` stays, with the bridge.
- **New definitions**: `interaction p K f` (`∫∫ |f x - f y|^p / |x - y|^p K`), the constant `bbmConst n p` with its values, the three kinds of radial mollifiers.
- **Main statements**: the limits of Bourgain–Brezis–Mironescu (`1 < p`) and Dávila (`p = 1`) with the constants, for integrable, weak and asymptotically radial mollifiers; the upper bounds of the interaction; lower semicontinuity under regularization;
  the formula `∫ |⟨v, ξ⟩|^p` on the sphere; the perimeter as the Hausdorff measure of the essential boundary for every measurable set, in every dimension `≥ 1` and with the value `∞` allowed; measurability of the essential boundary, interior and exterior.
- **In Tau Ceti**: De Giorgi's and Federer's theorems for `n ≥ 2` and locally finite perimeter. They go to the index.
- **Out**: signed kernels (one user), jump formulas, `sphereArea`. The spherical versions come with group 11.

## 5. Gaussian analytic functions

- **Complex Gaussian**: Tau Ceti's `properComplexGaussianScalar` and `properComplexGaussianMeasure`; `stdComplexGaussian` of the source is equal and is dropped.
- **New definitions**: `IsGaussianSeq a P`; `covKernel u`, `gaf u a ω`, `corr u`, `normGaf`, `IsGAFSystem u`; `dilog`; `zeroMeasure f : Measure ℂ` (zeros with multiplicity), with the lemma that for an entire `f ≠ 0` it is a `PointMeasure` of Tau Ceti.
- **Main statements**: almost sure locally uniform convergence and holomorphy; the joint law of the values, also normalized; the Poincaré–Lelong formula for `zeroMeasure`; `E log|ζ| = -γ/2`; `cov(log|X₀|, log|X₁|) = Li₂(|θ|²)/4`; mean (Edelman–Kostlan) and variance of a
  smooth linear statistic of the zeros; the zeros are almost surely simple.
- **Layout**: `Basic`, `Law`, `Zeros`, `LogCovariance` (in two files), `MeanVariance`. **Out**: function spaces, large deviations, central limit theorem, hole probabilities, the upper bound of the variance (it needs decay outside the diagonal).

## 6. Small tools

- **Harmonic ∘ holomorphic**: `HarmonicAt.comp_analyticAt`, `HarmonicOnNhd.comp_analyticOnNhd`, values in a normed space if free; from `ddbar_comp_of_analyticAt`. Neither Mathlib nor Tau Ceti has it.
- **Maximal separated subsets**: the library has them, `exists_subset_separated_cover`. New: only the corollary with a `Finset` for a totally bounded set of a pseudometric space.
- **Cut-offs** on a finite dimensional real inner product space, with constants that depend on nothing else: (a) `1` on the ball of radius `r`, support in that of radius `R`, `‖∇χ‖ ≤ C/(R-r)` and `‖∇²χ‖ ≤ C/(R-r)²`;
  (b) the same with `‖∇χ‖² ≤ C χ/(R-r)²`; (c) an exhausting sequence with `‖∇χ_k‖ ≤ C/(k+1)`; (d) bounds of the first two derivatives of `smoothCutoff a b`. Cut-offs of a special geometry stay in the papers. The one that group 1 brings is replaced by (c) when merging.
- **`∫ ((x-a)²+y²)⁻¹ = π/|y|`** with integrability: one lemma, a shift of Mathlib's `integral_univ_inv_one_add_mul_sq`.
- **`make_challenge.py`**, `open N hiding …`: names on several lines; nothing left to hide keeps `open N`; a name is decided by `N.a` and not by another `M.a`. Test case `Hiding`, one namespace for each fault, that fails with the script of v0.5.0.

## 7. Spectral layer of a compact Riemannian manifold

- **Source**: MR2956935 (`BeurlingLandau/`; the copies are equal), with `Kernel` of MR3010851, which admits multipliers with integrable Fourier tails. Two layers: `Spectral/` (no geometry) and `Manifold/Spectral/`.
- **Model**: general `(E, H, I)` without boundary, with Tau Ceti's `riemannianVolume`, `mgradient`, `laplaceBeltrami`, as in the source; no new volume or Laplacian. **These three cannot be copied into a challenge file** (tested: 32 constants differ),
  so every main theorem has a corollary for `𝓡 d` in the notions of `Manifold/Defs`: `IsRiemannianVolume d V` and `IsLaplaceEigenbasis d V φ lam`. The comparator list takes the corollaries.
- **Definitions**: `SpectralSystem M μ` (orthonormal continuous functions with frequencies `freq i ≥ 0`, finitely many below each bound; the frequency is the square root of the eigenvalue, hence not `lam`), `bandlimited L`, `reproducingKernel L`,
  `multiplierKernel H L`, `IsComplete`, `HasPropagation c`, `HasSupBound m`, `HasLipschitzBound m`, `HasFourierTail H N`, `IsLocalized m`; for manifolds `IsLaplace I S` and `bandlimited I M L`.
- **Bridge** (new here, private in MR4224354 and MR4805837): an `IsLaplaceEigenbasis` gives a `SpectralSystem` with `freq = √lam` that is `IsLaplace`; the kernels do not depend on the basis.
- **Main statements**: decay and Lipschitz bound of the kernels of functions of the Laplacian; finite propagation speed; heat kernel on the diagonal, `t^{m/2} ∑ e^{-tλ²} φ²  → (4π)^{-m/2}` uniformly; local Weyl law; volume of small balls and annuli, uniformly in the
  centre; Karamata's Tauberian theorem uniform in a parameter; the mean value inequality for subsolutions of the heat equation; sup and gradient bounds of band-limited functions; the eigenfunctions are a localized system.
- **Shared with group 10**: `Manifold/Charts` (Laplacian in a chart, comparison of distance and gradient). It is written first.
- **Out**: sampling, interpolation, densities, admissible manifolds (`Defs`, `Coordinates`, `Bridge` and the examples of the source).

## 8. Blaschke products, Jones, bounded interpolation in the half-plane

- The library has already the Carleson measures of the first family (`Sequences.{Carleson,CarlesonLine}`) and its layer cake lemma (`Measures.LayerCakeExp`): they are used, not ported.
- **Definitions, one of each**: the pseudohyperbolic distance `‖(z-w)/(z-conj w)‖` for complex numbers, with bridges to Mathlib's distance of `ℍ` (`tanh (dist/2)`) and, by the Cayley map, to the one of the disc;
  the Blaschke factor and the product over an indexed family `Z : ι → ℂ` (sets by `Subtype.val`, multiplicities allowed), modulus = product of distances; `carlesonDelta Z` (uniform separation), the infimum of the products of the distances, with `carlesonDelta_eq_iInf_enorm` for `inf_j |B_j(z_j)|`; `IsHInftyInterpolating Z` and its constant.
  Carleson measures are `IsCarlesonWith`. No predicate `IsSequence`: `Injective Z` and `0 < (Z j).im` are hypotheses where they are needed.
- **Main statements**: convergence, modulus `≤ 1`, modulus `1` on the line and zeros of the product; division of a bounded function by its zeros; Carleson and separated imply uniformly separated, with a constant, and the converse (MR2500512, `Necessity/SepCarleson.lean`); Carleson's interpolation theorem `IsHInftyInterpolating Z ↔ 0 < carlesonDelta Z`
  with the bound of the constant; the interpolation formula of Jones; the bounded solution of `∂̄u = ν` of Jones on a strip.
- **The two formulas of Jones** are different theorems (values at points; a measure as datum) with the same exponential weight. Both stay, and the docstrings say so. The support in `10 ≤ im w` of the source is a normalization: state it for `h ≤ im w`, `h > 0`, by scaling.
- **Out**: spaces of Bernstein type, `sigmaDist`, canonical products of genus one (Tau Ceti has them), a common form for disc and half-plane.
- **Order**: distance and product first; then the interpolation family and the `∂̄` formula, independent. If the unification of the products needs new mathematics or more than a day, stop and leave the group out.

## 9. Jacobi polynomials and zonal kernels

- `jacobiPoly d n` of the sources is by definition Tau Ceti's `Polynomial.jacobi (d/2) (d/2 - 1) n`: no new definition. Tau Ceti has the differential equation, recurrences, orthogonality; it has no bounds for the polynomials.
- **Main statements**: on `[-1,1]`, `|P_n^{(α,β)}(x)| ≤ P_n(1)`, and by `|P_n(-1)|` to the left of `(β-α)/(α+β+1)` (Sonin; general `α ≥ β > -1/2` or what the proof gives); the size of `P_n(±1)`; for `(d/2, d/2-1)` the decay `C n^{-1/2} sin(θ/2)^{-(d+1)/2} cos(θ/2)^{-(d-1)/2}`
  on `[c/n, π - c/n]` (exponents as in the source) and `|P_n(cos θ)| (1 + nθ) ≤ C P_n(1)`; the law of one coordinate and integrals of zonal functions; zonal peak functions with any polynomial decay; the weighted sub-mean value property for a doubling measure;
  the zonal reproducing kernels of the harmonics of one degree and of the polynomials.
- Source of the maximum theorems: the short version of MR2726443; the rest from MR3550366. For kernels first compare with `Kernels.FiniteDimensional` and `Kernels.Projection`; for doubling with `Measures/`.
- **Order**: `Sphere/Euclidean/Zonal` first and alone, because group 11 uses `lintegral_geoDist`; then the bounds; then peaks and kernels.
- **Out**: the sharp asymptotics (`JacobiMean`, `JacobiBounds`, `JacobiU`, `JacobiIntegral`), constants for one paper.

## 10. Coarea, isoperimetric inequalities, superlevel sets

- **Source**: MR4929479 (`Monotonicity/`), with `Geometry/Morse` of MR4895872 (nine lemmas public). Folders `Manifold/{Hausdorff,Coarea,Minkowski/,Superlevel/}` and `Isoperimetry/`.
- **Dropped**: `volumeMeasure`, `riemannianGradient`, `laplacian I` (Tau Ceti's notions), `sphericalMeasure` and `discMeasure` (multiples of `chordalMeasure` and `hyperbolicArea` of the library).
- **Definitions**, with Mathlib only, so that a challenge file can copy them: `hypersurfaceMeasure I M`, `HasSmoothBoundary I A`, `IsReflection`, `polarization`, `IsProfileSolution`; and with **the measure as a parameter**
  `IsoperimetricInequality I V h` (only `h(|A|) ≤ |∂A|²` for the open, relatively compact, smooth `A`), `IsRegularProfile v h` (continuous and positive on `(0, v)`, zero at a finite `v`), `superlevelVolume V u U`. In the source the regularity of `h` is part of
  the inequality; here they are two hypotheses. `IsSuperlevelAdmissible` uses `laplaceBeltrami`.
- **Main statements**: the Riemannian volume is the Hausdorff measure of the distance; coarea for `C¹` functions, over the points of a level with nonzero gradient; Minkowski content of a smooth boundary (upper bound); balls have the smallest neighbourhoods if any two points are exchanged by a
  reflection; isoperimetric inequality of the sphere `𝕊²` (`4πA - A²`), the hyperbolic plane (`4πA + A²`) and `ℝⁿ`, `n ≥ 1` (`n² ω^(2/n) A^(2-2/n)`, which is `4πA` in the plane); the distribution function `μ` of `u` with `Δu ≥ -c`: absolutely continuous for Morse `u`, `μ' ≤ -h(μ)/(cμ)` a.e. for `C²` `u`,
  comparison with the solution of the differential equation.
- **New corollary**: the neighbourhood form in `ℝⁿ` from the Brunn–Minkowski inequality of Tau Ceti (it replaces polarization in the plane). The sphere `𝕊^d` for every `d` is group 11, which uses `Isoperimetry/Polarization`: that file and its names are stable.
- **Comparator**: corollaries for `𝓡 d` with `IsRiemannianVolume d V` and `laplacian d`, as in group 7.
- **Out**: single crossing, rearrangements, coherent states and the main theorem of the source; that the critical points of almost every level are a null set; boundary form of the inequalities on spheres and hyperbolic spaces of higher dimension.

## 11. The isoperimetric inequality on the sphere and on `ℂℙ¹`

Written and ported by its maintainer, who completes this section; merged at the end like groups 7 and 10. The limits with the other groups:

- **Statement**: for `A ⊆ 𝕊^d` measurable, `d ≥ 1`, and a geodesic ball `C` of the same `normSphereMeasure`, the perimeter of `C` is at most that of `A` (De Giorgi's perimeter, tangent fields, value `∞` allowed). Proof: Dávila's theorem on the sphere and
  Riesz's inequality. Consequences: the value for balls, the form for `𝕊²`, and the one for circle-invariant subsets of `𝕊³` (`ℂℙ¹`).
- **From group 4** (merged): `bbmConst` and the names of `FinitePerimeter/`; the spherical versions agree with them (total variation, interaction, mollifiers, with `Sphere` in the name).
- **From group 9**: `Sphere/Euclidean/Zonal`, with `lintegral_geoDist` and `sphereArea_pos`. Not ported in group 11.
- **From group 10**: `Isoperimetry/Polarization`. Not ported twice.
- **From group 3**: the measure of the unit sphere of `ℂ²`, the uniqueness of the invariant measure and the measure of `ℂℙⁿ`. The Hopf map to `𝕊²` and the lift of tangent fields belong to group 11.
- **Definitions** (`FinitePerimeter/Sphere/Defs`): `IsSphereTangent`, `sphereDiv`, `sphereTotalVariation`, `spherePerimeter` on the unit sphere of any finite dimensional real inner product space, with `uniformSphereMeasure`, so that `𝕊^d` and the sphere of `ℂ²` have
  the same perimeter; `IsSphereWeakGradient`, `sphereGradEnergy`, `sphereInteraction`, `IsSphereMollifier` on `𝕊^d`. `IsSymmRearrangement e f g` in `Isoperimetry/SphereRiesz`.
- **Files**: `FinitePerimeter/Sphere/{Defs,Rotations,Calculus,Regularization,Representation}` (Bourgain–Brezis–Mironescu and Dávila on `𝕊^d`), `Isoperimetry/SphereRiesz` (in two or three files), `Isoperimetry/SpherePerimeter` (the theorem, the value for balls, `𝕊²`),
  `Isoperimetry/Hopf` (`ℂℙ¹`).
- **Main statements**: `tendsto_sphereInteraction`, `tendsto_sphereInteraction_one`; `lintegral_mul_mul_le_of_isSymmRearrangement` (Riesz); `spherePerimeter_sphericalCap_le`; `spherePerimeter_sphericalCap`; `sqrt_le_spherePerimeter`; `two_mul_sqrt_le_spherePerimeter_of_circle`.

**Proof of the theorem.** Let `ϱ_ε(θ) = c_ε θ 1_{θ ≤ ε}`, `c_ε⁻¹ = ∫ θ(x,y) 1_{θ(x,y) ≤ ε} dσ(x)`, which does not depend on `y`: a family of mollifiers as `ε → 0+`. Since `|1_A(x) - 1_A(y)| + 2·1_A(x)1_A(y) = 1_A(x) + 1_A(y)`,
`I_ε(1_A) + 2c_ε J_ε(A) = 2c_ε σ(A) σ(B_ε)`, with `J_ε(A) = ∬ 1_A 1_A 1_{θ ≤ ε}`. By Riesz `J_ε(A) ≤ J_ε(C)`, and everything is finite, so `I_ε(1_C) ≤ I_ε(1_A)`. In the limit `K_d P(C) ≤ K_d P(A)`, `0 < K_d < ∞`.

**The value for a ball** `C = {θ(x,e) < r}`, `0 < r < π`, `s = sin r`, `t = ⟨x,e⟩`. *From below:* the field `φ(x) = -2s(‖x‖²e - ⟨x,e⟩x)/(s² + ‖x‖² - ⟨x,e⟩²)` is smooth on `ℝ^{d+1}` and tangent; on the sphere `|φ| = 2s√(1-t²)/(s²+1-t²) ≤ 1`, with equality on `∂C`.
With `χ(t) = 2s/(s²+1-t²)`, `div φ = d t χ(t) - (1-t²)χ'(t)`, so `div φ · (1-t²)^{d/2-1} = -(χ(t)(1-t²)^{d/2})'` and `∫_C div φ dσ = (ω_{d-1}/ω_d) χ(cos r) s^d = (ω_{d-1}/ω_d) s^{d-1}`.
*From above:* for a test field `φ` and `h_n(x) = H(n(t - cos r))`, `H` a smooth step from `0` on `(-∞,0]` to `1` on `[1,∞)`, integration by parts gives `∫ h_n div φ ≤ ∫ |∇h_n| dσ = (ω_{d-1}/ω_d) ∫ n H'(n(cos θ - cos r)) sin^d θ dθ → (ω_{d-1}/ω_d) sin^{d-1} r`, and the left side tends to
`∫_C div φ`. For `d = 2`: `σ(C) = (1 - cos r)/2 = a` and the value is `(sin r)/2 = √(a(1-a))`.

**`ℂℙ¹`.** `π(ζ) = (⟨ζ, σ_j ζ⟩)_j`, `j = 1, 2, 3`, with the Pauli matrices: `𝕊³ → 𝕊²`. A tangent field `φ` of `𝕊²` gives the field `Ψ(ζ) = (∑ φ_j(π(ζ)) σ_j) ζ` on `ℂ²`. It is smooth; `Re⟨ζ, Ψ(ζ)⟩ = ⟨φ(x), x⟩ = 0` and `|Ψ(ζ)| = |φ(x)|`, `x = π(ζ)`, because `(v·σ)² = |v|²`.
Since `tr σ_j = 0` and `Dπ_j(ζ)(σ_k ζ) = 2 Re⟨ζ, σ_jσ_kζ⟩ = 2δ_{jk}|ζ|²`, the trace of `DΨ(ζ)` is `2 tr Dφ(x)`; and `DΨ(ζ)ζ = (φ(x)·σ)ζ + (2Dφ(x)x·σ)ζ` gives the normal part `2⟨Dφ(x)x, x⟩`. So `div Ψ = 2 (div φ)∘π`.
A circle-invariant `A` is `π⁻¹(B)` with `B = s⁻¹(A)`, `s` a Borel section of `π` (explicit), and `π` maps the measure of `𝕊³` to that of `𝕊²`. Hence `P(A) ≥ 2P(B) ≥ 2√(a(1-a))`.
