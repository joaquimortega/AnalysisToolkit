# Changelog

Releases are tags and are never moved. Public names are only added; a name that changes keeps a deprecated alias.

## v0.7.0 (2026-12-29): Hardy and Bergman spaces of the disc, the Bergman projection, the unit ball of `ℂⁿ`

Only additions in the library; the names and statements of v0.6.0 do not change, and papers of v0.2.0 to v0.6.0 build without changes (tried with all that use the library).

- **Taylor coefficients in the disc** (`Disc/TaylorCoeff`): `taylorCoeff f n = f⁽ⁿ⁾(0)/n!`, the series, uniqueness, products, dilations, and the bridge to `TauCeti.taylorSeries`.
- **Hardy spaces of the unit disc** (`Disc/Hardy/`), for `0 < p ≤ ∞` if no other range is given: the norm as the supremum of the `L^p` norms on circles, which increase with the radius; F. Riesz's factorization for `0 < p < ∞`; the radial maximal theorem `∫ sup_r |f(rζ)|^p ≤ C ‖f‖_p^p` for `0 < p < ∞`, with the same `C` for all `p`;
  radial limits, `‖f*‖_p = ‖f‖_p`, and convergence in `L^p` for `p < ∞`; Poisson means of functions with values in a Banach space; `H²` by the Taylor coefficients, equal to Tau Ceti's `HardySpace` of the circle; the Szegő kernel; `f ∈ H¹` as the Poisson integral of its
  radial limits; sums, products with bounded functions, completeness; convergence of the dilations and density of the polynomials for `p < ∞`.
- **Weighted Bergman spaces of the unit disc** (`Disc/Bergman/`), with the probability measure `(α+1)/π (1-|z|²)^α dA`, `α > -1`: moments, the norm of `A²_α` by the Taylor coefficients, the sharp pointwise estimate and Möbius invariance, monotonicity in `α`, convergence of the dilations and density of the polynomials
  for `0 < p < ∞`, completeness for `0 < p ≤ ∞`, the kernel `(1 - z w̄)^{-(α+2)}` with its reproducing formula for every integrable holomorphic function, the comparison with `H^p` and the limit `α ↓ -1`. `A²_α` is Tau Ceti's `weightedBergmanSpace` of this measure, with the same kernel.
  For papers that write `α - 2` for the exponent of the weight and `A^p_1 = H^p`: `bergmanMeasure_sub_two` translates, and here the norm for `α = -1` is `0`, not the Hardy norm.
- **Forelli–Rudin estimates and the Bergman projection** (`Special/HypergeometricBounds`, `Disc/Bergman/{ForelliRudin, KernelNorm, Projection}`, `Ball/{ForelliRudin, ForelliRudinVolume}`): the integrals of the powers of `|1 - z w̄|` on the disc, the circle, the ball of `ℂⁿ` and its sphere (`n ≥ 1`) are each a value of
  Mathlib's hypergeometric function `₂F₁(b, b; γ; |z|²)`; upper and lower bounds in the three cases (bounded, logarithm, power), with explicit sharp constants in the first and the third; the same for the weight `(1-|w|²)^α` and Lebesgue measure; the norm of the Bergman kernel `K_α(·, w)` in `A^p_β`, `0 < p ≤ ∞`, `β > -1`.
  The projection `P_α` is bounded in `L^p(dA_β)` for `1 ≤ p < ∞`, `α, β > -1`, `β + 1 < p(α+1)`, also with the modulus of the kernel and for functions with values in a Banach space; it maps onto `A^p_β`, and for `p = 2`, `β = α` it is Tau Ceti's orthogonal projection.
- **Schur's test with weights** (`Measures/SchurTestWeight`), for a kernel on the product of two measure spaces, `1 < p < ∞`.
- **The unit ball of `ℂⁿ`** (`Ball/`): the involutions `φ_a`, their differential and Jacobians, and the pseudohyperbolic distance; the invariant metric as the Levi form of `-log(1-‖z‖²)`; the normalized, weighted and invariant volumes, with polar coordinates and the change of variables by `φ_a`; the non-isotropic distance
  of the sphere and the size of its balls (a doubling measure); homogeneous expansion and Parseval; integration by slices; the Poisson–Szegő kernel, its formula and the approximate identity in `L¹`; the Cauchy–Szegő formula; Hardy, weighted Bergman and Bloch spaces with their elementary properties, the pointwise estimates in `H^p` and, sharp, in `A^p_α`, and the
  agreement of the measures and of the Hardy and Bergman spaces with those of the disc for `n = 1` (`Ball/Disc`). The names of the function spaces are in `AnalysisToolkit.Ball`.
- **Several complex variables**: a section of `INDEX.md` says where the general theory is in Mathlib and Tau Ceti.
- The uniqueness theorem for Fourier coefficients on the circle (`Torus/CircleUniqueness`) now uses the Poisson integral of `Disc/Hardy/Poisson`; its statements are the same.

## v0.6.0 (2026-12-29): several variables, half-plane, Gaussian analytic functions, finite perimeter, spectrum and isoperimetry

Only additions in the library; the names of v0.5.0 do not change, and papers of v0.2.0 to v0.5.0 build without changes (tried with all 43 that use the library). Five of its theorems lose a type-class hypothesis that they did not use: `IsProjectionKernel.integrable_norm_sq`, `integrable_intensityTwo` and `lintegral_one_add_dist_div_pow_le` (`SFinite`), `integrable_of_compl_null` (`SecondCountableTopologyEither`), `lowerDensity_le_mul_of_eventually_le` (`NeBot`).

- **The equation `∂̄u = g` in several variables** (`Dbar/Several/`): Hörmander's `L²` theorem on `ℂⁿ` for a `C²` weight with a constant lower bound of its Levi form: a smooth solution for smooth data, for forms as antilinear maps and in coordinates, and a weak solution for weakly closed data in the weighted `L²`, and the parts of its proof
  that are useful alone (basic estimate, duality, mollification, weakly holomorphic functions).
- **Fekete points and Lagrange functions** (`Kernels/{Lagrange, Fekete}`), for a finite dimensional space of functions with values in a normed field: existence, Lagrange functions bounded by `1`, separation from a Bernstein inequality.
- **The sphere of `ℂⁿ` and `ℂℙⁿ`** (`Sphere/Complex/`): invariance and uniqueness of the measure of the sphere, integrals of monomials, laws of blocks of coordinates, change of variables to the affine chart with the
  Fubini–Study measure, the invariant probability measure of `ℂℙⁿ` and its uniqueness. Also integrals of zonal functions on the real sphere (`Sphere/Euclidean/Zonal`) and the independence of norm and direction (`Sphere/Euclidean/Polar`).
- **Jacobi polynomials and zonal kernels** (`Sphere/Jacobi/`, `Sphere/Euclidean/`): sizes at `±1`, the maximum on `[-1, 1]` in the whole classical range, Szegő's estimate and the decay for `(d/2, d/2 - 1)` on all of `[0, π]`, Gegenbauer polynomials as
  Jacobi polynomials; the reproducing kernels of the polynomials of degree at most `L` and of the harmonics of one degree on `𝕊^d`, `d ≥ 1`; zonal polynomials that peak at a point, with a weighted sub-mean value property for doubling measures.
- **Sets of finite perimeter** (`FinitePerimeter/`): the theorems of Bourgain, Brezis and Mironescu (`p > 1`) and of Dávila (`p = 1`) for radial mollifiers and for kernels close to them; the perimeter as the Hausdorff measure of the
  essential boundary for every null measurable set, in every open set and dimension; the weak derivative of Tau Ceti as a weak gradient tested against vector fields.
  For papers that replace their own copies: `interaction` has any normed group as codomain, so for the indicator of a set write `A.indicator (1 : E → ℝ)`; `IsAsympRadialMollifier` does not ask that the radial profiles are nonnegative
  (one component less); the bound for smooth functions is `interaction_le_of_differentiable`; statement files need both `FinitePerimeter.Defs` and `FinitePerimeter.Constants`.
- **Isoperimetric inequality on the sphere** (`Isoperimetry/`, `FinitePerimeter/Sphere/`): among the subsets of `𝕊^d` with a given measure, balls have the least perimeter, for every `d`, for De Giorgi's perimeter and without hypotheses on the
  boundary; the perimeter of a ball; `√(a(1-a)) ≤ P(A)` on `𝕊²`, and `2√(a(1-a)) ≤ P(A)` for the circle invariant subsets of the sphere of `ℂ²`, that is, on `ℂℙ¹`. Also Riesz's rearrangement inequality and the theorems of Bourgain,
  Brezis and Mironescu and of Dávila on `𝕊^d`, and the image of the uniform measure under the Hopf map.
- **The spectrum of the Laplacian of a compact manifold** (`Spectral/`, `Manifold/Spectral/`): Weyl's law, local and global, with the constant; the heat kernel on the diagonal; decay and Lipschitz bounds of the kernels of functions of the
  Laplacian; finite propagation speed; bounds of the supremum and of the gradient of sums of eigenfunctions; volume of balls and annuli uniformly in the centre. Also an abstract form (`SpectralSystem`) and Karamata's Tauberian theorem without conditions on the signs of the exponent and of the points (`Special/TauberianKaramata`).
- **Coarea formula, superlevel sets and isoperimetric inequalities on manifolds** (`Manifold/Coarea`, `Manifold/Minkowski/`, `Manifold/Superlevel/`, `Isoperimetry/`): coarea for `C¹` functions, critical points allowed (they are a null set of almost every level); the volume of the superlevel sets of a function with `Δu ≥ -c`, compared with the
  solution of a differential equation; in a metric space with reflections balls have the smallest neighbourhoods among all sets of the same measure; the inequality for sets with smooth boundary in `ℝⁿ`, on `𝕊²` and in the hyperbolic plane.
- **Gaussian analytic functions** (`GaussianAnalytic/`): the random function of an orthonormal system, its law, the measure of its zeros, almost sure simplicity of the zeros, mean and variance of the linear statistics of the zeros with the dilogarithm (`Special/Dilog`). The zeros are a random measure (`aemeasurable_zeroMeasure`); the laws of the values hold for functions on any type.
- **Half-plane** (`HalfPlane/`): the pseudohyperbolic distance and infinite Blaschke products; division of a bounded function by its zeros; Carleson's interpolation theorem for the bounded holomorphic functions, with the two characterizations
  (uniformly separated; separated and with a Carleson measure) and an explicit bound of the constant; P. Jones's interpolation formula, and his solution of `∂̄u = ν` for a Carleson measure as datum, with a bound that is linear in the Carleson constant, below the support of `ν`; the least harmonic majorant of the modulus of a bounded function.
- **Small additions**: cut-off functions with bounds of the first two derivatives and `‖∇χ‖² ≤ C χ / (R - r)²` (`Analysis/Cutoff`; `smoothCutoff` is now there, and `Weights/AveragingKernel` still gives it), harmonic functions composed with holomorphic ones (`Complex/HarmonicComp`), finite separated subsets of totally bounded sets,
  the integral of `1/((x - a)² + y²)`.
- **Scripts for the papers**: `make_challenge.py` handles `open N hiding …` when the names are on several lines, when no name is left to hide (the namespace is still opened), before `in`, and when another namespace
  has a copied declaration with the same name; and it keeps a local notation that the statements use, also when a variable of the notation has the last name of a declaration of the library; an entry `simp NAME` or `push_cast NAME` of the key `without` switches off a lemma that a proof inside a definition would use. Six new test cases, which fail with the script of v0.5.0.

## v0.5.0 (2026-12-25): Monge–Ampère densities and Bergman measures, torus, Riemannian manifolds

Only additions in the library; the names of v0.4.0 do not change, and papers of v0.4.0 build without changes (tried with two).

- **Pluripotential theory in `ℂⁿ`** (`Pluripotential/`, namespace `AnalysisToolkit.Pluripotential`): complex Hessian and Monge–Ampère density of smooth functions, their mass and weak continuity, integration
  by parts with the Piola identity; smoothing of uniformly continuous functions with the sub-mean value property; polynomial envelopes, for the weight `0` continuous for convex sets of `ℝⁿ` with interior points; Gram
  determinants and Bergman functions of polynomials of degree at most `k`; the theorem of Berman, Boucksom and Witt Nyström on the convergence of the Bergman measures, and the existence of the Monge–Ampère
  measure of the envelope, both for a compact set of `ℝⁿ` whose envelope is finite with logarithmic growth (`HasGrowthBound`) and continuous, and a measure with the Bernstein–Markov property.
- **The torus** (`Torus/`), with finitely or countably many variables: monomials and Fourier coefficients for the Haar probability measure of `ι → Circle`, which is the product of those of the circles;
  uniqueness of the coefficients of integrable functions and of finite measures; independence of the monomials with linearly independent frequencies; averages over translations; Fejér means; the Hardy spaces
  `H^p`, `p ≥ 1`, as closed subspaces of `L^p`; density of the polynomials in `L^p` and in `H^p`, `1 ≤ p < ∞`; Fourier multipliers, `1 ≤ p ≤ ∞`; `f ≠ 0` almost everywhere for `f ≠ 0` in `H^p`, `p ≥ 1`; and the
  relation with the coefficients of Mathlib. Also the characterization of orthogonality in `L^p`, `1 ≤ p < ∞`, by an integral, on any measure space (`Measures/LpOrthogonality`); for `p = 1` the necessity
  assumes `f ≠ 0` almost everywhere.
- **Riemannian manifolds** (`Manifold/`): volume, gradient, Laplacian and eigenbases of the Laplacian in terms of Mathlib only (`Manifold/Defs`), so that a statement file can copy
  them, and the proofs that they agree with those of Tau Ceti: uniqueness of the volume on Lindelöf (for instance second countable) manifolds and its finiteness on
  compact ones, existence of an eigenbasis on a nonempty compact connected manifold of positive dimension, Parseval's identity, `lam_i → ∞` on compact manifolds.
- **Scripts for the papers**, each repair with a test that fails with the scripts of v0.4.0:
  - `make_challenge.py`: definitions from a file that is not a `module`; new keys `also` (declarations that Lean unfolds, such as coercions) and `without` (instances of Mathlib that the source of a definition did not import).
  - `setup_packages.sh` has no local paths: it looks for the folder `toolkit-releases` next to the paper or above it, and uses the package store of the release.
  - `merge_impl.sh` can run in a worktree. The folder has a `.gitignore` for `__pycache__`: copy it with `cp -r …/consumer/. scripts/`.
  - New: `AllAxioms.lean` (the axioms of all the constants of a project, not only of the main theorems) and `check_results.py` (which numbered results of the PDF are not in the list of theorems).

## v0.4.0 (2026-12-24): scripts for the papers; sphere, kernels, determinantal processes

Only additions in the library; the names of v0.3.0 do not change, and a paper of v0.3.0 builds without changes.

- **Exponential type**: M. Riesz's interpolation formula, Bernstein's inequality with the sharp constant in the uniform norm (also with values in a normed space) and in `L^p`, `1 ≤ p ≤ ∞`, the
  inequality of Duffin and Schaeffer, and compactness: bounded sequences in `PW_t^p` have subsequences that converge locally uniformly, with the limit in the space.
- **Weak limits of sets** in metric spaces: compactness, uniqueness, separation, counting and sums in the limit. Tails of the Poisson distribution.
- **Reproducing kernels of finite dimensional spaces** of functions, real or complex: orthonormal bases, extremal property of the diagonal, trace, off-diagonal estimate; frames, dual frames and
  biorthogonal families; one-sided weak limits of measures tested with Lipschitz functions.
- **Determinantal processes** of a projection kernel with finite trace: joint intensities, mean, covariance and variance of linear statistics, number of points in a set and its concentration.
- **The sphere `𝕊²` in the plane**: chordal distance, rotations, invariant measure, polynomials with weight and their reproducing kernel, relation with the unit sphere of `ℝ³`.
- **The sphere `𝕊^d`**: geodesic distance, caps and their measure, polynomials of degree at most `L`, spherical harmonics, dimensions, Bernstein's inequality with the constant `L`. Bernstein's
  inequality for trigonometric polynomials with the sharp constant. Balls of doubling measures.
- **Scripts for the papers**, with the repairs that the projects had made in their own copies, and tests (`tests/scripts/`). They work in any paper without editing them.
  - `make_challenge.py`: keeps `include`, `omit … in`, `variable … in`, `set_option … in`, local instances and local notations; removes from `open N (a b)` the names that are not copied; accepts
    `let … :=` and `by` in a statement; copies what a shared auxiliary proof needs; declares the namespaces that are only opened; new key `hidden` for definitions with a body that is not
    exposed; refuses to write over the root module. The definitions and theorems of a module are now together, so a challenge file made again looks different from the old one.
  - `run_comparator.sh`: temporary files on the disk of the project, `--split N` and lists of theorems for papers that do not fit in the memory cap, locks released while it waits for memory.
  - `lbuild --file` uses the options of the lakefile, linters included.
  - New: `check_statements.py`, `check_names.py`, `check_binders.py`, `long_proofs.py`, `rewrap.py`, `gen_root.py`, `new_worktree.sh`, `merge_impl.sh`, `set_identity.sh`,
    `build_tauceti_module`, `KernelProfile.lean`, `NatBinders.lean`.

## v0.3.0 (2026-12-22): Paley–Wiener spaces

Only additions; the names of v0.2.0 do not change, and a paper of v0.2.0 builds without changes.

- Entire functions of exponential type (`IsExpTypeLE`) and the spaces `paleyWienerLp t p`, `0 < p ≤ ∞`.
- The Paley–Wiener theorem for `p = 2`, with a proof that `lake comparator` can check within 12 GB (that of Tau Ceti cannot be checked), and for `1 ≤ p ≤ ∞` with the
  Fourier transform of tempered distributions.
- The Plancherel–Pólya inequality for `0 < p ≤ ∞` and its consequences: pointwise bounds, inclusions, sums over separated sets and families, and Bernstein's inequality in `L^p` with a
  constant that is not sharp.
- For `PW_t²`: Parseval's identity and interpolation on a lattice. For all `p`: division by a zero and moving a zero. Jensen's inequality for finitely many zeros, also for functions of
  exponential type, and the uniqueness theorem for perturbed lattices.
- The comparison of dimensions of Ramanathan and Steger, the bound `∫ exp(-m{h ≤ h(a)}) dm(a) ≤ 1`, and the sum of `θ⁻²` over a separated family of real numbers.
- Polynomials on the unit circle: Bernstein's inequality in `L^p`, `0 < p ≤ ∞`, with the sharp constant; M. Riesz's theorem; Hardy's monotonicity of the integral means; the Plancherel–Pólya
  inequality for points on the circle or at distance `O(1/n)` from it, with a bounded number of points in each disc of radius `1/n`, and the converse, which says that the condition is necessary.
- `BallGeometry.secondCountableTopology` has low priority, so that a definition on `ℂ` finds the instance of Mathlib, as in a file that imports only Mathlib.
- Scripts for the papers: `make_challenge.py` copies definitions that contain proofs, also when the proof is private to its module; `check_constants.sh`, with
  `DumpConstants.lean`, replaces `CompareConstants.lean`: less memory, proofs inside definitions included, and it always ends with `OK` or `FAILED`. `lbuild` and `run_comparator.sh` wait until there is
  enough free memory.

## v0.2.0 (2026-12-22): weights and sequences

Only additions; the names of v0.1.0 do not change.

- Geometry of the disc: triangle inequalities and automorphisms for the pseudohyperbolic and the hyperbolic distance, hyperbolic area.
- Subharmonic weights with their Riesz measure (`IsSubharmonicWeight`), holomorphic approximation of a weight on a disc, local estimates of `|f|^p e^{-φ}`.
- Radial averaging and smoothing kernels, regularized weights, local potentials and their Laplacian, potentials in the disc and in the plane.
- Holomorphic functions with prescribed modulus and zeros (`IsWeakLogModulus`).
- Separated sequences for a distance given as a function, counting, sums over separated sequences, Carleson measures in the disc and on the line.
- Beurling densities in one general form, with a lemma for each definition of the finished papers.
- Locally doubling measures, porous sets, the radius of mass one, integrals against doubling measures, moment matching.
- Scripts for the papers: the generated challenge file separates the parts that come from different files (with the script of v0.1.0 the comparator could say
  `Const does not match` for definitions with numerals), and `CompareConstants.lean` lists all the constants that differ in a few seconds.

## v0.1.0 (2026-12-22): core

First release. Lean v4.37.0-rc2, Mathlib `a7bad5ae`, Tau Ceti `b1f62893`.

- Wirtinger calculus: `dz`, `dbar`, `ddbar`, second derivatives, integration by parts.
- Weak solutions of the d-bar equation, equivalence with Tau Ceti's notion, Weyl's lemma.
- Cauchy transform and Pompeiu's formula, for Tau Ceti's `cauchyTransform`.
- Integrals in polar coordinates and of radial functions.
- Weak Laplacian, Weyl's lemma in its classical form, logarithmic potentials.
- Local estimates of holomorphic functions, a removable singularity theorem.
- Hörmander's weighted L² theorem in one variable, with the Bochner–Kodaira identity and a corollary on holomorphic approximation.
- Index, checked against the compiled library; scripts for the papers that use the library.
