# Changelog

Releases are tags and are never moved. Public names are only added; a name that changes keeps a deprecated alias.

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
