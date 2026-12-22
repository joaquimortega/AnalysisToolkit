# Changelog

Releases are tags and are never moved. Public names are only added; a name that changes keeps a deprecated alias.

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
