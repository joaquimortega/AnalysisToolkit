# Plan of v0.5.0

Same rules as `GUIDE_port.md` and `PLAN_v04.md` (read both first). In short: extraction and porting, not new mathematics; the sources are read, never modified; search Mathlib and Tau Ceti by content before
keeping a lemma; names without the paper; every public declaration has a docstring that says the statement; no linter warning, corrected and not suppressed; provenance line (MR number and file) in the module docstring.

**The repository is public**: no local paths, no addresses, no text of papers in any committed file or message.

| Branch | Modules | Source | Users |
|---|---|---|---|
| `v05` | `Pluripotential/` | MR4348905, `Pluripotential/`; namespace `AnalysisToolkit.Pluripotential` | MR4348905, MR3805019 |
| `torus` | `Torus/`, `Measures/LpOrthogonality` | MR4608510, `HilbertPoints/Torus/` and the definitions in `HilbertPoints/Defs.lean` (copied from MR4386412 and extended) | MR4386412, MR4608510; the uniqueness theorem on the circle also MR3858278, MR4198688 |
| `manifold` | `Manifold/{Defs,Basic,Eigenbasis}` | MR4224354 and MR4805837, `ManifoldDefs.lean` and the lemmas that relate the definitions with those of Tau Ceti | MR4224354, MR4805837 |

- **torus**: `ι → Circle` with `ι` countable, finite or infinite, with the Haar probability measure. In: monomials, Fourier coefficients, their uniqueness, orthogonality, image of the measure under independent monomials and
  rotations, averages over translations, Fejér means and density of the polynomials in `H^p`, multipliers from polynomials to `L^p` (`p = ∞` included), Shapiro's characterization of orthogonality in `L^p` on a measure
  space, uniqueness theorem for `H^1` on the circle and `f ≠ 0` a.e. for `f` in `H^1` of the torus. Out: contractive projection sets, cosets, Hilbert points, and whatever is needed only for them. Names must say "torus" where a short
  name could collide. Relate the definitions with those of Mathlib (`fourierCoeff`, `AddCircle.haarAddCircle`, `UnitAddTorus`) where a lemma is short.
- **manifold**: the volume of a Riemannian metric in charts, gradient, Laplacian, eigenfunctions and eigenbases of the Laplacian, all in terms of Mathlib only (`Defs`), and the theorems that they agree with those of
  Tau Ceti, uniqueness and finiteness of the volume, and `lam_i → ∞` (`Basic`). The kernel and the discrepancy stay in the papers.
