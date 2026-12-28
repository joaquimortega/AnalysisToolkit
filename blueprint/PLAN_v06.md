# Plan of v0.6.0

Same rules as `GUIDE_port.md`, `PLAN_v04.md` and `PLAN_v05.md`. In short: extraction and porting, not new mathematics; the sources are read, never modified; search Mathlib, Tau Ceti and `INDEX.md` by content before keeping a
lemma; names say what the theorem says, without the paper; every public declaration has a docstring with the statement; linter warnings are corrected, not suppressed; the module docstring has a provenance line (MR or arXiv number and file).
Public names of v0.5.0 do not change. **The repository is public**: no local paths, addresses, links to private repositories or texts of papers in committed files and messages.

| Group | Modules | Source | Branch |
|---|---|---|---|
| 1 | `Dbar/Several/` | MR2217685 (six identical copies; the variant of MR3805019 is a subset) | `dbarn` |
| 2 | `Kernels/{Lagrange,Fekete}` | MR3459956, MR2956935, MR3831027, MR2726443 | `fekete` |
| 3–6, 8, 9 | to be written after the surveys | | |
| 7, 10 | manifolds: written by their maintainer; definitions of `Manifold/` | | `spectral`, `coarea` |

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
