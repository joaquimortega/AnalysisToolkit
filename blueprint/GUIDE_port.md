# Guide for porting a topic into AnalysisToolkit

Goal: extraction and porting, not new mathematics. Sources are sibling projects of `/data/lean/papers-lean` (READ ONLY, Apache-2.0, same author),
mostly on Lean v4.36.0; the library is on v4.37.0-rc2 and uses the module system.

## Rules for the content
- Search Tau Ceti and Mathlib before porting a lemma (`grep -rn` in `.lake/packages/TauCeti/TauCeti` and `.lake/packages/mathlib/Mathlib`). If one of them has the statement,
  or it follows in a line, do not port it: use theirs. If their proof makes ours shorter, use it. Note what you dropped, and the name that replaces it.
- One definition for each notion; use the ones of `AnalysisToolkit/Complex/Wirtinger/Defs.lean` (`dz`, `dbar`, `ddbar` = ¼Δ, called `lap`/`paperLap` in the sources, `IsWeakDbarSol`)
  and Tau Ceti's `cauchyTransform`, `pseudoHyperbolicExpr`, `hyperbolicDist`. A new definition needs a docstring that states the normalization.
- The copies of a source file differ between projects: `diff` them and take the best version of each lemma (most general, shortest proof).
- Names: Mathlib naming, no names tied to a paper (`theorem1`, `lemma7`, `t3a_…`), no primes for duplicates. Public lemmas only if useful outside the file, with a docstring;
  the others `private`.
- Statements as general as the proof allows for free (value in a normed space `E` instead of `ℂ`, open set instead of `ℂ`, no unused hypotheses).
- Do not weaken a statement or change a normalization silently.

## Form of a file
Copy the header, `module`, `public import`s and layout of `AnalysisToolkit/Complex/Wirtinger/IntegrationByParts.lean`. Files with definitions that others unfold start with
`@[expose] public noncomputable section`; the others with `public section`. Module docstring: title, main definitions and results, `**Provenance.**` (project, file, what changed).
Files below 600 lines, one topic each. Imports: first `public import Mathlib` (the whole of it, needed so that definitions elaborate to the same terms as in a file that imports only Mathlib;
it comes for free through a module of the library), then only the modules of Tau Ceti and of the library that are needed. `python3 scripts/decls.py list|get|except FILE NAME…` lists and extracts declarations.
No `sorry`, `axiom`, `native_decide`; no `set_option linter…`, no `maxHeartbeats` above 400000; no linter warning: correct the code.

## Mechanics
Work only in your worktree and branch. Build with `scripts/lbuild AnalysisToolkit.X.Y`, or elaborate a scratch file with `scripts/lbuild --file scratch/x.lean` (memory cap, one build at a
time for the whole project: keep runs short, import only what you need). Never run plain `lake build`, `lake update`, `lake clean`, `lake exe cache get`. The package store is mounted
read-only, and nobody may write there: import a Tau Ceti module only if `.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti/….olean` exists already. If it does not, do not
try to compile it, neither in the store nor in a copy: port the proof from the source project and mention it in the module docstring and in the report (name and module of the Tau Ceti
result). Known not to be compiled: `Analysis.Complex.Pompeiu.Weak`, `Analysis.Complex.Pompeiu.Lp`, `Analysis.Complex.Wirtinger.Laplacian`. Never modify anything in `.lake/packages` nor in a sibling project.
Commit often, staging files by name, with messages ending in `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`. Do not push. Do not edit `AnalysisToolkit.lean` nor files of other topics;
if you need a change there, say so in the report.

## Report (final message)
Files with their public declarations; what was dropped and what replaces it (Mathlib or Tau Ceti name); statements changed with respect to the source and why; last lines of the build of
your modules, without warnings; anything not finished.
