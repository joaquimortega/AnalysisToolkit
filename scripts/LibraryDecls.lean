/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import Lean

/-!
`lake env lean --run scripts/LibraryDecls.lean` prints the names of the public declarations of the
compiled library, for `gen_index.py`. With `--axioms` it checks instead that no declaration of the
library, private ones included, uses axioms other than `propext`, `Classical.choice`, `Quot.sound`.
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `AnalysisToolkit }] {} (loadExts := true)
  let bad ← IO.mkRef 0
  let total ← IO.mkRef 0
  let go : CoreM Unit := do
    for m in env.header.moduleNames, d in env.header.moduleData do
      unless (`AnalysisToolkit).isPrefixOf m do continue
      for n in d.constNames do
        if args.contains "--axioms" then
          total.modify (· + 1)
          let ax := (← collectAxioms n).filter (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
          unless ax.isEmpty do
            bad.modify (· + 1)
            IO.println s!"{n}: {ax}"
        else
          if isPrivateName n || n.isInternalDetail then continue
          if (← findDeclarationRanges? n).isNone then continue
          -- fields and constructors belong to their structure
          if (env.getProjectionFnInfo? n).isSome then continue
          if isAuxRecursor env n || isNoConfusion env n then continue
          match env.find? n with | some (.ctorInfo _) | some (.recInfo _) => continue | _ => pure ()
          IO.println n
  let _ ← go.toIO { fileName := "", fileMap := default } { env }
  if args.contains "--axioms" then
    IO.println s!"{← total.get} declarations, {← bad.get} with other axioms"
  return if (← bad.get) = 0 then 0 else 1
