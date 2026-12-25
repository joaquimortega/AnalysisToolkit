/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import Lean

/-!
The axioms of **all** the constants of a project, private ones included, and not only of its main theorems.

`lake env lean --run scripts/AllAxioms.lean ROOT [PREFIX…]`, under the memory cap, after building: it loads the module
`ROOT` and looks at the constants of the modules `PREFIX` and `PREFIX.…` (default: `ROOT`). It prints those that use
something else than `propext`, `Classical.choice` and `Quot.sound` (so also `sorryAx`), and exits with 1 if there are any
or if no module has the prefix. A module that `ROOT` does not import is not seen.
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let root :: rest := args | throw <| IO.userError "usage: ROOT [PREFIX…]"
  let prefixes := (if rest.isEmpty then [root] else rest).map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName }] {} (loadExts := true)
  let go : CoreM UInt32 := do
    let mut total := 0
    let mut bad := 0
    let mut mods := 0
    for m in env.header.moduleNames, d in env.header.moduleData do
      unless prefixes.any (·.isPrefixOf m) do continue
      mods := mods + 1
      for n in d.constNames do
        total := total + 1
        let ax := (← collectAxioms n).filter (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
        unless ax.isEmpty do
          bad := bad + 1
          IO.println s!"{n}: {ax}"
    IO.println s!"{mods} modules, {total} constants, {bad} with other axioms"
    return if bad = 0 && mods ≠ 0 then 0 else 1
  Prod.fst <$> go.toIO { fileName := "", fileMap := default } { env }
