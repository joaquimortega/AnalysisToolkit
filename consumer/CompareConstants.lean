/-
Quick check before `run_comparator.sh`: compares each constant of the challenge file with the one of
the same name in the project (type, value of the definitions, and height), and lists the differences.
It takes seconds and shows all the differences at once; it does not replace the comparator.

  lake env lean --run scripts/CompareConstants.lean MyPaperChallenge MyPaper

Both modules must be built.
-/
import Lean
open Lean

/-- The height of a definition, as text. -/
def height : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => toString n

/-- Compare the constants of the module `args[0]` with those of the environment of `args[1]`. -/
def main (args : List String) : IO UInt32 := do
  let [challenge, root] := args | throw <| IO.userError "usage: CompareConstants Challenge Root"
  initSearchPath (← findSysroot)
  let ch ← importModules #[{ module := challenge.toName, importAll := true }] {} (loadExts := false)
  let pr ← importModules #[{ module := root.toName, importAll := true }] {} (loadExts := false)
  let some k := ch.getModuleIdx? challenge.toName | throw <| IO.userError "no such module"
  let mut bad := 0
  let names := ch.header.moduleData[k.toNat]!.constNames
  for c in names do
    let some (i : ConstantInfo) := ch.find? c | continue
    let mut what := #[]
    match pr.find? c with
    | none => what := #["is not in the project"]
    | some (j : ConstantInfo) =>
      if i.type != j.type then what := what.push "type"
      if let .defnInfo a := i then
        if let .defnInfo b := j then
          if a.value != b.value then what := what.push "value"
          if height a.hints != height b.hints then
            what := what.push s!"height {height a.hints} ≠ {height b.hints}"
    unless what.isEmpty do
      bad := bad + 1
      IO.println s!"{c}: {", ".intercalate what.toList}"
  IO.println s!"{names.size} constants, {bad} different"
  return if bad == 0 then 0 else 1
