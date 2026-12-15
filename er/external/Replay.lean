import Lean
import Lean.Replay
import ReadProof

/-!
Replay the MIT export on top of the exact local statement and Mathlib.
Overlapping constants always use the imported meaning. No new axiom
is accepted. The new theorem must check against the existing statement.
-/
open Lean

def notice (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [path, out] := args | throw <| IO.userError "expected NDJSON file and output .olean"
  initSearchPath (← findSysroot)
  let target := `w823025.w765667
  let statement := `UniformBombieriLang.Statement
  let env ← importModules #[{module := `Statements.UniformBombieriLang}] {} 0
  let env := env.setMainModule `ArithmeticReplay
  unless env.contains statement && !env.contains target do
    throw <| IO.userError "Unexpected initial environment"
  notice s!"Lean {Lean.versionString}. Reading proof export"
  let cs ← IO.FS.withFile path .read fun h => do
    return (← LeanExport.parseStream (.ofHandle h)).constMap
  let mut fresh := {}
  for (name, ci) in cs do
    if !env.contains name then
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unexpected unsafe or partial declaration: {name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected new axiom: {name}"
      fresh := fresh.insert name ci
  notice s!"Export size: {cs.size} declarations. New: {fresh.size}. Starting kernel replay."
  let k ← env.toKernelEnv.replay fresh
  let some (.thmInfo th) := k.find? target |
    throw <| IO.userError "Missing proof in replayed environment"
  unless th.type == mkConst statement && th.levelParams.isEmpty do
    throw <| IO.userError "Unexpected type of the arithmetic theorem"
  notice s!"Kernel checked {target} : {statement}"
  writeModule (.ofKernelEnv k) out false
  notice "Wrote ArithmeticReplay.olean"
