import Lean
import Lean.Replay

/-!
Replay the dependency closure of the public theorems. Collect the
dependencies by reading constants, then give them to a separate kernel
environment. In particular, do not preload the arithmetic export as a
trusted import. Include all constructors of every inductive family.
-/
open Lean

private def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def roots : Array Name :=
  #[`ER.elekes_ronyai, `ER.numberFieldER, `ER.numberFieldMovingInput,
    `ER.movingInput, `ER.integerER, `ER.integerER_via_moving, `ExpectedNumberFieldBound]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let empty := args == ["--empty"]
  let base ← if empty then mkEmptyEnvironment else importModules #[{module := `Mathlib}] {} 0
  let src ← importModules #[{module := `Expected}, {module := `ElekesRonyai}] {} 0
  for n in roots do
    if base.contains n then throw <| IO.userError s!"Unexpected existing target {n}"
  let mut todo := roots
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if base.contains n || fresh.contains n then continue
    let some ci := src.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {n}"
    if let .axiomInfo _ := ci then
      if !empty || !#[`propext, `Classical.choice, `Quot.sound].contains n then
        throw <| IO.userError s!"Unexpected axiom {n}"
      found := found.insert n
    fresh := fresh.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      todo := todo.push dep
    if let .inductInfo v := ci then
      todo := todo ++ v.all.toArray ++ v.ctors.toArray
  report s!"Lean {Lean.versionString}, empty base = {empty}"
  report s!"Replaying {fresh.size} declarations, explicit axioms added: {found.toList}"
  let k ← base.toKernelEnv.replay fresh
  for n in roots do
    if n == `ExpectedNumberFieldBound then continue
    let some (.thmInfo th) := k.find? n | throw <| IO.userError s!"Expected a theorem: {n}"
    unless th.levelParams.isEmpty do throw <| IO.userError s!"Unexpected level parameters: {n}"
    report s!"Kernel checked {n}"
  for n in [`ER.elekes_ronyai, `ER.numberFieldER] do
    let check : Declaration := .thmDecl {
      name := `verifiedNumberFieldResult, type := mkConst `ExpectedNumberFieldBound
      value := mkConst n, levelParams := [] }
    match k.addDeclCore 0 0 check (cancelTk? := none) with
    | .error _ => throw <| IO.userError s!"The statement does not match {n}"
    | .ok _ => report s!"Kernel checked {n} : ExpectedNumberFieldBound"
