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

private def proofs : Array Name := #[
  `Solymosi.diagonal,
  `Solymosi.solymosi,
  `Solymosi.nonlinearSum,
  `Solymosi.linearSum,
  `Solymosi.product,
  `Solymosi.sums,
  `Solymosi.products,
  `Solymosi.descent,
  `Solymosi.numberField,
  `Solymosi.rational,
  `Solymosi.ruzsa,
  `Solymosi.integerRuzsa,
  `Solymosi.Counter.arbitrarily_large,
  `Solymosi.Counter.counterexample,
  `Solymosi.Counter.all_sizes,
  `Solymosi.Counter.violation,
  `Solymosi.Counter.no_two_set_bound,
  `ER.elekes_ronyai,
  `w823025.w765667,
  `Solymosi.Counter.degree,
  `Solymosi.Counter.notExceptional,
  `Solymosi.linear_map_iff,
  `Solymosi.shifted_map_iff]

private def targets : Array (Name × Name) := #[
  (`Solymosi.solymosi, `Targets.Diagonal),
  (`Solymosi.sums, `Targets.Sums),
  (`Solymosi.products, `Targets.Products),
  (`Solymosi.ruzsa, `Targets.Squares),
  (`Solymosi.integerRuzsa, `Targets.IntegerSquares),
  (`Solymosi.Counter.arbitrarily_large, `Targets.Obstruction),
  (`Solymosi.descent, `Targets.Descent),
  (`Solymosi.rational, `Targets.Rational),
  (`Solymosi.Counter.degree, `Targets.DegreeTwo),
  (`Solymosi.Counter.notExceptional, `Targets.Nonexceptional),
  (`Solymosi.linear_map_iff, `Targets.LinearForm),
  (`Solymosi.shifted_map_iff, `Targets.ShiftedPowers)]

private def roots := proofs ++ targets.map Prod.snd

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let empty := args == ["--empty"]
  let base ← if empty then mkEmptyEnvironment else importModules #[{module := `Mathlib}] {} 0
  let src ← importModules #[{module := `Targets}, {module := `Solymosi}] {} 0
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
  for n in proofs do
    let some (.thmInfo th) := k.find? n | throw <| IO.userError s!"Expected theorem {n}"
    unless th.levelParams.isEmpty do throw <| IO.userError s!"Unexpected level parameters: {n}"
    report s!"Kernel checked {n}"
  for (n, t) in targets do
    let check : Declaration := .thmDecl {
      name := `verifiedStatement, type := mkConst t
      value := mkConst n, levelParams := [] }
    match k.addDeclCore 0 0 check (cancelTk? := none) with
    | .error _ => throw <| IO.userError s!"Type mismatch for {n} against {t}"
    | .ok _ => report s!"Kernel checked {n} : {t}"
