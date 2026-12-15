import ER

open Lean

-- Check the actual dependencies, including all the supporting modules.
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  let mut roots : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    let mod := m.module
    if !((`ER).isPrefixOf mod) && mod != `Statements.UniformBombieriLang then
      continue
    roots := roots.insert mod
    for n in data.constNames, ci in data.constants do
      checked := checked + 1
      if ci.isTheorem then thms := thms + 1
      for ax in ← Lean.collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unapproved axiom {ax} in {n}"
  if checked == 0 then throwError "No declarations found"
  logInfo m!"Dependency audit passed for {checked} declarations ({thms} theorem declarations, including generated ones) in {roots.toList.length} modules."

#print ER.NumberFieldER
#print ER.ComplexSpecial
#print ER.NF.MovingInput
#check ER.NF.numberFieldER_of_moving
#check ER.fixedGeometry
#print axioms ER.fixedGeometry
#print axioms ER.NF.numberFieldER_of_moving
#print axioms ER.NF.movingInput_of_fixed
#print axioms ER.NumberFieldER.integer
#print ER.IntegerER
#print ER.Special
#print ER.FamilyInput
#print ER.GeometricDichotomy
#check ER.integerER_of_families
#check ER.integerER_of_geometry
#check ER.network_threshold
#check ER.row_quadratic

#print axioms ER.integerER_of_families
#print axioms ER.integerER_of_geometry
#print axioms ER.path_count
#print axioms ER.Chart.network
#print axioms ER.peel
#print axioms ER.kernel_exists
#print axioms ER.lang_off_exception
#print axioms ER.row_quadratic
#print axioms ER.generic_subsequence_prime
#print axioms ER.Ramification.classify_of_genus
#print axioms ER.SmallDegrees.quartic_from_galois
#print axioms ER.SmallDegrees.quintic_from_galois
#print axioms ER.Alternating.Grid.pinned_jacobian_complex
#print axioms ER.Alternating.cost_of_pole
#print axioms ER.OneRoot.Valued.Collision.orders
#print axioms ER.Variation.Dyadic.rectangle_orders
#print axioms ER.Operator.Sweep.collision_bound
#print axioms ER.BinomialLimit.form_I
#print axioms ER.DoubleLimit.family_eval
#print axioms ER.RectangleRank.jacobian_rank

#print ER.MovingInput
#print ER.MovingGrid
#print ER.Program.FormsAt
#print ER.RowFormsAt
#print ER.AtGeneric
#print ER.JointlyGeneric
#print ER.HasCoordinateForms
#print ER.PluricanonicalData
#check ER.integerER_of_moving
#check ER.Program.moving_field_test
#check ER.Sharp.no_quadratic_constant

#print axioms ER.integerER_of_moving
#print axioms ER.Program.moving_field_test
#print axioms ER.Program.chart
#print axioms ER.uniform_avoid
#print axioms ER.equations_list
#print axioms ER.eq_plane_curve
#print axioms ER.rowGeometry_of_nonspecial_factor_forms
#print axioms ER.Indecomp.complexify
#print axioms ER.nonspecial_complexify
#print axioms ER.RectangleRank.nonseparated_witness
#print axioms ER.Sharp.no_quadratic_constant

-- Identify which local files enter the term. Include private declarations,
-- and do not follow dependencies back into Mathlib (it cannot import ER).
run_cmd do
  let env ← getEnv
  let mut modules : Std.HashMap Name Name := {}
  let mut all : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    if !(`ER).isPrefixOf m.module && m.module != `Statements.UniformBombieriLang then
      continue
    for n in data.constNames do
      modules := modules.insert n m.module
      all := all.insert m.module
  for target in [``ER.fixedGeometry, ``ER.NF.numberFieldER_of_moving, ``ER.NF.movingInput_of_fixed] do
    let mut used : NameSet := {}
    let mut seen : NameSet := {}
    let mut queue := #[target]
    for _ in [:modules.size + 1] do
      if queue.isEmpty then break
      let n := queue.back!
      queue := queue.pop
      let some ci := env.find? n | throwError "missing {n}"
      let some m := modules[n]? | throwError "not local: {n}"
      used := used.insert m
      seen := seen.insert n
      for dep in ci.getUsedConstantsAsSet do
        if modules.contains dep && !seen.contains dep then
          seen := seen.insert dep
          queue := queue.push dep
    unless queue.isEmpty do throwError "incomplete traversal"
    logInfo m!"Local module dependencies of {target}: {used.toList}"
    logInfo m!"Modules reached by {target}: {used.toList.length} of {all.toList.length}"
