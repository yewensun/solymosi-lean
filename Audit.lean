import Solymosi
import Targets

example : Targets.Diagonal := Solymosi.solymosi
example : Targets.Sums := Solymosi.sums
example : Targets.Products := Solymosi.products
example : Targets.Squares := Solymosi.ruzsa
example : Targets.IntegerSquares := Solymosi.integerRuzsa
example : Targets.Obstruction := Solymosi.Counter.arbitrarily_large
example : Targets.Descent := Solymosi.descent
example : Targets.Rational := Solymosi.rational
example : Targets.DegreeTwo := Solymosi.Counter.degree
example : Targets.Nonexceptional := Solymosi.Counter.notExceptional
example : Targets.LinearForm := Solymosi.linear_map_iff
example : Targets.ShiftedPowers := Solymosi.shifted_map_iff

#print axioms Solymosi.diagonal
#print axioms Solymosi.solymosi
#print axioms Solymosi.nonlinearSum
#print axioms Solymosi.linearSum
#print axioms Solymosi.product
#print axioms Solymosi.sums
#print axioms Solymosi.products
#print axioms Solymosi.descent
#print axioms Solymosi.numberField
#print axioms Solymosi.rational
#print axioms Solymosi.ruzsa
#print axioms Solymosi.integerRuzsa
#print axioms Solymosi.Counter.arbitrarily_large
#print axioms Solymosi.Counter.counterexample
#print axioms Solymosi.Counter.all_sizes
#print axioms Solymosi.Counter.violation
#print axioms Solymosi.Counter.no_two_set_bound
#print axioms ER.elekes_ronyai
#print axioms w823025.w765667
#print axioms Solymosi.Counter.degree
#print axioms Solymosi.Counter.notExceptional
#print axioms Solymosi.linear_map_iff
#print axioms Solymosi.shifted_map_iff
