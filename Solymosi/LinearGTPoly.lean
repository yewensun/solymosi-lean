import ER.SeparatedAdd
import ER.SeparatedDegree

/-! Separated sums and their two derivative evaluations, over any coefficient extension. -/
noncomputable section
namespace Solymosi
open MvPolynomial ER.Separated

variable {k E : Type} [Field k] [Field E] [Algebra k E]

def pairSum (p q : Polynomial k) : Biv k :=
  Polynomial.aeval (X 0) p + Polynomial.aeval (X 1) q

private theorem univ_aeval (p : Polynomial k) (i : Fin 2) (z : Fin 2 → E) :
    aeval z (Polynomial.aeval (X i : Biv k) p) = Polynomial.aeval (z i) p := by
  induction p using Polynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp,hq]
  | monomial _ _ _ => simp

theorem pairSum_aeval (p q : Polynomial k) (x y : E) :
    aeval ![x,y] (pairSum p q) = Polynomial.aeval x p + Polynomial.aeval y q := by
  simp [pairSum,univ_aeval]

theorem pairSum_pderiv_zero (p q : Polynomial k) (x y : E) :
    aeval ![x,y] (pderiv 0 (pairSum p q)) = Polynomial.aeval x (Polynomial.derivative p) := by
  rw [pairSum, map_add, partial_outer, partial_outer, pderiv_X_self, pderiv_X_of_ne one_ne_zero,
    mul_one, mul_zero, add_zero,univ_aeval]
  rfl

theorem pairSum_pderiv_one (p q : Polynomial k) (x y : E) :
    aeval ![x,y] (pderiv 1 (pairSum p q)) = Polynomial.aeval y (Polynomial.derivative q) := by
  rw [pairSum, map_add, partial_outer, partial_outer, pderiv_X_of_ne zero_ne_one, pderiv_X_self,
    mul_zero, mul_one, zero_add,univ_aeval]
  rfl

end Solymosi
