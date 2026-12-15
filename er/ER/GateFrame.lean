import ER.ProgramVertex
import ER.AbsoluteHistory
import ER.SlotDifferential
import ER.ResidueDet

/-!
# Determinants on the space of all vertices
The equation rows annihilate the derivations on the history field. Stacking
them with any new system of differential rows gives a determinant proportional
to the one on the free coordinates, with the same proportionality factor
for all sweeps.
-/
namespace ER.Program
open Matrix MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable {H : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}

noncomputable def gateRows (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) : Matrix (Fin m) (Vertex a b m) E :=
  Matrix.of fun i =>
    Slot.deriv (g.value z) (outX i) (outY i) H -
    Slot.deriv (g.value z) (g.inX i) (g.inY i) H

noncomputable def vertexJac (g : Program a b m) (z : Fin (size a b m) → E)
    (D : Fin (dim a b m) → Derivation k E E) :
    Matrix (Fin (dim a b m)) (Vertex a b m) E :=
  Matrix.of fun i v => D i (g.value z v)

noncomputable def sample (a b m : ℕ) (E : Type) [Field E] :
    Matrix (Fin (dim a b m)) (Vertex a b m) E :=
  Matrix.of fun j v => if v = Sum.inr j then 1 else 0

/-- The determinant using all input coordinates and new X outputs. -/
noncomputable def normalizer (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) : E :=
  ((g.gateRows H z).fromRows (sample a b m E)).det

theorem jac_gateRows (g : Program a b m) (hc : g.CutCompatible H z)
    (D : Fin (dim a b m) → Derivation k E E) :
    g.vertexJac z D * (g.gateRows H z)ᵀ = 0 := by
  ext i j
  apply Slot.sum_deriv_sub (D i) (z := g.value z) (H := H) (G := H)
    (x := outX j) (y := outY j) (x' := g.inX j) (y' := g.inY j)
  rw [value_outX, value_outY, g.value_inX hc, g.value_inY hc]
  exact (hc j).2.symm

theorem jac_sample (g : Program a b m)
    (D : Fin (dim a b m) → Derivation k E E)
    (hd : (Matrix.of fun i j => D i (g.frame z j)) = 1) :
    g.vertexJac z D * (sample a b m E)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr j)]
  · simp only [vertexJac, sample, transpose_apply, Matrix.of_apply, ↓reduceIte, mul_one]
    exact congrFun (congrFun hd i) j
  · intro v _ hv
    simp only [sample, transpose_apply, Matrix.of_apply, ite_eq_right hv, mul_zero]
  · simp

theorem det_stack (g : Program a b m) (hc : g.CutCompatible H z)
    (D : Fin (dim a b m) → Derivation k E E)
    (hd : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (B : Matrix (Fin (dim a b m)) (Vertex a b m) E) :
    ((g.gateRows H z).fromRows B).det =
      g.normalizer H z * (g.vertexJac z D * Bᵀ).det := by
  have eq := ResidueDet.stacked_exact (g.gateRows H z) (g.vertexJac z D)
    B (sample a b m E) (Equiv.refl _) (g.jac_gateRows hc D)
  rw [g.jac_sample D hd, det_one, mul_one] at eq
  exact eq

end ER.Program
