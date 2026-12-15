import ER.ProgramVertex
import ER.GenericBoundary
import ER.AbsoluteHistory

/-!
# The vertex equations of a replacement program

Every gate may have its own polynomial. The variables are the initial
and newly created vertices. Reconstruct the full list of cuts by reading
the vertex that is live at each position.
-/

noncomputable section

namespace ER.Program

open MvPolynomial

variable {a b m : ℕ} (g : Program a b m)
variable {k E : Type}

/-- The ordered initial and final vertices of the program. -/
def pin : Fin (width a b) ⊕ Fin (width a b) → Vertex a b m :=
  Sum.elim start g.finish

/-- Read a vertex assignment at all cuts. -/
def trajectory (x : Vertex a b m → E) : Fin (size a b m) → E := fun l =>
  let p : Fin (m+1) × Fin (width a b) := finProdFinEquiv.symm l
  x (g.live p.1 p.2)

@[simp] theorem cut_trajectory (x : Vertex a b m → E)
    (t : Fin (m+1)) (j : Fin (width a b)) :
    cut (g.trajectory x) t j = x (g.live t j) := by
  simp [cut,trajectory,cell]

variable [CommRing k] [CommRing E] [Algebra k E]

/-- Input value minus output value at the chosen gate. -/
def vertexPoly (F : Fin m → MvPolynomial (Fin 2) k) (i : Fin m) :
    MvPolynomial (Vertex a b m) k :=
  aeval ![X (g.inX i),X (g.inY i)] (F i) -
    aeval ![X (outX i),X (outY i)] (F i)

/-- The Jacobian with one row per gate and one column per vertex. -/
def vertexJacobian (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E) :
    Matrix (Fin m) (Vertex a b m) E :=
  Matrix.of fun i j => aeval x (pderiv j (g.vertexPoly F i))

theorem aeval_vertexPair (P : MvPolynomial (Fin 2) k) (x : Vertex a b m → E)
    (i j : Vertex a b m) :
    aeval x (aeval ![(X i : MvPolynomial (Vertex a b m) k),X j] P) = aeval ![x i,x j] P := by
  rw [comp_aeval_apply]
  congr 2
  funext l
  fin_cases l <;> simp

theorem aeval_vertexPoly (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E)
    (i : Fin m) :
    aeval x (g.vertexPoly F i) =
      aeval ![x (g.inX i),x (g.inY i)] (F i) -
      aeval ![x (outX i),x (outY i)] (F i) := by
  rw [vertexPoly,map_sub,aeval_vertexPair,aeval_vertexPair]

end ER.Program
