import ER.AltDifferential
import ER.AltRegular
import ER.AltInterior

/-!
# An internal minor for the alternating program

Transport the regular point using the layout's path labels. The gate
equivalence reindexes both rows and columns of the square minor, so its
determinant is unchanged.
-/

namespace ER.Alternating.Grid.Layout

open MvPolynomial Program

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)

theorem regular_minor_of_columns (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {r : ℕ → ℕ}
    (column : Column K L s → Vertex a b m)
    (v_column : ∀ x, D.v (column x) = x.val)
    (column_ne_pin : ∀ x j, column x ≠ D.g.pin j)
    (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    ∃ (x : Vertex a b m → k) (p : Fin m → Vertex a b m),
      (∀ v, x v ≠ 0) ∧
      (∀ i, aeval x (D.g.vertexPoly (D.powers k r) i) = 0) ∧
      (∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (D.powers k r i)) ≠ 0) ∧
      (∀ i j, p i ≠ D.g.pin j) ∧
      ((D.g.vertexJacobian (D.powers k r) x).submatrix id p).det ≠ 0 := by
  obtain ⟨Z,f,hZ,he,hm⟩ := regular_point (s := s) k hK hL hr
  let p : Fin m → Vertex a b m := fun i => column (f (D.e i))
  have hz (v : Vertex a b m) : D.place Z v ≠ 0 := hZ _ _
  refine ⟨D.place Z,p,hz,D.powers_vanish he,?_,fun i j => column_ne_pin _ j,?_⟩
  · intro i
    apply D.powers_partial hr
    intro j
    fin_cases j
    · exact hz _
    · exact hz _
  · let A : Matrix (Gate K L s) (Gate K L s) k :=
      Matrix.of fun g h => regularRow r Z g.val (f h)
    have hA : (D.g.vertexJacobian (D.powers k r) (D.place Z)).submatrix id p =
        A.submatrix D.e D.e := by
      ext i j
      exact D.powers_entry Z r i (f (D.e j)) (p j) (v_column _)
    rw [hA,Matrix.det_submatrix_equiv_self]
    exact hm

/-- The alternating power system has a regular solution with every
coordinate nonzero and a full row minor supported away from the pins. -/
theorem regular_minor (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {r : ℕ → ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    ∃ (x : Vertex a b m → k) (p : Fin m → Vertex a b m),
      (∀ v, x v ≠ 0) ∧
      (∀ i, aeval x (D.g.vertexPoly (D.powers k r) i) = 0) ∧
      (∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (D.powers k r i)) ≠ 0) ∧
      (∀ i j, p i ≠ D.g.pin j) ∧
      ((D.g.vertexJacobian (D.powers k r) x).submatrix id p).det ≠ 0 :=
  D.regular_minor_of_columns k D.column D.v_column D.column_ne_pin hK hL hr

end ER.Alternating.Grid.Layout
