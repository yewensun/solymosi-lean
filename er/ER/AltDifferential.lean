import ER.AltRow
import ER.AltPowers
import ER.VertexSystem

/-!
# Identifying the two descriptions of the alternating Jacobian

At a point constant across the lanes of each block, the formal partial
derivative in an interior vertex is the corresponding entry of the
pinned matrix. The labels of the layout determine the parity order.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open MvPolynomial Program

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
variable {k : Type} [Field k] {r : ℕ → ℕ}

def place (Z : ℕ → ℕ → k) (u : Vertex a b m) : k := Z (D.v u).1.1.1 (D.v u).2

theorem powers_vanish {Z : ℕ → ℕ → k}
    (he : ∀ j i, i < L → Z j i + Z j (i+1)^r i = Z (j+1) i + Z (j+1) (i+1)^r i)
    (i : Fin m) : aeval (D.place Z) (D.g.vertexPoly (D.powers k r) i) = 0 := by
  rw [aeval_vertexPoly,sub_eq_zero]
  have h := he (D.e i).val.1.1 (D.e i).val.1.2 (mem_gates.mp (D.e i).property).2.1
  by_cases hv : (D.e i).val.1.2 % 2 = 0 <;>
    simpa [powers,place,D.xIn,D.yIn,D.xOut,D.yOut,Grid.xIn,Grid.yIn,
      Grid.xOut,Grid.yOut,left,right,hv] using h

private theorem coord_partial (Z : ℕ → ℕ → k) (u w : Vertex a b m) :
    aeval (D.place Z) (pderiv w (X u : MvPolynomial (Vertex a b m) k)) =
      if D.v w = D.v u then 1 else 0 := by
  by_cases h : u = w
  · simp [h]
  · have hn : D.v w ≠ D.v u := fun e => h (D.inj e.symm)
    simp [pderiv_X_of_ne h,hn]

private theorem ordered_entry (Z : ℕ → ℕ → k)
    (r : ℕ → ℕ) (q : Index s) (j : ℕ) (u v w : Vertex a b m)
    (hu : D.v u = (q,j)) (hv : D.v v = (q,j+1)) :
    aeval (D.place Z) (pderiv w ((X u + X v ^ r j) : MvPolynomial (Vertex a b m) k)) =
      if q = (D.v w).1 then regularPartial r Z q.1.1 j (D.v w).2 else 0 := by
  rw [map_add,pderiv_pow,map_add,map_mul,map_mul,map_natCast,map_pow,aeval_X,
    coord_partial,coord_partial,hu,hv]
  have hz : D.place Z v = Z q.1.1 (j+1) := by rw [place,hv]
  rw [hz]
  generalize D.v w = t
  rcases t with ⟨p,i⟩
  by_cases hp : q = p
  · subst p
    by_cases hi : i = j
    · simp [hi,regularPartial]
    · by_cases hj : i = j+1 <;> simp [hi,hj,regularPartial]
  · simp [hp,Ne.symm hp]

private theorem slot_entry (Z : ℕ → ℕ → k) (r : ℕ → ℕ)
    (i : Fin m) (q : Index s) (u v w : Vertex a b m)
    (hu : D.v u = (q,if (D.e i).val.1.2 % 2 = 0 then (D.e i).val.1.2 else (D.e i).val.1.2+1))
    (hv : D.v v = (q,if (D.e i).val.1.2 % 2 = 0 then (D.e i).val.1.2+1 else (D.e i).val.1.2)) :
    aeval (D.place Z) (pderiv w (aeval ![X u,X v] (D.powers k r i) : MvPolynomial (Vertex a b m) k)) =
      if q = (D.v w).1 then regularPartial r Z q.1.1 (D.e i).val.1.2 (D.v w).2 else 0 := by
  by_cases h : (D.e i).val.1.2 % 2 = 0
  · simp [h] at hu hv
    simp only [powers,h,↓reduceIte,map_add,map_pow,aeval_X,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simpa only [map_add] using D.ordered_entry Z r q (D.e i).val.1.2 u v w hu hv
  · simp [h] at hu hv
    simp only [powers,h,↓reduceIte,map_add,map_pow,aeval_X,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simpa only [map_add] using D.ordered_entry Z r q (D.e i).val.1.2 v u w hv hu

theorem powers_entry (Z : ℕ → ℕ → k) (r : ℕ → ℕ) (i : Fin m)
    (x : Column K L s) (w : Vertex a b m) (hw : D.v w = x.val) :
    D.g.vertexJacobian (D.powers k r) (D.place Z) i w = regularRow r Z (D.e i).val x := by
  rw [vertexJacobian,Matrix.of_apply,vertexPoly,map_sub,map_sub,
    D.slot_entry Z r i (left K (D.e i).val) _ _ w (D.xIn i) (D.yIn i),
    D.slot_entry Z r i (right K (D.e i).val) _ _ w (D.xOut i) (D.yOut i),hw]
  rfl

end ER.Alternating.Grid.Layout
