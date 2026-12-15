import ER.AltPowers
import ER.VertexSystem
import ER.AltFamily

/-!
# Rescaling all vertices of an alternating grid

The center, scale and weight on a vertex depend only on its position.
When the preceding vertex has type Y, interchange the two indeterminates
of the normalized gate polynomial to put its variables in wire order.
-/

namespace ER.Alternating.Grid.Layout

open MvPolynomial
open Program (Vertex outX outY)
open Separated (Biv MovingFactor alternating_family aeval_flip_ext)

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {H : Biv k}

/-- At parameter zero the gate equations are the alternating power
equations. At nonzero parameter the vertex changes recover the original
collisions over every extension of the coefficient field. -/
theorem rescale (h : MovingFactor H) (h' : MovingFactor (Separated.flip H)) :
    ∃ (r : ℕ → ℕ) (P : Fin m → MvPolynomial (Fin 2) (Polynomial k))
      (α c : Vertex a b m → k) (v : Vertex a b m → ℕ),
      (∀ i < L, 2 ≤ r i) ∧
      (∀ i, MvPolynomial.map (Polynomial.evalRingHom (0:k)) (P i) = D.powers k r i) ∧
      (∀ i, c i ≠ 0) ∧
      ∀ (E : Type) [Field E] [Algebra k E] (t : E) (x : Vertex a b m → E),
        t ≠ 0 → (∀ i, eval x
          (D.g.vertexPoly (fun j => (P j).map (Polynomial.aeval t).toRingHom) i) = 0) →
        ∀ i, aeval (fun j => algebraMap k E (α j) + algebraMap k E (c j) * t^(v j) * x j)
          (D.g.vertexPoly (fun _ => H) i) = 0 := by
  obtain ⟨α,c,w,r,Q,hn,hQ⟩ := alternating_family h h' L
  let P (i : Fin m) :=
    let j := (D.e i).val.1.2
    if j % 2 = 0 then Q j else rename (Equiv.swap (0 : Fin 2) 1) (Q j)
  let pos (j : Vertex a b m) := (D.v j).2
  refine ⟨r,P,α ∘ pos,c ∘ pos,w ∘ pos,fun i hi => (hQ i hi).1,?_,fun _ => hn _,?_⟩
  · intro i
    have h0 := (hQ _ (mem_gates.mp (D.e i).property).2.1).2.1
    dsimp only [P,powers]
    split
    · exact h0
    · rw [MvPolynomial.map_rename,h0]
      simp
  intro E _ _ t x ht hx i
  have he := hx i
  rw [← aeval_eq_eval, Program.aeval_vertexPoly, sub_eq_zero, aeval_eq_eval, aeval_eq_eval] at he
  rw [Program.aeval_vertexPoly, sub_eq_zero]
  have hgate := (hQ _ (mem_gates.mp (D.e i).property).2.1).2.2 E t
  simp only [Function.comp_apply, pos, D.xIn, D.yIn, D.xOut, D.yOut,
    Grid.xIn, Grid.yIn, Grid.xOut, Grid.yOut]
  by_cases hi : (D.e i).val.1.2 % 2 = 0
  · simp only [P, hi, ↓reduceIte] at he hgate ⊢
    exact hgate _ _ _ _ ht he
  · have swap (R : Biv E) (u v : E) :
        eval ![u,v] (rename (Equiv.swap (0 : Fin 2) 1) R) = eval ![v,u] R :=
      eval_flipOver R u v
    simp only [P, hi, ↓reduceIte, MvPolynomial.map_rename, swap] at he
    simp only [hi, ↓reduceIte, aeval_flip_ext] at hgate ⊢
    exact hgate _ _ _ _ ht he

end ER.Alternating.Grid.Layout
