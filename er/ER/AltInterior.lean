import ER.AltWiring
import ER.VertexSystem
import ER.ChronoOrder

/-!
# Endpoints and interior columns of an alternating schedule

The initial and final cuts are disjoint. A vertex not in these cuts
belongs to both an input and an output. Its two incidences have
different parities, and hence have consecutive positions.
-/
namespace ER.Alternating.Grid.Layout
open Program

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)

private theorem in_ne_finish (i : Fin m) (j : Fin (width a b)) :
    D.g.inX i ≠ D.g.finish j ∧ D.g.inY i ≠ D.g.finish j := by
  have hx := (D.g.chronoPerm true).injective.ne (outX_ne_start i j)
  have hy := (D.g.chronoPerm true).injective.ne (outY_ne_start i j)
  simpa only [chronoPerm_outX, chronoPerm_outY, chronoPerm_start, newX, newY,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] using And.intro hx hy

private theorem start_ne_finish (j k : Fin (width a b)) :
    (start j : Vertex a b m) ≠ D.g.finish k := by
  obtain ⟨i,hx|hy⟩ := (D.start_fresh j).1
  · rw [D.inj (hx.trans (D.xIn i).symm)]
    exact (D.in_ne_finish i k).1
  · rw [D.inj (hy.trans (D.yIn i).symm)]
    exact (D.in_ne_finish i k).2

theorem pin_injective : Function.Injective D.g.pin := by
  rintro (j | j) (k | k) h
  · exact congrArg Sum.inl (start_injective h)
  · exact (D.start_ne_finish j k h).elim
  · exact (D.start_ne_finish k j h.symm).elim
  · apply congrArg Sum.inr
    apply start_injective (m := m)
    apply (D.g.chronoPerm true).injective
    simpa only [chronoPerm_start, ↓reduceIte] using
      (show D.g.finish j = D.g.finish k from h)

private theorem touches_left (x : Column K L s) :
    ∃ i : Fin m, D.v (D.g.inX i) = x.val ∨ D.v (D.g.inY i) = x.val := by
  rcases x with ⟨⟨⟨⟨j,t⟩,z⟩,u⟩,hj,hK,ht,hu,hL⟩
  change 0 < j at hj
  change j < K at hK
  change t = 0 at ht
  change 0 < u at hu
  change u < L at hL
  subst t
  let q := if j % 2 = (u+1) % 2 then u else u-1
  have hp : j % 2 = (q+1) % 2 := by unfold q; split <;> omega
  have hq : q < L := by unfold q; split <;> omega
  let g : Gate K L s := ⟨((j,q),z),mem_gates.mpr ⟨hK,hq,hp⟩⟩
  refine ⟨D.e.symm g,?_⟩
  rw [D.xIn,D.yIn,Equiv.apply_symm_apply]
  have hv : q = u ∨ q + 1 = u := by unfold q; split <;> omega
  simp only [g,Grid.xIn,Grid.yIn,left,tag,hj.ne',hK.ne,false_or,ite_false,Prod.mk.injEq]
  split_ifs <;> simp <;> omega

private theorem touches_right (x : Column K L s) :
    ∃ i : Fin m, D.v (outX i) = x.val ∨ D.v (outY i) = x.val := by
  rcases x with ⟨⟨⟨⟨j,t⟩,z⟩,u⟩,hj,hK,ht,hu,hL⟩
  change 0 < j at hj
  change j < K at hK
  change t = 0 at ht
  change 0 < u at hu
  change u < L at hL
  subst t
  let q := if (j-1) % 2 = (u+1) % 2 then u else u-1
  have hp : (j-1) % 2 = (q+1) % 2 := by unfold q; split <;> omega
  have hq : q < L := by unfold q; split <;> omega
  let g : Gate K L s :=
    ⟨((j-1,q),z - ((q+1 : ℕ) : ZMod s)),mem_gates.mpr ⟨by dsimp; omega,hq,hp⟩⟩
  refine ⟨D.e.symm g,?_⟩
  rw [D.xOut,D.yOut,Equiv.apply_symm_apply]
  have hv : q = u ∨ q + 1 = u := by unfold q; split <;> omega
  simp only [g,Grid.xOut,Grid.yOut,right,Nat.sub_add_cancel hj,sub_add_cancel,
    tag,hj.ne',hK.ne,false_or,ite_false,Prod.mk.injEq]
  split_ifs <;> simp <;> omega

theorem column_exists (x : Column K L s) : ∃ v, D.v v = x.val := by
  obtain ⟨i,h|h⟩ := D.touches_left x
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩

noncomputable def column (x : Column K L s) : Vertex a b m :=
  (D.column_exists x).choose

theorem v_column (x : Column K L s) : D.v (D.column x) = x.val :=
  (D.column_exists x).choose_spec

theorem column_ne_pin (x : Column K L s) (j : Fin (width a b) ⊕ Fin (width a b)) :
    D.column x ≠ D.g.pin j := by
  cases j with
  | inl j =>
    obtain ⟨i,h|h⟩ := D.touches_right x
    · rw [D.inj ((D.v_column x).trans h.symm)]
      exact outX_ne_start i j
    · rw [D.inj ((D.v_column x).trans h.symm)]
      exact outY_ne_start i j
  | inr j =>
    obtain ⟨i,h|h⟩ := D.touches_left x
    · rw [D.inj ((D.v_column x).trans h.symm)]
      exact (D.in_ne_finish i j).1
    · rw [D.inj ((D.v_column x).trans h.symm)]
      exact (D.in_ne_finish i j).2

end ER.Alternating.Grid.Layout
