import ER.RectLocator

/-!
# Independence of all pinned coordinates

The two exterior cuts are disjoint, and neither uses any internal edge.
Thus a smooth perturbation prescribing the complement of an internal
minor assigns independent values to all four sides.
-/

noncomputable section
namespace ER.Rect

open Program
open IntermediateField

variable {n : ℕ} [NeZero n]

abbrev Pins (n : ℕ) := Fin (Width n) ⊕ Fin (Width n)

private def exterior (r : Fin (n+1)) (q : Fin (Width n)) : Edge n :=
  Sum.elim (fun i => .inl ((wire n).symm i,r)) (fun j => .inr (r,(wire n).symm j))
    (finSumFinEquiv.symm q)

def pinIndex : Pins n → Edge n := Sum.elim (exterior 0) (exterior (Fin.last n))

private theorem exterior_x (r : Fin (n+1)) (i : Fin n) : exterior r (xWire i) = .inl (i,r) := by
  simp [exterior,xWire]

private theorem exterior_y (r : Fin (n+1)) (j : Fin n) : exterior r (yWire j) = .inr (r,j) := by
  simp only [exterior,yWire,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,Equiv.symm_apply_apply]

theorem pinIndex_injective : Function.Injective (pinIndex (n := n)) := by
  have hn : Fin.last n ≠ 0 := fun h => NeZero.ne n (congrArg Fin.val h)
  rintro (a | a) (b | b) h <;>
    rcases wire_cases a with ⟨r,rfl⟩ | ⟨c,rfl⟩ <;>
    rcases wire_cases b with ⟨r',rfl⟩ | ⟨c',rfl⟩ <;>
    simp [pinIndex,exterior_x,exterior_y,hn,Ne.symm hn] at h <;> rw [h]

theorem pinIndex_not_interior (p : Pins n) (q : Interior n) : pinIndex p ≠ interior q := by
  have h : locator (id : Edge n → Edge n) (pinIndex p) = .inl (pinIndex p) := by
    rcases p with a | a <;>
      rcases wire_cases a with ⟨r,rfl⟩ | ⟨c,rfl⟩ <;>
      simp [pinIndex,exterior_x,exterior_y]
  intro he
  rw [he,locator_interior] at h
  contradiction

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem boundary_history (w : Edge n → E) : boundaryValues (history w) = w ∘ pinIndex := by
  funext p
  rcases p with a | a <;>
    rcases wire_cases a with ⟨r,rfl⟩ | ⟨c,rfl⟩ <;>
    simp only [pinIndex,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,boundaryValues,
      exterior_x,exterior_y,history_right,history_bottom] <;> simp [cut_history]

def internalEmbedding (f : Gate n ↪ Interior n) : Gate n ↪ Edge n :=
  f.trans ⟨interior,interior_injective⟩

theorem independent_pins (f : Gate n ↪ Interior n) (w : Edge n → E)
    (hi : AlgebraicIndependent k (w ∘ (Subtype.val :
      {i // i ∉ Set.range (internalEmbedding f)} → Edge n))) :
    AlgebraicIndependent k (boundaryValues (history w)) := by
  let h : Pins n → {i // i ∉ Set.range (internalEmbedding f)} :=
    fun p => ⟨pinIndex p, fun ⟨q,hq⟩ => pinIndex_not_interior p (f q) hq.symm⟩
  have hh : Function.Injective h := fun _ _ he => pinIndex_injective (congrArg Subtype.val he)
  rw [boundary_history]
  exact hi.comp h hh

omit [Field E] in
theorem range_history_eq (w : Edge n → E) : Set.range (history w) = Set.range w := by
  apply Set.Subset.antisymm
  · exact Set.range_comp_subset_range _ _
  rintro _ ⟨p,rfl⟩
  have h := congrFun (edges_history w) p
  rw [← h]
  rcases p with ⟨i,j⟩ | ⟨i,j⟩
  · cases j using Fin.cases <;>
      simp only [edges,Sum.elim_inl,x_left,x_out] <;> exact Set.mem_range_self _
  · cases i using Fin.cases <;>
      simp only [edges,Sum.elim_inr,y_top,y_out] <;> exact Set.mem_range_self _

end ER.Rect
