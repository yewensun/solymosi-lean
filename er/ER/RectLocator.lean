import ER.RectReconstruct
import ER.GenericBoundary

/-!
# Pinned boundary and interior variables for a deformation

The variable locator uses independent variables precisely on internal
edges. The reconstructed history visits every such edge.
-/

noncomputable section
namespace ER.Rect

open Program

variable {n : ℕ} {T S : Type}

open Classical in
def locator (pin : Edge n → T) (e : Edge n) : T ⊕ Interior n :=
  if h : ∃ i, interior i = e then .inr h.choose else .inl (pin e)

@[simp] theorem locator_interior (pin : Edge n → T) (i : Interior n) :
    locator pin (interior i) = .inr i := by
  have h : ∃ t, interior t = interior i := ⟨i,rfl⟩
  rw [locator,dite_eq_left h,interior_injective h.choose_spec]

theorem locator_outer (pin : Edge n → T) (e : Edge n) (h : ∀ i, interior i ≠ e) :
    locator pin e = .inl (pin e) := by
  rw [locator,dite_eq_right]
  exact fun ⟨i,hi⟩ => h i hi

@[simp] theorem locator_left (pin : Edge n → T) (i : Fin n) :
    locator pin (.inl (i,0)) = .inl (pin (.inl (i,0))) := by
  apply locator_outer
  rintro (⟨r,c⟩ | ⟨r,c⟩) <;> simp [interior]

@[simp] theorem locator_top (pin : Edge n → T) (j : Fin n) :
    locator pin (.inr (0,j)) = .inl (pin (.inr (0,j))) := by
  apply locator_outer
  rintro (⟨r,c⟩ | ⟨r,c⟩) <;> simp [interior]

@[simp] theorem locator_right (pin : Edge n → T) (i : Fin n) :
    locator pin (.inl (i,Fin.last n)) = .inl (pin (.inl (i,Fin.last n))) := by
  apply locator_outer
  rintro (⟨r,c⟩ | ⟨r,c⟩) <;> simp [interior,Fin.ext_iff,beforeEdge]
  omega

@[simp] theorem locator_bottom (pin : Edge n → T) (j : Fin n) :
    locator pin (.inr (Fin.last n,j)) = .inl (pin (.inr (Fin.last n,j))) := by
  apply locator_outer
  rintro (⟨r,c⟩ | ⟨r,c⟩) <;> simp [interior,Fin.ext_iff,beforeEdge]
  omega

theorem locator_inr_iff (pin : Edge n → T) (e : Edge n) (i : Interior n) :
    locator pin e = .inr i ↔ e = interior i := by
  constructor
  · intro h
    unfold locator at h
    split at h
    · rename_i h'
      rw [← Sum.inr.inj h,h'.choose_spec]
    · contradiction
  · rintro rfl
    exact locator_interior _ _

section
variable [NeZero n]

theorem locator_range (pin : Edge n → T) (i : Interior n) :
    Sum.inr i ∈ Set.range (history (locator pin)) := by
  have h := congrFun (edges_history (locator pin)) (interior i)
  rw [locator_interior] at h
  rw [← h]
  cases i <;> simp only [edges,interior,Sum.elim_inl,Sum.elim_inr,x_out,y_out] <;>
    exact Set.mem_range_self _

/-- An identity of projections can be tested by rational indicator functions. -/
private theorem edgeAt_eq (q : Fin (Size n)) (e : Edge n)
    (h : ∀ w : Edge n → ℚ, history w q = w e) : edgeAt q = e := by
  by_contra he
  specialize h (fun t => if t = e then 1 else 0)
  simp [history,he] at h

theorem locator_boundary (pin : Edge n → T) (j : Fin (Width n) ⊕ Fin (Width n)) :
    ∃ b, boundaryValues (history (locator pin)) j = .inl b := by
  rcases j with u | u <;> rcases wire_cases u with ⟨r,rfl⟩ | ⟨c,rfl⟩
  · exact ⟨pin (.inl (r,0)),by simp [boundaryValues,cut_history]⟩
  · exact ⟨pin (.inr (0,c)),by simp [boundaryValues,cut_history]⟩
  · change ∃ b, locator pin (edgeAt (cell (Fin.last (n^2)) (xWire r))) = .inl b
    rw [edgeAt_eq _ (.inl (r,Fin.last n)) (fun w => history_right w r)]
    exact ⟨_,locator_right _ _⟩
  · change ∃ b, locator pin (edgeAt (cell (Fin.last (n^2)) (yWire c))) = .inl b
    rw [edgeAt_eq _ (.inr (Fin.last n,c)) (fun w => history_bottom w c)]
    exact ⟨_,locator_bottom _ _⟩

end

variable [CommRing T] [CommRing S] [Algebra T S]

def extend (pin : Edge n → T) (x : Interior n → S) : Edge n → S :=
  Sum.elim (algebraMap T S) x ∘ locator pin

theorem extend_eq (pin : Edge n → T) (x : Interior n → S) (e : Edge n) :
    extend pin x e = Sum.elim (algebraMap T S) x (locator pin e) := rfl

@[simp] theorem extend_interior (pin : Edge n → T) (x : Interior n → S) (i : Interior n) :
    extend pin x (interior i) = x i := by
  simp [extend]

theorem history_extend [NeZero n] (pin : Edge n → T) (x : Interior n → S) :
    history (extend pin x) = Sum.elim (algebraMap T S) x ∘ history (locator pin) := rfl

theorem extend_restrict (pin : Edge n → T) (w : Edge n → S)
    (hw : ∀ e, (∀ i, interior i ≠ e) → w e = algebraMap T S (pin e)) :
    extend pin (w ∘ interior) = w := by
  funext e
  by_cases h : ∃ i, interior i = e
  · obtain ⟨i,rfl⟩ := h
    rw [extend_interior]
    rfl
  · push Not at h
    rw [extend_eq,locator_outer pin e h,Sum.elim_inl,hw e h]

end ER.Rect
