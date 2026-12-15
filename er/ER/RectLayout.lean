import ER.TwistedOrder

/-!
# A square schedule with one track

Rows are scanned in order, and within a row the column is scanned in
order. The free coordinates are all horizontal edges and the upper edge
of every vertical wire.
-/

namespace ER.Rect

open Program

abbrev Width (n : ℕ) := width (n-1) (n-1)
abbrev Size (n : ℕ) := size (n-1) (n-1) (n^2)
abbrev Free (n : ℕ) := (Fin n × Fin (n+1)) ⊕ Fin n

variable (n : ℕ) [NeZero n]

theorem width_eq : Width n = 2*n := by
  have := NeZero.pos n
  unfold Width width
  omega

def wire : Fin n ≃ Fin (n-1+1) := finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm

private def lane : (Fin n × ZMod 1) ↪ Fin (n-1+1) where
  toFun p := wire n p.1
  inj' := fun _ _ h => Prod.ext ((wire n).injective h) (Subsingleton.elim _ _)

def layout : Twisted.Layout (n-1) (n-1) (n^2) n n 1 :=
  ⟨lane n,lane n,by simp [sq]⟩

def program : Program (n-1) (n-1) (n^2) := (layout n).program

theorem ordered (dir : Bool) : ∃ r, (program n).Ordered dir r :=
  (layout n).ordered dir

variable {n}

def time (i j : Fin n) : Fin (n^2) := (layout n).time i j 0

theorem time_val (i j : Fin n) : (time i j).val = j.val + n*i.val := by
  simp [time,Twisted.Layout.time_val]

theorem time_surjective (t : Fin (n^2)) : ∃ i j, time i j = t := by
  obtain ⟨i,j,z,rfl⟩ := (layout n).time_surjective t
  exact ⟨i,j,by rw [Subsingleton.elim z 0]; rfl⟩

theorem time_lt_row {i j i' j' : Fin n} (hi : i < i') : time i j < time i' j' :=
  (layout n).time_lt_row hi

theorem time_lt_col {i j j' : Fin n} (hj : j < j') : time i j < time i j' :=
  (layout n).time_lt_col hj

noncomputable def timeEquiv (n : ℕ) [NeZero n] : Fin n × Fin n ≃ Fin (n^2) :=
  Equiv.ofBijective (fun p => time p.1 p.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun t => by obtain ⟨i,j,h⟩ := time_surjective t; exact ⟨(i,j),h⟩, by simp [sq]⟩)

@[simp] theorem timeEquiv_apply (i j : Fin n) : timeEquiv n (i,j) = time i j := rfl

def xWire (i : Fin n) : Fin (Width n) := (wire n i).castAdd (n-1+1)
def yWire (j : Fin n) : Fin (Width n) := (wire n j).natAdd (n-1+1)

@[simp] theorem xSlot_time (i j : Fin n) : (program n).xSlot (time i j) = xWire i := by
  rw [program,time,Twisted.Layout.xSlot_time]
  rfl

@[simp] theorem ySlot_time (i j : Fin n) : (program n).ySlot (time i j) = yWire j := by
  rw [program,time,Twisted.Layout.ySlot_time]
  rfl

theorem wire_cases (q : Fin (Width n)) : (∃ i, xWire i = q) ∨ (∃ j, yWire j = q) := by
  obtain ⟨i | j, rfl⟩ := (finSumFinEquiv (m := n-1+1) (n := n-1+1)).surjective q
  · obtain ⟨i,rfl⟩ := (wire n).surjective i
    exact .inl ⟨i,rfl⟩
  · obtain ⟨j,rfl⟩ := (wire n).surjective j
    exact .inr ⟨j,rfl⟩

private def freeIndex (n : ℕ) [NeZero n] : Free n → Fin (Width n) ⊕ Fin (n^2) :=
  Sum.elim
    (fun p => Fin.cases (.inl (xWire p.1)) (fun j => .inr (time p.1 j)) p.2)
    (fun j => .inl (yWire j))

private theorem freeIndex_surjective : Function.Surjective (freeIndex n) := by
  rintro (q | t)
  · rcases wire_cases q with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨.inl (i,0),rfl⟩
    · exact ⟨.inr j,rfl⟩
  · obtain ⟨i,j,rfl⟩ := time_surjective t
    exact ⟨.inl (i,j.succ),by simp [freeIndex]⟩

/-- Change from horizontal edges and top pins to the program projection. -/
noncomputable def freeEquiv (n : ℕ) [NeZero n] : Free n ≃ Fin (Width n) ⊕ Fin (n^2) :=
  Equiv.ofBijective (freeIndex n) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨freeIndex_surjective, by simp only [Free,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,width_eq]; ring⟩)

@[simp] theorem freeEquiv_left (i : Fin n) :
    freeEquiv n (.inl (i,0)) = .inl (xWire i) := rfl

@[simp] theorem freeEquiv_top (j : Fin n) :
    freeEquiv n (.inr j) = .inl (yWire j) := rfl

@[simp] theorem freeEquiv_right (i j : Fin n) :
    freeEquiv n (.inl (i,j.succ)) = .inr (time i j) := by
  change freeIndex n (.inl (i,j.succ)) = .inr (time i j)
  simp [freeIndex]

end ER.Rect
