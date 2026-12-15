import ER.GenericCut

/-!
The rectangular twisted schedule. Rows, columns and tracks are scanned in
lexicographic order. On the X side each track stays fixed. On the Y side
the wire has fixed index z + i*j, so its track decreases by j at each step.
-/

namespace ER.Twisted

open Program

/-- Embeddings allow unused wires on either side of the rectangle. -/
structure Layout (a b m u v s : ℕ) where
  x : (Fin u × ZMod s) ↪ Fin (a+1)
  y : (Fin v × ZMod s) ↪ Fin (b+1)
  hm : m = u*v*s

namespace Layout

variable {a b m u v s : ℕ} [NeZero s]

theorem nonempty (hx : u*s ≤ a+1) (hy : v*s ≤ b+1) (hm : m = u*v*s) :
    Nonempty (Layout a b m u v s) := by
  have hx' : Nonempty ((Fin u × ZMod s) ↪ Fin (a+1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using hx)
  have hy' : Nonempty ((Fin v × ZMod s) ↪ Fin (b+1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using hy)
  exact ⟨⟨hx'.some, hy'.some, hm⟩⟩

private def trackEquiv (s : ℕ) [NeZero s] : ZMod s ≃ Fin s where
  toFun z := ⟨z.val, z.val_lt⟩
  invFun w := w.val
  left_inv := ZMod.natCast_zmod_val
  right_inv w := Fin.ext ((ZMod.val_natCast s w.val).trans (Nat.mod_eq_of_lt w.isLt))

variable (L : Layout a b m u v s)

/-- Encode the triple by scanning tracks fastest, then columns, then rows. -/
def timeEquiv : (Fin u × Fin v × ZMod s) ≃ Fin m :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (trackEquiv s)).trans
      (finProdFinEquiv.trans (finCongr L.hm.symm)))

def time (i : Fin u) (j : Fin v) (z : ZMod s) : Fin m := L.timeEquiv (i,j,z)

theorem time_val (i : Fin u) (j : Fin v) (z : ZMod s) :
    (L.time i j z).val = z.val + s * (j.val + v * i.val) := rfl

theorem time_bijective :
    Function.Bijective (fun t : Fin u × Fin v × ZMod s => L.time t.1 t.2.1 t.2.2) :=
  L.timeEquiv.bijective

theorem time_surjective (t : Fin m) : ∃ i j z, L.time i j z = t := by
  obtain ⟨⟨i,j,z⟩, h⟩ := L.timeEquiv.surjective t
  exact ⟨i,j,z,h⟩

private theorem digit_lt {r x y i j : ℕ} (hx : x < r) (hij : i < j) :
    x + r*i < y + r*j := by
  have h := Nat.mul_le_mul_left r hij
  rw [Nat.mul_succ] at h
  omega

theorem time_lt_row {i i' : Fin u} {j j' : Fin v} {z z' : ZMod s} (hi : i < i') :
    L.time i j z < L.time i' j' z' :=
  digit_lt z.val_lt (digit_lt j.isLt hi)

theorem time_lt_col {i : Fin u} {j j' : Fin v} {z z' : ZMod s} (hj : j < j') :
    L.time i j z < L.time i j' z' :=
  digit_lt z.val_lt (Nat.add_lt_add_right hj _)

theorem time_lt_track {i : Fin u} {j : Fin v} {z z' : ZMod s} (hz : z.val < z'.val) :
    L.time i j z < L.time i j z' :=
  Nat.add_lt_add_right hz _

/-- The two wires selected by each gate. -/
def program : Program a b m where
  row t :=
    let p := L.timeEquiv.symm t
    L.x (p.1, p.2.2)
  col t :=
    let p := L.timeEquiv.symm t
    L.y (p.2.1, p.2.2 + p.1.val * (p.2.1.val : ZMod s))

theorem row_time (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.program.row (L.time i j z) = L.x (i,z) := by simp [program, time]

theorem col_time (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.program.col (L.time i j z) = L.y (j,z + i.val * (j.val : ZMod s)) := by
  simp [program, time]

theorem xSlot_time (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.program.xSlot (L.time i j z) = (L.x (i,z)).castAdd (b+1) := by
  rw [xSlot, row_time]

theorem ySlot_time (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.program.ySlot (L.time i j z) =
      (L.y (j,z + i.val * (j.val : ZMod s))).natAdd (a+1) := by
  rw [ySlot, col_time]

/-- A strictly ordered list covering every visit to a given wire. -/
structure Visits {n : ℕ} (g : Program a b m) (q : Fin (width a b))
    (f : Fin n → Fin m) : Prop where
  mono : StrictMono f
  cover : ∀ t, q = g.xSlot t ∨ q = g.ySlot t → ∃ j, f j = t

private theorem separated (x : Fin (a+1)) (y : Fin (b+1)) :
    x.castAdd (b+1) ≠ y.natAdd (a+1) := by
  intro he
  have h := congrArg Fin.val he
  change x.val = a+1+y.val at h
  omega

theorem xVisits (i : Fin u) (z : ZMod s) :
    Visits L.program ((L.x (i,z)).castAdd (b+1)) (fun j => L.time i j z) := by
  refine ⟨fun _ _ h => L.time_lt_col h, ?_⟩
  intro t h
  obtain ⟨i',j',z',rfl⟩ := L.time_surjective t
  rw [xSlot_time, ySlot_time] at h
  have he := L.x.injective (Fin.castAdd_inj.mp (h.resolve_right (separated _ _)))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨j', rfl⟩

theorem yVisits (j : Fin v) (w : ZMod s) :
    Visits L.program ((L.y (j,w)).natAdd (a+1))
      (fun i => L.time i j (w - i.val * (j.val : ZMod s))) := by
  refine ⟨fun _ _ h => L.time_lt_row h, ?_⟩
  intro t h
  obtain ⟨i',j',z',rfl⟩ := L.time_surjective t
  rw [xSlot_time, ySlot_time] at h
  have he := congrArg Fin.val (h.resolve_left (Ne.symm (separated _ _)))
  have he' : L.y (j,w) = L.y (j',z' + i'.val * (j'.val : ZMod s)) :=
    Fin.ext (Nat.add_left_cancel (n := a+1) he)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.y.injective he')
  exact ⟨i', by simp⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {H : MvPolynomial (Fin 2) k} {ξ : Fin (size a b m) → K}

namespace Visits

variable {n : ℕ} {g : Program a b m} {q : Fin (width a b)} {f : Fin n → Fin m}

/-- The cut coordinate stays fixed across an interval avoiding the list. -/
private theorem gap (V : Visits g q f) (hc : g.CutCompatible H ξ)
    {r t : Fin (m+1)} (hrt : r.val ≤ t.val)
    (skip : ∀ j, r.val ≤ (f j).val → (f j).val < t.val → False) :
    cut ξ r q = cut ξ t q := by
  induction t using Fin.induction with
  | zero =>
    have : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hrt)
    rw [this]
  | succ i ih =>
    by_cases he : r = i.succ
    · rw [he]
    have hr : r.val ≤ i.val := Nat.le_of_lt_succ (lt_of_le_of_ne hrt (fun h => he (Fin.ext h)))
    have hoff : ¬ (q = g.xSlot i ∨ q = g.ySlot i) := by
      intro h
      obtain ⟨j, hj⟩ := V.cover i h
      exact skip j (by rw [hj]; exact hr) (by rw [hj]; exact Nat.lt_succ_self _)
    exact (ih hr (fun j h₁ h₂ => skip j h₁ (Nat.lt_succ_of_lt h₂))).trans
      ((hc i).1 q (fun h => hoff (.inl h)) (fun h => hoff (.inr h)))

private theorem first (V : Visits g q f) (hc : g.CutCompatible H ξ)
    {j : Fin n} (hj : j.val = 0) : cut ξ (f j).castSucc q = cut ξ 0 q := by
  apply Eq.symm
  apply V.gap hc (by simp)
  intro j' _ hlt
  exact (not_lt_of_ge (V.mono.monotone (show j ≤ j' by omega))) hlt

private theorem last (V : Visits g q f) (hc : g.CutCompatible H ξ)
    {j : Fin n} (hj : j.val + 1 = n) :
    cut ξ (f j).succ q = cut ξ (Fin.last m) q := by
  apply V.gap hc (by simp)
  intro j' hgt _
  exact (not_lt_of_ge (V.mono.monotone (show j' ≤ j by omega))) hgt

private theorem next (V : Visits g q f) (hc : g.CutCompatible H ξ)
    {i j : Fin n} (hij : i.val + 1 = j.val) :
    cut ξ (f i).succ q = cut ξ (f j).castSucc q := by
  apply V.gap hc (r := (f i).succ) (t := (f j).castSucc) (V.mono (show i < j by omega))
  intro t hi hj
  have hi' : i < t := V.mono.lt_iff_lt.mp hi
  have hj' : t < j := V.mono.lt_iff_lt.mp hj
  omega

end Visits

variable (hc : L.program.CutCompatible H ξ)
include hc

/-- The same X wire continues into the next column. -/
theorem x_next (i : Fin u) (j j' : Fin v) (z : ZMod s) (hj : j.val + 1 = j'.val) :
    cut ξ (L.time i j z).succ (L.program.xSlot (L.time i j z)) =
      cut ξ (L.time i j' z).castSucc (L.program.xSlot (L.time i j' z)) := by
  rw [xSlot_time, xSlot_time]
  exact (L.xVisits i z).next hc hj

/-- The next visit to the same Y wire is one row down, on track z - j. -/
theorem y_next (i i' : Fin u) (j : Fin v) (z : ZMod s) (hi : i.val + 1 = i'.val) :
    cut ξ (L.time i j z).succ (L.program.ySlot (L.time i j z)) =
      cut ξ (L.time i' j (z - j.val)).castSucc
        (L.program.ySlot (L.time i' j (z - j.val))) := by
  have he : z - j.val + i'.val * (j.val : ZMod s) = z + i.val * (j.val : ZMod s) := by
    rw [← hi, Nat.cast_add, Nat.cast_one]
    ring
  have hh := (L.yVisits j (z + i.val * (j.val : ZMod s))).next hc hi
  rw [add_sub_cancel_right, ← he, add_sub_cancel_right, he] at hh
  rw [ySlot_time, ySlot_time, he]
  exact hh

theorem x_first (i : Fin u) (j : Fin v) (z : ZMod s) (hj : j.val = 0) :
    cut ξ (L.time i j z).castSucc (L.program.xSlot (L.time i j z)) =
      cut ξ 0 (L.program.xSlot (L.time i j z)) := by
  rw [xSlot_time]
  exact (L.xVisits i z).first hc hj

theorem x_last (i : Fin u) (j : Fin v) (z : ZMod s) (hj : j.val + 1 = v) :
    cut ξ (L.time i j z).succ (L.program.xSlot (L.time i j z)) =
      cut ξ (Fin.last m) (L.program.xSlot (L.time i j z)) := by
  rw [xSlot_time]
  exact (L.xVisits i z).last hc hj

theorem y_first (i : Fin u) (j : Fin v) (z : ZMod s) (hi : i.val = 0) :
    cut ξ (L.time i j z).castSucc (L.program.ySlot (L.time i j z)) =
      cut ξ 0 (L.program.ySlot (L.time i j z)) := by
  rw [ySlot_time]
  simpa only [add_sub_cancel_right] using (L.yVisits j (z + i.val * (j.val : ZMod s))).first hc hi

theorem y_last (i : Fin u) (j : Fin v) (z : ZMod s) (hi : i.val + 1 = u) :
    cut ξ (L.time i j z).succ (L.program.ySlot (L.time i j z)) =
      cut ξ (Fin.last m) (L.program.ySlot (L.time i j z)) := by
  rw [ySlot_time]
  simpa only [add_sub_cancel_right] using (L.yVisits j (z + i.val * (j.val : ZMod s))).last hc hi

end Layout
end ER.Twisted
