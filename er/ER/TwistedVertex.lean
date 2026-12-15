import ER.TwistedTracks
import ER.TwistedProgram
import ER.ProgramVertex

/-!
# Identifying the actual vertices of consecutive shifted gates

A live wire keeps its vertex between consecutive visits. This argument
uses the combinatorial schedule alone, independently of the field and
of the values assigned to vertices.
-/

namespace ER.Twisted.Layout

open Program

variable {a b m u v s : ℕ} [NeZero s]

namespace Visits

variable {n : ℕ} {g : Program a b m} {q : Fin (width a b)} {f : Fin n → Fin m}

omit [NeZero s] in
theorem live_gap (V : Visits g q f) {r t : Fin (m+1)} (hrt : r.val ≤ t.val)
    (skip : ∀ j, r.val ≤ (f j).val → (f j).val < t.val → False) :
    g.live r q = g.live t q := by
  induction t using Fin.induction with
  | zero =>
    have hr : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hrt)
    rw [hr]
  | succ i ih =>
    by_cases he : r = i.succ
    · rw [he]
    have hr : r.val ≤ i.val := Nat.le_of_lt_succ (lt_of_le_of_ne hrt (fun h => he (Fin.ext h)))
    have hoff : ¬ (q = g.xSlot i ∨ q = g.ySlot i) := by
      intro h
      obtain ⟨j, hj⟩ := V.cover i h
      exact skip j (by rw [hj]; exact hr) (by rw [hj]; exact Nat.lt_succ_self _)
    exact (ih hr (fun j h₁ h₂ => skip j h₁ (Nat.lt_succ_of_lt h₂))).trans
      (g.live_next i q (fun h => hoff (.inl h)) (fun h => hoff (.inr h)))

omit [NeZero s] in
theorem live_first (V : Visits g q f) {j : Fin n} (hj : j.val = 0) :
    g.live (f j).castSucc q = start q := by
  rw [← g.live_zero]
  apply Eq.symm
  apply V.live_gap (by simp)
  intro j' _ hlt
  exact (not_lt_of_ge (V.mono.monotone (show j ≤ j' by omega))) hlt

omit [NeZero s] in
theorem live_last (V : Visits g q f) {j : Fin n} (hj : j.val + 1 = n) :
    g.live (f j).succ q = g.finish q := by
  apply V.live_gap (t := Fin.last m) (by simp)
  intro j' hgt _
  exact (not_lt_of_ge (V.mono.monotone (show j' ≤ j by omega))) hgt

omit [NeZero s] in
theorem live_consecutive (V : Visits g q f) {i j : Fin n} (hij : i.val + 1 = j.val) :
    g.live (f i).succ q = g.live (f j).castSucc q := by
  apply V.live_gap (r := (f i).succ) (t := (f j).castSucc) (V.mono (show i < j by omega))
  intro t hi hj
  have hi' : i < t := V.mono.lt_iff_lt.mp hi
  have hj' : t < j := V.mono.lt_iff_lt.mp hj
  omega

end Visits

variable (L : Layout a b m u v s)

theorem inX_next (i : Fin u) (j j' : Fin v) (z : ZMod s) (hj : j.val + 1 = j'.val) :
    L.program.inX (L.time i j' z) = outX (L.time i j z) := by
  rw [inX, ← L.program.live_outX, xSlot_time, xSlot_time]
  exact ((L.xVisits i z).live_consecutive hj).symm

theorem inY_next (i i' : Fin u) (j : Fin v) (z : ZMod s) (hi : i.val + 1 = i'.val) :
    L.program.inY (L.time i' j (z - j.val)) = outY (L.time i j z) := by
  rw [inY, ← L.program.live_outY, ySlot_time, ySlot_time]
  have he : z - j.val + i'.val * (j.val : ZMod s) = z + i.val * (j.val : ZMod s) := by
    rw [← hi, Nat.cast_add, Nat.cast_one]
    ring
  have hh := (L.yVisits j (z + i.val * (j.val : ZMod s))).live_consecutive hi
  rw [add_sub_cancel_right, ← he, add_sub_cancel_right, he] at hh
  rw [he]
  exact hh.symm

theorem inX_first (i : Fin u) (j : Fin v) (z : ZMod s) (hj : j.val = 0) :
    L.program.inX (L.time i j z) = start (L.program.xSlot (L.time i j z)) := by
  rw [inX, xSlot_time]
  exact (L.xVisits i z).live_first hj

theorem outX_last (i : Fin u) (j : Fin v) (z : ZMod s) (hj : j.val + 1 = v) :
    outX (L.time i j z) = L.program.finish (L.program.xSlot (L.time i j z)) := by
  rw [← L.program.live_outX, xSlot_time]
  exact (L.xVisits i z).live_last hj

theorem inY_first (i : Fin u) (j : Fin v) (z : ZMod s) (hi : i.val = 0) :
    L.program.inY (L.time i j z) = start (L.program.ySlot (L.time i j z)) := by
  rw [inY, ySlot_time]
  simpa only [add_sub_cancel_right] using
    (L.yVisits j (z + i.val * (j.val : ZMod s))).live_first hi

theorem outY_last (i : Fin u) (j : Fin v) (z : ZMod s) (hi : i.val + 1 = u) :
    outY (L.time i j z) = L.program.finish (L.program.ySlot (L.time i j z)) := by
  rw [← L.program.live_outY, ySlot_time]
  simpa only [add_sub_cancel_right] using
    (L.yVisits j (z + i.val * (j.val : ZMod s))).live_last hi

end ER.Twisted.Layout
