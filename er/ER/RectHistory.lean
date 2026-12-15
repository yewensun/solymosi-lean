import ER.RectLayout
import ER.AbsoluteHistory
import ER.GateCross

/-!
# Horizontal and vertical coordinates of a rectangular history

The horizontal left pins and all horizontal outputs, together with the
vertical top pins, are a reindexing of the program's free projection.
The collision equations give a separate recurrence down each column.
-/

noncomputable section
namespace ER.Rect

open Program
open MvPolynomial (aeval)

variable {n : ℕ} [NeZero n] {E : Type}

def X (z : Fin (Size n) → E) (i : Fin n) : Fin (n+1) → E :=
  Fin.cases (cut z 0 (xWire i)) (fun j => cut z (time i j).succ (xWire i))

def Y (z : Fin (Size n) → E) (i : Fin (n+1)) (j : Fin n) : E :=
  Fin.cases (cut z 0 (yWire j)) (fun r => cut z (time r j).succ (yWire j)) i

def free (z : Fin (Size n) → E) : Free n → E :=
  Sum.elim (fun p => X z p.1 p.2) (fun j => Y z 0 j)

@[simp] theorem x_left (z : Fin (Size n) → E) (i : Fin n) :
    X z i 0 = cut z 0 (xWire i) := rfl

@[simp] theorem y_top (z : Fin (Size n) → E) (j : Fin n) :
    Y z 0 j = cut z 0 (yWire j) := rfl

theorem x_out (z : Fin (Size n) → E) (i j : Fin n) :
    X z i j.succ = cut z (time i j).succ (xWire i) := by simp [X]

theorem y_out (z : Fin (Size n) → E) (i j : Fin n) :
    Y z i.succ j = cut z (time i j).succ (yWire j) := by simp [Y]

@[simp] theorem free_horizontal (z : Fin (Size n) → E) (i : Fin n) (j : Fin (n+1)) :
    free z (.inl (i,j)) = X z i j := rfl

@[simp] theorem free_vertical (z : Fin (Size n) → E) (j : Fin n) :
    free z (.inr j) = Y z 0 j := rfl

theorem free_eq_projection (z : Fin (Size n) → E) :
    free z = (program n).cutProjection z ∘ freeEquiv n := by
  funext p
  rcases p with ⟨i,j⟩ | j
  · cases j using Fin.cases with
    | zero => rw [Function.comp_apply,freeEquiv_left]; rfl
    | succ j =>
      rw [Function.comp_apply,freeEquiv_right,free_horizontal,x_out]
      simp [cutProjection]
  · rw [Function.comp_apply,freeEquiv_top]
    rfl

def frameEquiv (n : ℕ) [NeZero n] :
    Free n ≃ Fin (dim (n-1) (n-1) (n^2)) :=
  (freeEquiv n).trans finSumFinEquiv

theorem free_eq_frame (z : Fin (Size n) → E) :
    free z = (program n).frame z ∘ frameEquiv n := by
  rw [free_eq_projection]
  funext p
  simp [frame,frameEquiv]

variable {k : Type} [Field k] [Field E] [Algebra k E]
variable {H : MvPolynomial (Fin 2) k} {z : Fin (Size n) → E}

theorem free_independent (hp : AlgebraicIndependent k ((program n).cutProjection z)) :
    AlgebraicIndependent k (free z) := by
  rw [free_eq_projection]
  exact hp.comp _ (freeEquiv n).injective

theorem x_left_mem (z : Fin (Size n) → E) (i : Fin n) :
    X z i 0 ∈ boundaryField k z :=
  IntermediateField.subset_adjoin k _ (.inl (Set.mem_range_self (xWire i)))

theorem y_top_mem (z : Fin (Size n) → E) (j : Fin n) :
    Y z 0 j ∈ boundaryField k z :=
  IntermediateField.subset_adjoin k _ (.inl (Set.mem_range_self (yWire j)))

variable (hc : (program n).CutCompatible H z)
include hc

theorem x_in (i j : Fin n) : X z i j.castSucc = cut z (time i j).castSucc (xWire i) := by
  by_cases hj : j.val = 0
  · rw [show j.castSucc = 0 from Fin.ext hj,x_left]
    have h := (layout n).x_first hc i j 0 hj
    change cut z (time i j).castSucc ((program n).xSlot (time i j)) =
      cut z 0 ((program n).xSlot (time i j)) at h
    simpa only [xSlot_time] using h.symm
  let t : Fin n := ⟨j.val-1,by omega⟩
  have ht : t.val+1 = j.val := Nat.sub_add_cancel (by omega)
  rw [show j.castSucc = t.succ from Fin.ext ht.symm,x_out]
  have h := (layout n).x_next hc i t j 0 ht
  change cut z (time i t).succ ((program n).xSlot (time i t)) =
    cut z (time i j).castSucc ((program n).xSlot (time i j)) at h
  simpa only [xSlot_time] using h

theorem y_in (i j : Fin n) : Y z i.castSucc j = cut z (time i j).castSucc (yWire j) := by
  by_cases hi : i.val = 0
  · rw [show i.castSucc = 0 from Fin.ext hi,y_top]
    have h := (layout n).y_first hc i j 0 hi
    change cut z (time i j).castSucc ((program n).ySlot (time i j)) =
      cut z 0 ((program n).ySlot (time i j)) at h
    simpa only [ySlot_time] using h.symm
  let t : Fin n := ⟨i.val-1,by omega⟩
  have ht : t.val+1 = i.val := Nat.sub_add_cancel (by omega)
  rw [show i.castSucc = t.succ from Fin.ext ht.symm,y_out]
  have h := (layout n).y_next hc t i j 0 ht
  rw [Subsingleton.elim (0 - (j.val : ZMod 1)) 0] at h
  change cut z (time t j).succ ((program n).ySlot (time t j)) =
    cut z (time i j).castSucc ((program n).ySlot (time i j)) at h
  simpa only [ySlot_time] using h

theorem x_right (i : Fin n) :
    X z i (Fin.last n) = cut z (Fin.last (n^2)) (xWire i) := by
  let j : Fin n := ⟨n-1,Nat.sub_lt (NeZero.pos n) one_pos⟩
  have hj : j.val+1 = n := Nat.sub_add_cancel (NeZero.pos n)
  rw [show Fin.last n = j.succ from Fin.ext hj.symm,x_out]
  have h := (layout n).x_last hc i j 0 hj
  change cut z (time i j).succ ((program n).xSlot (time i j)) =
    cut z (Fin.last (n^2)) ((program n).xSlot (time i j)) at h
  simpa only [xSlot_time] using h

theorem y_bottom (j : Fin n) :
    Y z (Fin.last n) j = cut z (Fin.last (n^2)) (yWire j) := by
  let i : Fin n := ⟨n-1,Nat.sub_lt (NeZero.pos n) one_pos⟩
  have hi : i.val+1 = n := Nat.sub_add_cancel (NeZero.pos n)
  rw [show Fin.last n = i.succ from Fin.ext hi.symm,y_out]
  have h := (layout n).y_last hc i j 0 hi
  change cut z (time i j).succ ((program n).ySlot (time i j)) =
    cut z (Fin.last (n^2)) ((program n).ySlot (time i j)) at h
  simpa only [ySlot_time] using h

theorem x_right_mem (i : Fin n) : X z i (Fin.last n) ∈ boundaryField k z := by
  rw [x_right hc]
  exact IntermediateField.subset_adjoin k _ (.inr (Set.mem_range_self (xWire i)))

theorem y_bottom_mem (j : Fin n) : Y z (Fin.last n) j ∈ boundaryField k z := by
  rw [y_bottom hc]
  exact IntermediateField.subset_adjoin k _ (.inr (Set.mem_range_self (yWire j)))

theorem equation (i j : Fin n) :
    aeval ![X z i j.castSucc,Y z i.castSucc j] H = aeval ![X z i j.succ,Y z i.succ j] H := by
  rw [x_in hc,y_in hc,x_out,y_out]
  simpa only [xSlot_time,ySlot_time] using (hc (time i j)).2

theorem pair_in (i j : Fin n) :
    (program n).pairAt z (time i j) true = ![X z i j.castSucc,Y z i.castSucc j] := by
  rw [(program n).pairAt_eq hc,x_in hc,y_in hc,xSlot_time,ySlot_time]
  rfl

theorem pair_out (i j : Fin n) :
    (program n).pairAt z (time i j) false = ![X z i j.succ,Y z i.succ j] := by
  rw [(program n).pairAt_eq hc,x_out,y_out,xSlot_time,ySlot_time]
  rfl

theorem free_basis (hH : H.degreeOf 1 ≠ 0)
    (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (hg : IntermediateField.adjoin k (Set.range z) = ⊤) :
    IsTranscendenceBasis k (free z) := by
  rw [free_eq_frame]
  exact ((program n).frame_basis hH hc hp hg).comp_equiv _

omit hc in
theorem x_transcendental (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (i : Fin n) (j : Fin (n+1)) : Transcendental k (X z i j) :=
  (free_independent hp).transcendental (.inl (i,j))

theorem y_transcendental (hH : H.degreeOf 1 ≠ 0)
    (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (i : Fin (n+1)) (j : Fin n) : Transcendental k (Y z i j) := by
  cases i using Fin.cases with
  | zero => exact (free_independent hp).transcendental (.inr j)
  | succ i =>
    rw [y_out]
    exact ((program n).cut_independent hH hc hp _).transcendental _

theorem pair_in_independent (hH : H.degreeOf 1 ≠ 0)
    (hp : AlgebraicIndependent k ((program n).cutProjection z)) (i j : Fin n) :
    AlgebraicIndependent k ![X z i j.castSucc,Y z i.castSucc j] := by
  rw [← pair_in hc]
  exact (program n).pairAt_independent hH hc hp _ _

theorem pair_out_independent (hH : H.degreeOf 1 ≠ 0)
    (hp : AlgebraicIndependent k ((program n).cutProjection z)) (i j : Fin n) :
    AlgebraicIndependent k ![X z i j.succ,Y z i.succ j] := by
  rw [← pair_out hc]
  exact (program n).pairAt_independent hH hc hp _ _

/-- Every history coordinate is one of the two kinds of edge. -/
theorem coordinate (q : Fin (Size n)) :
    (∃ i j, X z i j = z q) ∨ (∃ i j, Y z i j = z q) := by
  obtain ⟨⟨t,p⟩,rfl⟩ := (finProdFinEquiv (m := n^2+1) (n := Width n)).surjective q
  change (∃ i j, X z i j = cut z t p) ∨ (∃ i j, Y z i j = cut z t p)
  rw [← (program n).value_live hc]
  generalize (program n).live t p = v
  rcases v with a | b
  · obtain ⟨i,j,rfl⟩ := time_surjective a
    right
    refine ⟨i.succ,j,?_⟩
    change Y z i.succ j = (program n).value z (outY (time i j))
    rw [y_out,value_outY,ySlot_time]
  obtain ⟨p | a,rfl⟩ := (finSumFinEquiv (m := Width n) (n := n^2)).surjective b
  · have he := (program n).value_start z p
    rcases wire_cases p with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact .inl ⟨i,0,he.symm⟩
    · exact .inr ⟨0,j,he.symm⟩
  · obtain ⟨i,j,rfl⟩ := time_surjective a
    left
    refine ⟨i,j.succ,?_⟩
    change X z i j.succ = (program n).value z (outX (time i j))
    rw [x_out,value_outX,xSlot_time]

end ER.Rect
