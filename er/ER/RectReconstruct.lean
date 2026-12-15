import ER.RectStationary

/-!
# Reconstruction from independent edge variables

A choice of values on the horizontal and vertical edges determines all the
cuts. The live wire rule takes care of the unchanged slots automatically.
-/

noncomputable section
namespace ER.Rect

open Program
open MvPolynomial (aeval)
open Separated (Biv)

variable {n : ℕ} [NeZero n] {E : Type}

def freeEdge : Free n → Edge n :=
  Sum.elim Sum.inl (fun j => .inr (0,j))

def vertexEdge : Vertex (n-1) (n-1) (n^2) → Edge n :=
  Sum.elim (fun p => .inr (((timeEquiv n).symm p).1.succ,((timeEquiv n).symm p).2))
    (freeEdge ∘ (freeEquiv n).symm ∘ finSumFinEquiv.symm)

@[simp] theorem vertexEdge_outX (i j : Fin n) :
    vertexEdge (outX (time i j)) = .inl (i,j.succ) := by
  simp only [vertexEdge,outX,Sum.elim_inr,Function.comp_apply,Equiv.symm_apply_apply]
  rw [← freeEquiv_right,Equiv.symm_apply_apply]
  rfl

@[simp] theorem vertexEdge_outY (i j : Fin n) :
    vertexEdge (outY (time i j)) = .inr (i.succ,j) := by
  simp only [vertexEdge,outY,Sum.elim_inl,← timeEquiv_apply,Equiv.symm_apply_apply]

@[simp] theorem vertexEdge_startX (i : Fin n) :
    vertexEdge (start (xWire i)) = .inl (i,0) := by
  simp only [vertexEdge,start,Sum.elim_inr,Function.comp_apply,Equiv.symm_apply_apply]
  rw [← freeEquiv_left,Equiv.symm_apply_apply]
  rfl

@[simp] theorem vertexEdge_startY (j : Fin n) :
    vertexEdge (start (yWire j)) = .inr (0,j) := by
  simp only [vertexEdge,start,Sum.elim_inr,Function.comp_apply,Equiv.symm_apply_apply]
  rw [← freeEquiv_top,Equiv.symm_apply_apply]
  rfl

def edgeAt (q : Fin (Size n)) : Edge n :=
  let p := (finProdFinEquiv (m := n^2+1) (n := Width n)).symm q
  vertexEdge ((program n).live p.1 p.2)

def history (w : Edge n → E) : Fin (Size n) → E := w ∘ edgeAt

theorem cut_history (w : Edge n → E) (t : Fin (n^2+1)) (q : Fin (Width n)) :
    cut (history w) t q = w (vertexEdge ((program n).live t q)) := by
  simp [cut,cell,history,edgeAt]

@[simp] theorem history_x (w : Edge n → E) (i : Fin n) (j : Fin (n+1)) :
    X (history w) i j = w (.inl (i,j)) := by
  cases j using Fin.cases with
  | zero => simp [cut_history]
  | succ j => rw [x_out,cut_history,← xSlot_time i j,live_outX,vertexEdge_outX]

@[simp] theorem history_y (w : Edge n → E) (i : Fin (n+1)) (j : Fin n) :
    Y (history w) i j = w (.inr (i,j)) := by
  cases i using Fin.cases with
  | zero => simp [cut_history]
  | succ i => rw [y_out,cut_history,← ySlot_time i j,live_outY,vertexEdge_outY]

@[simp] theorem edges_history (w : Edge n → E) : edges (history w) = w := by
  ext (⟨i,j⟩ | ⟨i,j⟩) <;> simp [edges]

theorem free_history (w : Edge n → E) : free (history w) = w ∘ freeEdge := by
  ext (⟨i,j⟩ | j) <;> simp [free,freeEdge,cut_history]

variable {K : Type} [Field K] [Field E] [Algebra K E] {H : Biv K}

private theorem history_compatible_zero (w : Edge n → E) :
    (program n).CutCompatible (0 : Biv E) (history w) := by
  intro t
  refine ⟨fun q hx hy => ?_, by simp⟩
  rw [cut_history,cut_history,(program n).live_next t q hx hy]

theorem history_compatible {w : Edge n → E}
    (h : ∀ p, aeval w (gatePoly H p) = 0) :
    (program n).CutCompatible H (history w) := by
  have hc := history_compatible_zero w
  intro t
  refine ⟨(hc t).1,?_⟩
  obtain ⟨i,j,rfl⟩ := time_surjective t
  rw [xSlot_time,ySlot_time,← x_in hc,← y_in hc,← x_out,← y_out,
    history_x,history_y,history_x,history_y]
  specialize h (i,j)
  rw [gatePoly,map_sub,MvPolynomial.aeval_rename,MvPolynomial.aeval_rename] at h
  have hw (a b : Edge n) : w ∘ ![a,b] = ![w a,w b] := by
    funext i
    fin_cases i <;> rfl
  rw [hw,hw] at h
  exact sub_eq_zero.mp h

theorem history_right (w : Edge n → E) (i : Fin n) :
    cut (history w) (Fin.last (n^2)) (xWire i) = w (.inl (i,Fin.last n)) := by
  rw [← x_right (history_compatible_zero w),history_x]

theorem history_bottom (w : Edge n → E) (j : Fin n) :
    cut (history w) (Fin.last (n^2)) (yWire j) = w (.inr (Fin.last n,j)) := by
  rw [← y_bottom (history_compatible_zero w),history_y]

end ER.Rect
