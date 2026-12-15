import ER.RectRank

/-!
# Polynomial gate equations at a stationary history

Every edge has its own variable, including the pinned ones. We take the
formal Jacobian only in the internal edge variables and identify it with
the weighted incidence matrix.
-/

noncomputable section
namespace ER.Rect

open Program
open MvPolynomial (aeval pderiv rename)
open Separated (Biv)

variable {K E : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}

abbrev Edge (n : ℕ) := (Fin n × Fin (n+1)) ⊕ (Fin (n+1) × Fin n)

def interior (q : Interior n) : Edge n :=
  Sum.elim (fun p => .inl (p.1,(beforeEdge p.2).succ))
    (fun p => .inr ((beforeEdge p.1).succ,p.2)) q

theorem interior_injective : Function.Injective (interior (n := n)) := by
  rintro (⟨i,j⟩ | ⟨i,j⟩) (⟨i',j'⟩ | ⟨i',j'⟩) h <;>
    simp [interior,beforeEdge,Fin.ext_iff] at h ⊢ <;> exact h

def gatePoly {K : Type} [CommRing K] (H : MvPolynomial (Fin 2) K) (p : Gate n) : MvPolynomial (Edge n) K :=
  rename ![Sum.inl (p.1,p.2.castSucc),Sum.inr (p.1.castSucc,p.2)] H -
  rename ![Sum.inl (p.1,p.2.succ),Sum.inr (p.1.succ,p.2)] H

def gateJac (H : Biv K) (w : Edge n → E) : Matrix (Gate n) (Interior n) E :=
  Matrix.of fun p q => aeval w (pderiv (interior q) (gatePoly H p))

def stationary (x y : Fin n → E) : Edge n → E :=
  Sum.elim (fun p => x p.1) (fun p => y p.2)

private theorem slot_eval {V : Type} (a b : V) (w : V → E) (H : Biv K) :
    aeval w (rename ![a,b] H) = aeval ![w a,w b] H := by
  rw [MvPolynomial.aeval_rename]
  have h : w ∘ ![a,b] = ![w a,w b] := by funext i; fin_cases i <;> rfl
  rw [h]

private theorem slot_partial {V : Type} [DecidableEq V] (a b v : V) (H : Biv K) :
    pderiv v (rename ![a,b] H) =
      (if a = v then rename ![a,b] (pderiv 0 H) else 0) +
      (if b = v then rename ![a,b] (pderiv 1 H) else 0) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simp only [map_add,hP,hQ]
    by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp [ha,hb]
    ring
  | mul_X P i hP =>
    rw [map_mul,MvPolynomial.pderiv_mul,hP]
    fin_cases i <;> by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp [MvPolynomial.pderiv_X,ha,hb] <;> ring

private theorem is_after (j : Fin n) (t : Fin (n-1)) :
    j.castSucc = (beforeEdge t).succ ↔ j = afterEdge t := by
  change j.castSucc = (afterEdge t).castSucc ↔ _
  simp

theorem stationary_zero (H : Biv K) (x y : Fin n → E) (p : Gate n) :
    aeval (stationary x y) (gatePoly H p) = 0 := by
  rw [gatePoly,map_sub,slot_eval,slot_eval]
  exact sub_self _

private theorem slot_cond {V : Type} (w : V → E) (P : MvPolynomial V K)
    (p : Prop) [Decidable p] :
    aeval w (if p then P else 0) = if p then aeval w P else 0 := by
  split <;> simp

theorem gateJac_stationary (H : Biv K) (x y : Fin n → E) :
    gateJac H (stationary x y) = stationaryJac H x y := by
  ext ⟨i,j⟩ (⟨r,s⟩ | ⟨r,s⟩) <;>
    simp [gateJac,gatePoly,slot_partial,interior,stationaryJac,jac,atPair,
      is_after,slot_cond,slot_eval,stationary]

theorem stationary_rank_poly [CharZero K] {H : Biv K} {x y : Fin n → E}
    (hn : ¬ SpecialOver H) (hn' : 2 ≤ n) (hi : AlgebraicIndependent K (Sum.elim x y)) :
    (gateJac H (stationary x y)).rank = n^2 := by
  rw [gateJac_stationary]
  exact stationary_rank hn hn' hi

theorem stationary_minor_poly [CharZero K] {H : Biv K} {x y : Fin n → E}
    (hn : ¬ SpecialOver H) (hn' : 2 ≤ n) (hi : AlgebraicIndependent K (Sum.elim x y)) :
    ∃ f : Gate n ↪ Interior n,
      ((gateJac H (stationary x y)).submatrix id f).det ≠ 0 := by
  rw [gateJac_stationary]
  exact stationary_minor hn hn' hi

variable [NeZero n]

def edges (z : Fin (Size n) → E) : Edge n → E :=
  Sum.elim (fun p => X z p.1 p.2) (fun p => Y z p.1 p.2)

theorem gate_zero {H : Biv K} {z : Fin (Size n) → E}
    (hc : (program n).CutCompatible H z) (p : Gate n) :
    aeval (edges z) (gatePoly H p) = 0 := by
  rw [gatePoly,map_sub,slot_eval,slot_eval]
  exact sub_eq_zero.mpr (equation hc p.1 p.2)

def stationaryCut (x y : Fin n → E) : Fin (Width n) → E :=
  Sum.elim (x ∘ (wire n).symm) (y ∘ (wire n).symm) ∘ finSumFinEquiv.symm

def stationaryHistory (x y : Fin n → E) (q : Fin (Size n)) : E :=
  stationaryCut x y ((finProdFinEquiv (m := n^2+1) (n := Width n)).symm q).2

omit [Field E] in
@[simp] theorem cut_stationary (x y : Fin n → E) (t : Fin (n^2+1)) :
    cut (stationaryHistory x y) t = stationaryCut x y := by
  funext j
  simp [stationaryHistory,cut,cell]

theorem compatible_stationary (H : Biv K) (x y : Fin n → E) :
    (program n).CutCompatible H (stationaryHistory x y) := by
  intro p
  simp

omit [Field E] in
theorem edges_stationary (x y : Fin n → E) :
    edges (stationaryHistory x y) = stationary x y := by
  ext (⟨i,j⟩ | ⟨i,j⟩)
  · cases j using Fin.cases <;>
      simp [edges,stationary,x_out,stationaryCut,xWire]
  · cases i using Fin.cases <;>
      simp only [edges,stationary,y_out,y_top,stationaryCut,yWire,cut_stationary,
        Sum.elim_inr,Function.comp_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.symm_apply_apply]

/-- The stationary history is a regular solution with all four sides pinned. -/
theorem stationary_regular [CharZero K] {H : Biv K} {x y : Fin n → E}
    (hn : ¬ SpecialOver H) (hn' : 2 ≤ n) (hi : AlgebraicIndependent K (Sum.elim x y)) :
    (program n).CutCompatible H (stationaryHistory x y) ∧
    (∀ p, aeval (edges (stationaryHistory x y)) (gatePoly H p) = 0) ∧
    ∃ f : Gate n ↪ Interior n,
      ((gateJac H (edges (stationaryHistory x y))).submatrix id f).det ≠ 0 := by
  have hc := compatible_stationary H x y
  refine ⟨hc,gate_zero hc,?_⟩
  rw [edges_stationary]
  exact stationary_minor_poly hn hn' hi

end ER.Rect
