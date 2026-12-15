import ER.SweepDet

/-!
# Determinant of a sweep with paired pivots

The pin selectors form the initial identity block. Both rows at a gate may
use both of its pivots, so each later diagonal block has size two. Reordering
columns affects only the sign of the determinant.
-/

namespace ER.SweepDet

open Matrix

variable {p m : ℕ} {E : Type} [Field E]

private def blockIndex (r : Equiv.Perm (Fin m)) (v : V p m) : Fin (m+1) :=
  ⟨rank' (fun j => (r j).val) v, by
    rcases cases_vertex v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [rank_P]; omega
    · rw [rank_X]; exact Nat.succ_lt_succ (r i).isLt
    · rw [rank_Y]; exact Nat.succ_lt_succ (r i).isLt⟩

private theorem block_X (r : Equiv.Perm (Fin m)) (i : Fin m) :
    blockIndex r (X (p := p) i) = (r i).succ := Fin.ext (rank_X _ _)

private theorem block_Y (r : Equiv.Perm (Fin m)) (i : Fin m) :
    blockIndex r (Y (p := p) i) = (r i).succ := rfl

private theorem block_P (r : Equiv.Perm (Fin m)) (j : Fin p) :
    blockIndex r (P j) = 0 := Fin.ext (rank_P _ _)

/-- The gate block is indexed in the order Y, X. -/
private noncomputable def pairEquiv (r : Equiv.Perm (Fin m)) (i : Fin m) :
    Fin 2 ≃ {v : V p m // blockIndex r v = (r i).succ} :=
  Equiv.ofBijective ![⟨Y i, block_Y r i⟩, ⟨X i, block_X r i⟩] (by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (Sum.inl_ne_inr (congrArg Subtype.val hab)).elim
      · exact (Sum.inr_ne_inl (congrArg Subtype.val hab)).elim
      · rfl
    · rintro ⟨v,hv⟩
      rcases cases_vertex v with ⟨j,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
      · rw [block_P] at hv
        exact (Fin.succ_ne_zero _ hv.symm).elim
      · rw [block_X,Fin.succ_inj] at hv
        obtain rfl := r.injective hv
        exact ⟨1,rfl⟩
      · rw [block_Y,Fin.succ_inj] at hv
        obtain rfl := r.injective hv
        exact ⟨0,rfl⟩)

private theorem det_pair (A : Matrix (V p m) (V p m) E)
    (r : Equiv.Perm (Fin m)) (i : Fin m) :
    (Aᵀ.toSquareBlock (blockIndex r) (r i).succ).det =
      A (Y i) (Y i) * A (X i) (X i) - A (Y i) (X i) * A (X i) (Y i) := by
  rw [← det_submatrix_equiv_self (pairEquiv r i), ← det_transpose, det_fin_two]
  rfl

theorem det_sq_of_pairs (R : Matrix (Fin m) (V p m) E) (B : Matrix (Fin (p+m)) (V p m) E)
    (e : Equiv.Perm (V p m)) (r : Equiv.Perm (Fin m))
    (hr : ∀ i v, R i (e v) ≠ 0 →
      v = X i ∨ v = Y i ∨ rank' (fun j => (r j).val) v < (r i).val + 1)
    (hp : ∀ j w, B (finSumFinEquiv (Sum.inl j)) w = if w = e (P j) then 1 else 0)
    (hx : ∀ i v, B (finSumFinEquiv (Sum.inr i)) (e v) ≠ 0 →
      v = X i ∨ v = Y i ∨ rank' (fun j => (r j).val) v < (r i).val + 1) :
    (R.fromRows B).det ^ 2 =
      (∏ i, (R i (e (Y i)) * B (finSumFinEquiv (Sum.inr i)) (e (X i)) -
        R i (e (X i)) * B (finSumFinEquiv (Sum.inr i)) (e (Y i)))) ^ 2 := by
  let A := (R.fromRows B).submatrix id e
  have earlier (i : Fin m) (v : V p m)
      (h : v = X i ∨ v = Y i ∨ rank' (fun j => (r j).val) v < (r i).val + 1) :
      blockIndex r v ≤ (r i).succ := by
    rcases h with rfl | rfl | h
    · exact (block_X r i).le
    · exact (block_Y r i).le
    · exact h.le
  have ht : Aᵀ.BlockTriangular (blockIndex r) := by
    intro v w h
    by_contra hn
    apply (not_le_of_gt h)
    rcases cases_vertex w with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · change B (finSumFinEquiv (Sum.inl j)) (e v) ≠ 0 at hn
      by_cases hv : v = P j
      · rw [hv]
      · rw [hp, ite_eq_right (fun he => hv (e.injective he))] at hn
        exact (hn rfl).elim
    · rw [block_X]
      exact earlier i v (hx i v hn)
    · rw [block_Y]
      exact earlier i v (hr i v hn)
  have hpin : Aᵀ.toSquareBlock (blockIndex r) 0 = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change A j.val i.val = _
    have hj := j.property
    rcases cases_vertex j.val with ⟨t,he⟩ | ⟨t,he⟩ | ⟨t,he⟩
    · rw [he]
      change B (finSumFinEquiv (Sum.inl t)) (e i.val) = _
      simp only [hp,Equiv.apply_eq_iff_eq,← he,Subtype.val_inj]
    · rw [he,block_X] at hj
      exact (Fin.succ_ne_zero _ hj).elim
    · rw [he,block_Y] at hj
      exact (Fin.succ_ne_zero _ hj).elim
  have h := ResidueDet.det_sq_reorder (R.fromRows B) (Equiv.refl _) e
  rw [Equiv.coe_refl, submatrix_id_id] at h
  refine h.trans ?_
  change A.det ^ 2 = _
  rw [← det_transpose, ht.det_fintype, Fin.prod_univ_succ, hpin, det_one, one_mul]
  rw [← Equiv.prod_comp r (fun i => (Aᵀ.toSquareBlock (blockIndex r) i.succ).det)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact det_pair A r i

end ER.SweepDet
