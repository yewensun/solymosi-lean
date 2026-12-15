import ER.ResidueDet

/-!
# Determinant of a sweep through the gates

A gate has two new vertices at its rank. The equation may involve both of
them. The corresponding free coordinate only involves the first and older
vertices. Putting the first before the second makes the stack triangular.
-/

namespace ER.SweepDet

open Matrix

abbrev V (p m : ℕ) := Fin m ⊕ Fin (p+m)

variable {p m : ℕ}

def P (j : Fin p) : V p m := Sum.inr (finSumFinEquiv (Sum.inl j))
def X (i : Fin m) : V p m := Sum.inr (finSumFinEquiv (Sum.inr i))
def Y (i : Fin m) : V p m := Sum.inl i

/-- The pins have rank zero. Both new vertices of a gate have the same rank. -/
def rank' (r : Fin m → ℕ) : V p m → ℕ :=
  Sum.elim (fun i => r i + 1)
    ((Sum.elim (fun _ : Fin p => 0) (fun i => r i + 1)) ∘ finSumFinEquiv.symm)

@[simp] theorem rank_P (r : Fin m → ℕ) (j : Fin p) : rank' r (P j) = 0 := by
  simp only [P, rank', Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem rank_X (r : Fin m → ℕ) (i : Fin m) :
    rank' r (X (p := p) i) = r i + 1 := by
  simp only [X, rank', Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply]

@[simp] theorem rank_Y (r : Fin m → ℕ) (i : Fin m) :
    rank' r (Y (p := p) i) = r i + 1 := rfl

theorem cases_vertex (v : V p m) :
    (∃ j, v = P j) ∨ (∃ i, v = X i) ∨ (∃ i, v = Y i) := by
  rcases v with i | a
  · exact Or.inr (Or.inr ⟨i, rfl⟩)
  obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective a
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)

def orderRank (r : Fin m → ℕ) (v : V p m) : ℕ :=
  2 * rank' r v + if v.isLeft then 1 else 0

theorem orderRank_lt {r : Fin m → ℕ} {v w : V p m} (h : rank' r v < rank' r w) :
    orderRank r v < orderRank r w := by
  unfold orderRank
  split_ifs <;> omega

theorem orderRank_X_lt_Y (r : Fin m → ℕ) (i : Fin m) :
    orderRank r (X (p := p) i) < orderRank r (Y (p := p) i) := by
  unfold orderRank
  rw [rank_X, rank_Y]
  exact Nat.lt_succ_self _

variable {E : Type*} [CommRing E]
variable (R : Matrix (Fin m) (V p m) E) (B : Matrix (Fin (p+m)) (V p m) E)
  (e : Equiv.Perm (V p m)) (r : Fin m → ℕ)
variable (hR : ∀ i v, R i (e v) ≠ 0 → rank' r v ≤ r i + 1 ∧
    (rank' r v = r i + 1 → v = X i ∨ v = Y i))
  (hP : ∀ j v, B (finSumFinEquiv (Sum.inl j)) (e v) = if v = P j then 1 else 0)
  (hX : ∀ i v, B (finSumFinEquiv (Sum.inr i)) (e v) ≠ 0 → v = X i ∨ rank' r v < r i + 1)

include hR hP hX in
theorem triangular (i j : V p m) (hne : i ≠ j)
    (hn : (R.fromRows B).submatrix id e i j ≠ 0) :
    orderRank r j < orderRank r i := by
  rcases cases_vertex i with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
  · change B (finSumFinEquiv (Sum.inl a)) (e j) ≠ 0 at hn
    rw [hP, ite_eq_right hne.symm] at hn
    exact (hn rfl).elim
  · rcases hX a j hn with he | hr
    · exact (hne he.symm).elim
    apply orderRank_lt
    rwa [rank_X]
  · obtain ⟨hle, heq⟩ := hR a j hn
    rcases hle.lt_or_eq with hlt | he
    · apply orderRank_lt
      rwa [rank_Y]
    rcases heq he with rfl | hy
    · exact orderRank_X_lt_Y r a
    · exact (hne hy.symm).elim

include hP in
theorem diagonal_prod :
    (∏ v, (R.fromRows B).submatrix id e v v) =
      ∏ i, R i (e (Y i)) * B (finSumFinEquiv (Sum.inr i)) (e (X i)) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_add, Finset.prod_mul_distrib]
  have hpin : ∏ j : Fin p, B (finSumFinEquiv (Sum.inl j)) (e (P j)) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [hP, ite_eq_left rfl]
  change (∏ i, R i (e (Y i))) *
    ((∏ j : Fin p, B (finSumFinEquiv (Sum.inl j)) (e (P j))) *
      ∏ i : Fin m, B (finSumFinEquiv (Sum.inr i)) (e (X i))) = _
  rw [hpin, one_mul]

include hR hP hX in
theorem det_pivoted :
    ((R.fromRows B).submatrix id e).det =
      ∏ i, R i (e (Y i)) * B (finSumFinEquiv (Sum.inr i)) (e (X i)) := by
  rw [ResidueDet.det_of_triangular_rev _ (orderRank r) (triangular R B e r hR hP hX)]
  exact diagonal_prod R B e hP

include hR hP hX in
theorem det_sq :
    (R.fromRows B).det ^ 2 =
      (∏ i, R i (e (Y i)) * B (finSumFinEquiv (Sum.inr i)) (e (X i))) ^ 2 := by
  have he := ResidueDet.det_sq_reorder (R.fromRows B) (Equiv.refl _) e
  rw [Equiv.coe_refl, submatrix_id_id, det_pivoted R B e r hR hP hX] at he
  exact he

/-- An equivalent support condition can be stated by listing the two pivots
of a gate and giving the pin rows as ordinary coordinate selectors. -/
theorem det_sq_of_cases
    (hr : ∀ i v, R i (e v) ≠ 0 → v = X i ∨ v = Y i ∨ rank' r v < r i + 1)
    (hp : ∀ j w, B (finSumFinEquiv (Sum.inl j)) w = if w = e (P j) then 1 else 0)
    (hx : ∀ i v, B (finSumFinEquiv (Sum.inr i)) (e v) ≠ 0 → v = X i ∨ rank' r v < r i + 1) :
    (R.fromRows B).det ^ 2 =
      (∏ i, R i (e (Y i)) * B (finSumFinEquiv (Sum.inr i)) (e (X i))) ^ 2 := by
  apply det_sq R B e r _ _ hx
  · intro i v hv
    rcases hr i v hv with rfl | rfl | ht
    · exact ⟨(rank_X r i).le, fun _ => Or.inl rfl⟩
    · exact ⟨(rank_Y r i).le, fun _ => Or.inr rfl⟩
    · exact ⟨ht.le, fun he => (ht.ne he).elim⟩
  · intro j v
    simp only [hp, Equiv.apply_eq_iff_eq]

end ER.SweepDet
