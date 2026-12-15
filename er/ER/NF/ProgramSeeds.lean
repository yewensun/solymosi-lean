import ER.NF.Program

/-! The initial state gives an injective tuple of complex points on a product grid. -/

namespace ER.NF.Program

variable {a b : ℕ} {A B : Finset ℂ}

theorem states_card (hs : A.card = B.card) :
    Fintype.card (State a b A B) = A.card ^ width a b := by
  simp only [State, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, width, pow_add, hs]

theorem seed_injective :
    Function.Injective (seed (a := a) (b := b) (A := A) (B := B)) := by
  intro s t h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    simpa only [seed, Fin.append_left] using congrFun h (i.castAdd (b + 1))
  · funext j
    apply Subtype.ext
    simpa only [seed, Fin.append_right] using congrFun h (j.natAdd (a + 1))

/-- The horizontal and vertical coordinates range over the original two sets. -/
theorem exists_grid (hs : A.card = B.card) :
    ∃ grid : Fin (width a b) → Finset ℂ, (∀ i, (grid i).card = A.card) ∧
      ∀ s : State a b A B, ∀ i, seed s i ∈ grid i := by
  refine ⟨Fin.append (fun _ : Fin (a + 1) => A) (fun _ : Fin (b + 1) => B), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right, hs]
  · intro s i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [seed, Fin.append_left, Fin.append_left]
      exact (s.1 j).property
    · rw [seed, Fin.append_right, Fin.append_right]
      exact (s.2 j).property

/-- Every seed lies in the common field containing both input sets. -/
theorem seed_mem {K : IntermediateField ℚ ℂ} (hA : ∀ x ∈ A, x ∈ K) (hB : ∀ y ∈ B, y ∈ K)
    (s : State a b A B) (i : Fin (width a b)) : seed s i ∈ K := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [seed, Fin.append_left]
    exact hA _ (s.1 j).property
  · rw [seed, Fin.append_right]
    exact hB _ (s.2 j).property

end ER.NF.Program
