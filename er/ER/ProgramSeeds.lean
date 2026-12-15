import ER.Program

/-! The initial state gives an injective tuple of integer points on a product grid. -/

namespace ER.Program

variable {a b : ℕ} {A B : Finset ℤ}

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
    simpa only [seed, Fin.append_left, Int.cast_inj] using congrFun h (i.castAdd (b + 1))
  · funext j
    apply Subtype.ext
    simpa only [seed, Fin.append_right, Int.cast_inj] using congrFun h (j.natAdd (a + 1))

/-- Each horizontal coordinate takes values in the complex image of `A`,
and each vertical coordinate in the complex image of `B`. -/
theorem exists_grid (hs : A.card = B.card) :
    ∃ grid : Fin (width a b) → Finset ℂ, (∀ i, (grid i).card = A.card) ∧
      ∀ s : State a b A B, ∀ i, seed s i ∈ grid i := by
  let c : ℤ → ℂ := Int.cast
  have hc : Function.Injective c := Int.cast_injective
  refine ⟨Fin.append (fun _ : Fin (a + 1) => A.image c) (fun _ : Fin (b + 1) => B.image c),
    ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Finset.card_image_of_injective _ hc]
    · rw [Fin.append_right, Finset.card_image_of_injective _ hc, hs]
  · intro s i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [seed, Fin.append_left, Fin.append_left]
      exact Finset.mem_image_of_mem c (s.1 j).property
    · rw [seed, Fin.append_right, Fin.append_right]
      exact Finset.mem_image_of_mem c (s.2 j).property

theorem seed_integer (s : State a b A B) (i : Fin (width a b)) :
    ∃ x : ℤ, seed s i = (x : ℂ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact ⟨(s.1 j).val, Fin.append_left _ _ _⟩
  · exact ⟨(s.2 j).val, Fin.append_right _ _ _⟩

end ER.Program
