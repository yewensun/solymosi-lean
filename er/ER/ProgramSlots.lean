import ER.Program

/-!
# Extracting the two coordinates used by a gate

Deleting the selected row and column leaves a pair of shorter tuples. The inverse
reinserts the two values at the original positions, including when the selected
position is an endpoint or when one of the shorter tuples is empty.
-/

namespace ER.Program

variable {a b m : ℕ} {A B : Finset ℤ}

/-- Separate the two selected entries from the remaining state at each step. -/
noncomputable def pairs (g : Program a b m) (A B : Finset ℤ) :
    Fin m → State a b A B ≃ Rest a b A B × (↥A × ↥B) := fun i =>
  (Equiv.prodCongr
    (Fin.insertNthEquiv (fun _ => ↥A) (g.row i)).symm
    (Fin.insertNthEquiv (fun _ => ↥B) (g.col i)).symm).trans
    ((Equiv.prodProdProdComm ↥A (Fin a → ↥A) ↥B (Fin b → ↥B)).trans
      (Equiv.prodComm _ _))

theorem pairs_apply (g : Program a b m) (i : Fin m) (s : State a b A B) :
    g.pairs A B i s =
      ((fun j => s.1 ((g.row i).succAbove j), fun j => s.2 ((g.col i).succAbove j)),
        (s.1 (g.row i), s.2 (g.col i))) := rfl

theorem observe_eq (g : Program a b m) (i : Fin m) (s : State a b A B) :
    observed (g.pairs A B) i s = seed s (g.xSlot i) := by
  rw [observed, pairs_apply, seed, xSlot, Fin.append_left]

/-- Evaluation of the real table agrees after embedding the integer inputs
and real output into the complex numbers. -/
theorem table_aeval (F : Poly) (x y : ℤ) :
    MvPolynomial.aeval ![(x : ℂ), (y : ℂ)] F = (table F x y : ℂ) := by
  unfold table
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => fin_cases j <;> simp [hp]

/-- Both the unchanged coordinates and the polynomial equation follow from
a single equality of the finite resampling keys. -/
theorem compatible_of_key (g : Program a b m) (F : Poly) (i : Fin m)
    (s t : State a b A B)
    (he : gateKey (g.pairs A B i) (table F) s = gateKey (g.pairs A B i) (table F) t) :
    g.Compatible F i (seed s) (seed t) := by
  constructor
  · intro j
    cases j using Fin.addCases with
    | left j =>
      intro hx _
      have hne : j ≠ g.row i := fun h => hx (congrArg (Fin.castAdd (b + 1)) h)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      have h : s.1 ((g.row i).succAbove k) = t.1 ((g.row i).succAbove k) :=
        congrArg (fun r => r.1.1 k) he
      rw [seed, seed, Fin.append_left, Fin.append_left, h]
    | right j =>
      intro _ hy
      have hne : j ≠ g.col i := fun h => hy (congrArg (Fin.natAdd (a + 1)) h)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      have h : s.2 ((g.col i).succAbove k) = t.2 ((g.col i).succAbove k) :=
        congrArg (fun r => r.1.2 k) he
      rw [seed, seed, Fin.append_right, Fin.append_right, h]
  · have h : table F (s.1 (g.row i)).val (s.2 (g.col i)).val =
        table F (t.1 (g.row i)).val (t.2 (g.col i)).val := congrArg Prod.snd he
    simp only [seed, xSlot, ySlot, Fin.append_left, Fin.append_right, table_aeval, h]

end ER.Program
