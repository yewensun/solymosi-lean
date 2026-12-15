import ER.NF.Histories
import ER.NF.ProgramSlots
import ER.NF.ProgramSeeds
import ER.NF.ProgramEquations

/-!
Pass from an algebraic statement about a concrete schedule over ℂ directly to
a chart for the number-field counting argument. Initial and final states supply
the boundary. Repeated coordinates at successive cuts are constrained by
linear equations, so they do not create extra choices.
-/

namespace ER.NF.Program

variable {a b m D σ : ℕ} {A B : Finset ℂ}

theorem chart (g : Program a b m) (F : Poly)
    (hs : 1 ≤ σ) (hn : size a b m ≤ σ) (hd : F.totalDegree ≤ σ)
    (h : g.Exceptional F D σ) (ha : 0 < A.card) (he : A.card = B.card)
    (hK : Inputs σ A B) :
    Nonempty (Chart F A B (width a b) m D σ) := by
  classical
  obtain ⟨K,hfin,hKdegree,hA,hB⟩ := hK
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ha
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (he ▸ ha : 0 < B.card)
  let s : State a b A B := (fun _ => ⟨x,hx⟩, fun _ => ⟨y,hy⟩)
  obtain ⟨grid,hsz,hmem⟩ := exists_grid (a:=a) (b:=b) he
  obtain ⟨P,hP,hdeg,hE⟩ := h
  let U := regularPaths F (g.pairs A B) seed P
  have valid : ∀ l ∈ U, ∃ t : Run a b m A B, l = List.ofFn t ∧
      encode t ∈ g.fiber F (seed (t 0)) (seed (t (Fin.last m))) ∧
      MvPolynomial.eval (g.project (encode t)) P ≠ 0 := by
    intro l hl
    obtain ⟨u,rfl,hk,hu⟩ := hl
    let t : Run a b m A B := fun i => u i.val
    refine ⟨t,rfl,?_,?_⟩
    · refine ⟨atTime_encode t _,atTime_encode t _,?_⟩
      intro i
      rw [atTime_encode,atTime_encode]
      exact g.compatible_of_key F i _ _ (hk i)
    · simpa only [project, atTime_encode, observe_eq, t, Fin.val_zero, Fin.val_succ] using hu
  obtain ⟨geom⟩ := history_data g F σ hs hn (fun l r => g.cutOut F l r hs hd)
    seed_injective K hfin hKdegree (seed_mem hA hB) (states_card he) s P hE U valid
  exact ⟨{ S := State a b A B, W := Rest a b A B, states := states_card he,
           grid := grid, size := hsz, seed := seed, inject := seed_injective, mem := hmem,
           pairs := g.pairs A B, P := P, nonzero := hP, degree := hdeg, geometry := geom }⟩

end ER.NF.Program
