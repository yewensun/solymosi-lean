import ER.AltInterior

/-!
# Non-boundary vertices lie on interior columns

A non-boundary vertex is an output of a gate. Reversing the order of
replacement shows it is also an input. Opposite parity on the two
interfaces forces the position to be strictly inside the path.
-/

namespace ER.Alternating.Grid.Layout
open Program
variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)

private theorem output_exists (v : Vertex a b m) (h : ∀ j, v ≠ start j) :
    ∃ i, v = outX i ∨ v = outY i := by
  rcases v with i|p
  · exact ⟨i,.inr rfl⟩
  obtain ⟨j|i,rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective p
  · exact (h j rfl).elim
  · exact ⟨i,.inl rfl⟩

private theorem edge_positions (v : Vertex a b m) (h : ∀ j, v ≠ D.g.pin j) :
    (∃ g : Gate K L s, (D.v v).1 = left K g.val ∧
      ((D.v v).2 = g.val.1.2 ∨ (D.v v).2 = g.val.1.2+1)) ∧
    (∃ g : Gate K L s, (D.v v).1 = right K g.val ∧
      ((D.v v).2 = g.val.1.2 ∨ (D.v v).2 = g.val.1.2+1)) := by
  constructor
  · obtain ⟨u,hu⟩ := (D.g.chronoPerm true).surjective v
    have hs : ∀ j, u ≠ start j := by
      intro j hj
      rw [hj,chronoPerm_start] at hu
      exact h (.inr j) hu.symm
    obtain ⟨i,hx | hy⟩ := output_exists u hs
    · rw [hx,chronoPerm_outX] at hu
      change D.g.inX i = v at hu
      refine ⟨D.e i,?_⟩
      rw [← hu,D.xIn]
      simp only [Grid.xIn]
      split <;> simp
    · rw [hy,chronoPerm_outY] at hu
      change D.g.inY i = v at hu
      refine ⟨D.e i,?_⟩
      rw [← hu,D.yIn]
      simp only [Grid.yIn]
      split <;> simp
  · obtain ⟨i,hx|hy⟩ := output_exists v (fun j => h (.inl j))
    · refine ⟨D.e i,?_⟩
      rw [hx,D.xOut]
      simp only [Grid.xOut]
      split <;> simp
    · refine ⟨D.e i,?_⟩
      rw [hy,D.yOut]
      simp only [Grid.yOut]
      split <;> simp

theorem internal_of_not_pin (v : Vertex a b m) (h : ∀ j, v ≠ D.g.pin j) :
    0 < (D.v v).1.1.1 ∧ (D.v v).1.1.1 < K ∧ (D.v v).1.1.2 = 0 ∧
      0 < (D.v v).2 ∧ (D.v v).2 < L := by
  obtain ⟨⟨g,hg,hgi⟩,⟨f,hf,hfi⟩⟩ := D.edge_positions v h
  have hg' := congrArg (fun p : Index s => p.1.1) hg
  have hf' := congrArg (fun p : Index s => p.1.1) hf
  simp only [left,right] at hg' hf'
  obtain ⟨h₁,h₂,h₃⟩ := mem_gates.mp g.property
  obtain ⟨h₄,h₅,h₆⟩ := mem_gates.mp f.property
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  have hn : g.val.1.1 ≠ 0 := by omega
  rw [hg]
  simp [left,tag,hn,h₁.ne]
end ER.Alternating.Grid.Layout
