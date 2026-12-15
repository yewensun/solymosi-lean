import ER.NF.Moving
import ER.NF.Families
import ER.NF.ProgramChart

/-! Uniformity in the degree of the input field and the coefficients. -/
namespace ER.NF
open Filter
variable {d : ℕ} {F : ℕ → Poly}

theorem MovingGrid.eventually (l : ℕ) (hg : GenericFamily d F)
    (hd : ∀ i, (F i).totalDegree ≤ d) {p m : ℕ} (h : MovingGrid d F p m) :
    ∃ D σ, ∀ᶠ i in atTop, GridCase l (F i) ⟨p,m,D,σ⟩ := by
  obtain ⟨a,b,rfl,g,t,hg'⟩ := h
  let σ := 1 + d + l + Program.size a b m
  obtain ⟨D,hD⟩ := g.exceptional_of_generic hg (σ:=σ) (hg' _)
  refine ⟨D,σ,hD.mono ?_⟩
  intro i hi A B hK ha he _ _
  have hdeg : (orientation t (F i)).totalDegree ≤ σ := by
    rw [orient_degree]
    exact (hd i).trans (by unfold σ; omega)
  have hchart := g.chart _ (by unfold σ; omega) (by unfold σ; omega) hdeg hi ha he (hK.mono (by unfold σ; omega))
  cases t
  · exact Or.inl hchart
  · have hchart' := g.chart _ (by unfold σ; omega) (by unfold σ; omega)
      hdeg hi (he ▸ ha : 0 < B.card) he.symm (hK.swap.mono (by unfold σ; omega))
    exact Or.inr hchart'

theorem familyInput_of_moving (input : MovingInput) (l : ℕ) : FamilyInput l := by
  intro d F hg hf
  have hd := fun i => (hf i).1
  have non := fun i => (hf i).2.1
  rcases input d F hg hf with ⟨t,hr⟩ | rect | alt
  · have hd' : ∀ i, (orientation t (F i)).totalDegree ≤ d := fun i =>
      (orient_degree t _).le.trans (hd i)
    have hn : ∀ i, ¬Special (orientation t (F i)) := by
      cases t <;> simpa [orientation, special_swap] using non
    obtain ⟨C,hC⟩ := row_of_generic l hg hd' hn hr
    left
    refine ⟨C,hC.mono ?_⟩
    intro i hi
    cases t
    · exact Or.inl hi
    · exact Or.inr hi
  · exact .inr (.inl (fun k hk => (rect k hk).eventually l hg hd))
  · exact .inr (.inr (fun k hk => (alt k hk).eventually l hg hd))

theorem numberFieldER_of_moving (u : UniformBombieriLang.Statement) (input : MovingInput) :
    NumberFieldER := numberFieldER_of_families u (familyInput_of_moving input)

end ER.NF
