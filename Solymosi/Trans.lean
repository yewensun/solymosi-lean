import ER.VertexProjection

/-! Transcendence of all live coordinates in a generic history. -/
namespace Solymosi
open ER.Program MvPolynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}

theorem all_trans (g : ER.Program a b m)
    {H : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
    (_h0 : H.degreeOf 0 ≠ 0) (h1 : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z)) :
    ∀ j, Transcendental k (g.value z j) := by
  intro v
  rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [value_start]
    exact (g.cut_independent h1 hc hp 0).transcendental j
  · rw [value_outX]
    exact (g.cut_independent h1 hc hp i.succ).transcendental _
  · rw [value_outY]
    exact (g.cut_independent h1 hc hp i.succ).transcendental _

end Solymosi
