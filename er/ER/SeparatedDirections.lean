import ER.SeparatedCriterion
import ER.GenericOrientation

/-!
# Algebraic alternatives in the two directions

For every nonspecial indecomposable polynomial, either both directions
support the alternating construction, or one direction has one of the
explicit row forms, or one direction has a strict ramification inequality.
In the latter branch the inequality holds in every algebraically closed
extension at every transcendental parameter, for all maximal extractions.
-/

namespace ER.Separated

variable {K : Type} [Field K] {F : Biv K}

/-- The strict numerical inequality for a row with no moving mixed curve. -/
def LargeRow (F : Biv K) : Prop :=
  ¬ MovingFactor F ∧ ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (x : L), Transcendental K x → Nonempty (Extraction F x) ∧
      ∀ e : Extraction F x, 2 * e.H.natDegree < e.ramification

variable [CharZero K] [IsAlgClosed K]

theorem shape_or_large (hn : ¬ ER.SpecialOver F) (hi : ER.IndecompOver F)
    (hm : ¬ MovingFactor F) : RowShape F ∨ LargeRow F := by
  by_cases hs : RowShape F
  · exact Or.inl hs
  refine Or.inr ⟨hm,?_⟩
  intro L _ _ _ x hx
  exact ((row_trichotomy hi hx (partial_ne hn 1)).resolve_left hm).resolve_left hs

theorem directions (hn : ¬ ER.SpecialOver F) (hi : ER.IndecompOver F) :
    (MovingFactor F ∧ MovingFactor (ER.flipOver F)) ∨
    (RowShape F ∨ RowShape (ER.flipOver F)) ∨
    (LargeRow F ∨ LargeRow (ER.flipOver F)) := by
  by_cases hm : MovingFactor F
  · by_cases h' : MovingFactor (ER.flipOver F)
    · exact Or.inl ⟨hm,h'⟩
    have hn' : ¬ ER.SpecialOver (ER.flipOver F) :=
      fun h => hn (by simpa only [ER.flipOver_flipOver] using h.flip)
    exact Or.inr ((shape_or_large hn' hi.flip h').imp Or.inr Or.inr)
  · exact Or.inr ((shape_or_large hn hi hm).imp Or.inl Or.inl)

end ER.Separated
