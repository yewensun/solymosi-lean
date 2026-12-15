import ER.RectStationary

/-!
# Dimension supplied by the edges outside a gate minor
-/

namespace ER.Rect

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ} [NeZero n]

/-- Removing one distinct edge per gate leaves exactly the dimension of
the program projection, regardless of which minor was chosen. -/
theorem complement_trdeg (f : Gate n ↪ Edge n) (w : Edge n → E)
    (hi : AlgebraicIndependent k (w ∘ (Subtype.val : {i // i ∉ Set.range f} → Edge n))) :
    ↑(Program.dim (n-1) (n-1) (n^2)) ≤ Algebra.trdeg k E := by
  classical
  have h : Cardinal.mk ↥(Set.range f)ᶜ ≤ Algebra.trdeg k E :=
    hi.cardinalMk_le_trdeg
  have hd : Fintype.card (Edge n) - Fintype.card (Gate n) =
      Program.dim (n-1) (n-1) (n^2) := by
    simp only [Edge, Gate, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Program.dim, Program.width, Nat.sub_add_cancel (NeZero.pos n)]
    apply Nat.sub_eq_of_eq_add
    ring
  rwa [Cardinal.mk_fintype, Fintype.card_compl_set, Fintype.card_range f, hd] at h

end ER.Rect
