import ER.AbsoluteHistory
import ER.FixedGeometry
import ER.TwistedCritical
import ER.TwistedOrder

/-!
# Shifted rectangles as witnesses for the fixed geometric alternative

For each n ≥ 3 the rectangle has n rows, 2n columns and 2n+1 tracks.
It uses exactly the prescribed number of gates. Any remaining boundary
wires are idle. The schedule admits both crossed sweep orders, and
diagonal tracks form a matching without repeated pairs.

The final theorems separate the geometric task from these bookkeeping
steps. They require absolute forms for the shifted layouts. The passage
from these forms to general type uses the strict absolute criterion.
-/

namespace ER

open Program Twisted

namespace Twisted

/-- Allocate one row wire and one column wire per corresponding track.
All spare wires are assigned to the column side. -/
theorem layout_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℕ, width a b = altP n ∧
      Nonempty (Layout a b (altM n) n (2*n) (2*n+1)) := by
  have hw := altP_lower n hn
  rw [Nat.add_mul] at hw
  have hx : 0 < n * (2*n+1) := Nat.mul_pos hn (Nat.succ_pos _)
  have hy : 0 < 2*n * (2*n+1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  refine ⟨n * (2*n+1) - 1, altP n - n * (2*n+1) - 1, ?_, ?_⟩
  · unfold width
    omega
  · exact Layout.nonempty (by omega) (by omega) (altM_eq n)

/-- The size, both crossed orders and the matching are available
simultaneously on one layout. -/
theorem layout_checklist (n : ℕ) (hn : 3 ≤ n) :
    ∃ a b : ℕ, width a b = altP n ∧
      ∃ L : Layout a b (altM n) n (2*n) (2*n+1),
        (∀ dir, L.program.Ordered dir (L.rank dir)) ∧
        Alternating.Matching (Meet n (2*n) (2*n+1)) := by
  obtain ⟨a,b,hw,⟨L⟩⟩ := layout_exists n (by omega)
  exact ⟨a,b,hw,L,L.ordered_rank,matching n (Nat.lt_succ_self _)⟩

end Twisted

variable {k : Type} [Field k] [CharZero k] {H : MvPolynomial (Fin 2) k}

omit [CharZero k] in
theorem not_special_oriented (hn : ¬ SpecialOver H) (t : Bool) :
    ¬ SpecialOver (orientedOver t H) := by
  cases t
  · exact hn
  · intro hf
    change SpecialOver (flipOver H) at hf
    exact hn (by simpa only [flipOver_flipOver] using hf.flip)

/-- A chosen shifted rectangle with absolute forms gives the required
fixed grid. The orientations can be chosen separately for each size. -/
theorem FixedGrid.of_twisted (strict : StrictAbsoluteGT) (hn : ¬ SpecialOver H)
    {n a b : ℕ} (hw : width a b = altP n)
    (L : Layout a b (altM n) n (2*n) (2*n+1)) (t : Bool)
    (h : L.program.AbsoluteForms (orientedOver t H)) :
    FixedGrid H (altP n) (altM n) := by
  refine ⟨a,b,hw,L.program,t,?_⟩
  exact L.program.boundary_of_absolute strict
    (not_special_degreeOf_ne_zero (not_special_oriented hn t) 1) h

/-- A version exposing the two orders and the matching directly to the
proof of the absolute form estimate. -/
theorem FixedGeometry.of_twisted_orders (strict : StrictAbsoluteGT) (hn : ¬ SpecialOver H)
    (h : ∀ n : ℕ, 3 ≤ n → ∀ {a b : ℕ},
      width a b = altP n → ∀ L : Layout a b (altM n) n (2*n) (2*n+1),
      (∀ dir, L.program.Ordered dir (L.rank dir)) →
      Alternating.Matching (Meet n (2*n) (2*n+1)) →
      ∃ t : Bool, L.program.AbsoluteForms (orientedOver t H)) :
    FixedGeometry H := by
  refine .inr (.inr (.inr ?_))
  intro n hsize
  obtain ⟨a,b,hw,L,ho,hm⟩ := layout_checklist n hsize
  obtain ⟨t,ht⟩ := h n hsize hw L ho hm
  exact FixedGrid.of_twisted strict hn hw L t ht

/-- Verify the absolute form estimate on all shifted layouts in a fixed
orientation. Neither the number of idle wires nor their placement matters. -/
theorem FixedGeometry.of_twisted_oriented (strict : StrictAbsoluteGT) (hn : ¬ SpecialOver H)
    (t : Bool) (h : ∀ n : ℕ, 3 ≤ n → ∀ {a b m : ℕ} (L : Layout a b m n (2*n) (2*n+1)),
      L.program.AbsoluteForms (orientedOver t H)) : FixedGeometry H :=
  FixedGeometry.of_twisted_orders strict hn
    (fun n hs _ _ _ L _ _ => ⟨t, h n hs L⟩)

/-- In the original orientation it suffices to construct the absolute
forms on arbitrary shifted layouts of the indicated sizes. -/
theorem FixedGeometry.of_twisted (strict : StrictAbsoluteGT) (hn : ¬ SpecialOver H)
    (h : ∀ n : ℕ, 3 ≤ n → ∀ {a b m : ℕ} (L : Layout a b m n (2*n) (2*n+1)),
      L.program.AbsoluteForms H) : FixedGeometry H :=
  FixedGeometry.of_twisted_oriented strict hn false h

end ER
