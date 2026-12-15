import ER.FormIGrid
import ER.FormIILimit
import ER.DoubleGrid
import ER.GeometricRows

/-!
# The low-genus row alternatives

In the second family, the equal-degree specialization uses the first
grid theorem. The other specialization uses the two-root theorem.
-/
namespace ER
open Separated

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Biv k}

theorem Separated.FormII.grid (strict : StrictAbsoluteGT) (restrict : RestrictGT)
    (desc : DescendGT) (spec : SpecialGT) (h : FormII F)
    (hn : ¬ SpecialOver F) (hi : IndecompOver F) (N : ℕ) (hN : 3 ≤ N) :
    FixedGrid F (2*N) (N^2) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨P,⟨fam⟩,alt⟩ := FormIILimit.exists_model hn h
  rcases alt with ⟨e,B,s,c,hm,hs⟩ | ⟨a,b,d,m,n,c,f,h0,hd⟩
  · exact fam.grid restrict desc spec hn hi hs (by omega) (hm.boundaryGT strict N)
  · apply fam.grid restrict desc spec hn hi _ (by omega)
    · rw [h0]
      exact hd.boundaryGT strict N
    · rw [h0]
      exact TwoRoot.initial_nonspecial hd

theorem Separated.RowShape.geometry (strict : StrictAbsoluteGT) (restrict : RestrictGT)
    (desc : DescendGT) (spec : SpecialGT) (h : RowShape F)
    (hn : ¬ SpecialOver F) (hi : IndecompOver F) : FixedGeometry F := by
  rcases h with h | h | h | h
  · exact h.geometry strict restrict desc spec (by decide) hn hi
  · exact h.geometry strict restrict desc spec (by decide) hn hi
  · exact h.geometry strict restrict desc spec (by decide) hn hi
  · exact .inr (.inr (.inl (h.grid strict restrict desc spec hn hi)))

theorem fixedGeometry_of_mixed (strict : StrictAbsoluteGT) (restrict : RestrictGT)
    (desc : DescendGT) (spec : SpecialGT)
    (mixed : ∀ H : Biv k, ¬ SpecialOver H → IndecompOver H →
      MovingFactor H → MovingFactor (flip H) → FixedGeometry H)
    (hn : ¬ SpecialOver F) (hi : IndecompOver F) : FixedGeometry F := by
  have hn' : ¬ SpecialOver (flipOver F) := not_special_oriented hn true
  rcases directions hn hi with ⟨ha,hb⟩ | (hs|hs) | (hl|hl)
  · exact mixed F hn hi ha hb
  · exact hs.geometry strict restrict desc spec hn hi
  · exact (hs.geometry strict restrict desc spec hn' hi.flip).unflip
  · exact .inl ⟨false, hl.rowGT strict restrict desc hn hi⟩
  · exact .inl ⟨true, hl.rowGT strict restrict desc hn' hi.flip⟩

end ER
