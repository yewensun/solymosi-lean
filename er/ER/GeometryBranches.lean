import ER.SeparatedDirections
import ER.TwistedPure

/-!
# The remaining branches for a fixed polynomial

Both directions are covered by the same classification. The crossed
determinant argument already treats the two-pure-terms case of the
mixed-pair branch.
-/
namespace ER
open MvPolynomial Program Separated
variable {k : Type} [Field k] {H : MvPolynomial (Fin 2) k}

theorem orientedOver_flip (t : Bool) (H : MvPolynomial (Fin 2) k) :
    orientedOver t (flipOver H) = orientedOver (!t) H := by
  cases t
  · rfl
  · exact flipOver_flipOver H

theorem FixedGrid.unflip {p m : ℕ} (h : FixedGrid (flipOver H) p m) : FixedGrid H p m := by
  obtain ⟨a,b,hw,g,t,hg⟩ := h
  rw [orientedOver_flip] at hg
  exact ⟨a,b,hw,g,!t,hg⟩

theorem FixedGeometry.unflip (h : FixedGeometry (flipOver H)) : FixedGeometry H := by
  rcases h with ⟨t,ht⟩ | ⟨t,ht⟩ | ha | ha
  · rw [orientedOver_flip] at ht
    exact .inl ⟨!t,ht⟩
  · rw [orientedOver_flip] at ht
    exact .inr (.inl ⟨!t,ht⟩)
  · exact .inr (.inr (.inl fun n hn => (ha n hn).unflip))
  · exact .inr (.inr (.inr fun n hn => (ha n hn).unflip))

theorem mixedPair_of_directions [CharZero k] (h : MovingFactor H)
    (h' : MovingFactor (flipOver H)) : ∃ U V, MixedPair H U V := by
  obtain ⟨U,iu,mu,hu,nu⟩ := h
  change MovingFactor (flip H) at h'
  obtain ⟨P,ip,mp,hp,np⟩ := h'
  rw [flip_Yderiv] at hp
  rw [flip_Xderiv] at np
  refine ⟨U, flip P, hu, ?_, nu, ?_, iu, flip_irreducible ip, ?_, ?_⟩
  · simpa only [Separated.flip_flip] using map_dvd Separated.flip hp
  · exact fun hd => np (by simpa only [Separated.flip_flip] using map_dvd Separated.flip hd)
  · obtain ⟨h0,h1⟩ := (mixed_iff U).mp mu
    intro i
    fin_cases i <;> assumption
  · obtain ⟨h0,h1⟩ := (mixed_iff _).mp mp.flip_mixed
    intro i
    fin_cases i <;> assumption

variable [CharZero k] [IsAlgClosed k]

theorem fixedGeometry_of_branches (strict : StrictAbsoluteGT)
    (mixed : ∀ F U V : MvPolynomial (Fin 2) k,
      ¬ SpecialOver F → IndecompOver F → MixedPair F U V →
      (∃ i, ¬ PureTop F i) → FixedGeometry F)
    (shape : ∀ F : MvPolynomial (Fin 2) k,
      ¬ SpecialOver F → IndecompOver F → RowShape F → FixedGeometry F)
    (large : ∀ F : MvPolynomial (Fin 2) k,
      ¬ SpecialOver F → IndecompOver F → LargeRow F → RowGT F)
    (hn : ¬ SpecialOver H) (hi : IndecompOver H) : FixedGeometry H := by
  have hn' : ¬SpecialOver (flipOver H) := fun hh =>
    hn (by simpa only [flipOver_flipOver] using hh.flip)
  rcases directions hn hi with ⟨ha,hb⟩ | (hs|hs) | (hl|hl)
  · obtain ⟨U,V,h⟩ := mixedPair_of_directions ha hb
    by_cases ht : ∀ i, PureTop H i
    · exact .of_pureTop strict hn ht h
    exact mixed H U V hn hi h (not_forall.mp ht)
  · exact shape H hn hi hs
  · exact (shape _ hn' hi.flip hs).unflip
  · exact .inl ⟨false, large H hn hi hl⟩
  · exact .inl ⟨true, large _ hn' hi.flip hl⟩

end ER
