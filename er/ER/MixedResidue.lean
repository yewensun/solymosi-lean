import ER.SlotResidue
import ER.MixedCharge
import ER.CriticalPair

/-!
# Integral mixed slots

An irreducible relation depending on both coordinates cannot vanish at
a pair with exactly one transcendental coordinate. A critical pair with
two transcendental coordinates admits a relation whose partials are both
units, and neither of the exclusive factors of the partials can vanish.
These facts bound the charge of a transition and of an unmarked critical slot.
-/

namespace ER.Program

open MvPolynomial IsLocalRing ER.SlotResidue ER.DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {H U V P : MvPolynomial (Fin 2) k}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {x : Fin 2 → E} {u : Rate}

section Relation

open ER.Separated

variable [CharZero k]

private theorem pair_eq {L : Type} (x : Fin 2 → L) : ![x 0,x 1] = x := by
  funext i
  fin_cases i <;> rfl

private theorem mixed_relation {a b : E} (hi : Irreducible P) (hm : Mixed P)
    (ha : Transcendental k a) (hb : b ∈ Set.range (algebraMap k E)) :
    aeval ![a,b] P ≠ 0 := by
  intro he
  have ht : Transcendental k b :=
    y_transcendental hm (x := a) (fun Q => (generic_point ha hi he Q).mp)
  obtain ⟨c,hc⟩ := hb
  exact ht (hc ▸ isAlgebraic_algebraMap c)

theorem mixed_ne_of_left_mark (hi : Irreducible P) (hd : ∀ i, P.degreeOf i ≠ 0)
    (hc : x 0 ∈ Set.range (algebraMap k E)) (ht : Transcendental k (x 1)) :
    aeval x P ≠ 0 := by
  have hm := (mixed_iff P).mpr ⟨hd 0,hd 1⟩
  have hh := mixed_relation (flip_irreducible hi) hm.flip_mixed ht hc
  rwa [aeval_flip_ext,pair_eq] at hh

theorem mixed_ne_of_right_mark (hi : Irreducible P) (hd : ∀ i, P.degreeOf i ≠ 0)
    (ht : Transcendental k (x 0)) (hc : x 1 ∈ Set.range (algebraMap k E)) :
    aeval x P ≠ 0 := by
  have hm := (mixed_iff P).mpr ⟨hd 0,hd 1⟩
  have hh := mixed_relation hi hm ht hc
  rwa [pair_eq] at hh

end Relation

variable [Algebra k O] [IsScalarTower k O E]

theorem FullRate.slopes_of_marks (hf : FullRate O H x u) (hx : ∀ i, x i ∈ O)
    (hc : ∀ i, rho hx i ∈ Set.range (algebraMap k (ResidueField O))) :
    1 ≤ u.α ∧ 1 ≤ u.β :=
  ⟨one_le_of_mem_range hx hf.hi hf.mx (hc 0),one_le_of_mem_range hx hf.hi hf.my (hc 1)⟩

/-- In any direction where the relevant mixed factor is a unit,
the corresponding term of the charge dominates the slope. -/
theorem slope_le_term (hx : ∀ i, x i ∈ O) (hp : aeval (rho hx) P ≠ 0)
    (j : Fin 2) (α : ℤ) : α ≤ α + w O (aeval x P) - w O (aeval x (pderiv j P)) := by
  have hn : aeval x P ≠ 0 := by
    rw [aeval_rho] at hp
    exact ne_zero_of_red _ hp
  have hw := (aeval_rho_ne_zero_iff hx hn).mp hp
  have hv := (w_nonpos_iff O _).mpr (aeval_mem hx (pderiv j P))
  omega

variable [CharZero k]

theorem MixedPair.one_le_of_left_mark (h : MixedPair H U V) (hf : FullRate O H x u)
    (hx : ∀ i, x i ∈ O) (hc : rho hx 0 ∈ Set.range (algebraMap k (ResidueField O)))
    (ht : Transcendental k (rho hx 1)) : 1 ≤ slotCharge O U V x u := by
  have hu := mixed_ne_of_left_mark h.iu h.du hc ht
  have hm := one_le_of_mem_range hx hf.hi hf.mx hc
  exact (hm.trans (slope_le_term hx hu 0 u.α)).trans
    (le_add_of_nonneg_right (h.slotCharge_right_nonneg hf))

theorem MixedPair.one_le_of_right_mark (h : MixedPair H U V) (hf : FullRate O H x u)
    (hx : ∀ i, x i ∈ O) (ht : Transcendental k (rho hx 0))
    (hc : rho hx 1 ∈ Set.range (algebraMap k (ResidueField O))) :
    1 ≤ slotCharge O U V x u := by
  have hv := mixed_ne_of_right_mark h.iv h.dv ht hc
  have hm := one_le_of_mem_range hx hf.hi hf.my hc
  exact (hm.trans (slope_le_term hx hv 1 u.β)).trans
    (le_add_of_nonneg_left (h.slotCharge_left_nonneg hf))

theorem FullRate.slopes_of_critical (hf : FullRate O H x u) (hx : ∀ i, x i ∈ O)
    (ht : ∀ i, Transcendental k (rho hx i))
    (crit : ∀ i, aeval (rho hx) (pderiv i H) = 0) : 1 ≤ u.α ∧ 1 ≤ u.β := by
  have hn : pderiv 0 H ≠ 0 := by
    intro h
    exact hf.nx (by rw [h,map_zero])
  obtain ⟨P,hp,hd⟩ := CriticalPair.exists_regular_equation ht hn (crit 0)
  exact ⟨one_le_of_partial hx hf.hi hf.mx P hp (hd 0),
    one_le_of_partial hx hf.hi hf.my P hp (hd 1)⟩

theorem MixedPair.two_le_of_critical (h : MixedPair H U V) (hf : FullRate O H x u)
    (hx : ∀ i, x i ∈ O) (ht : ∀ i, Transcendental k (rho hx i))
    (crit : ∀ i, aeval (rho hx) (pderiv i H) = 0) : 2 ≤ slotCharge O U V x u := by
  have hu := CriticalPair.irreducible_ne_zero ht h.iu h.nx (crit 0)
  have hv := CriticalPair.irreducible_ne_zero ht h.iv h.ny (crit 1)
  obtain ⟨ha,hb⟩ := hf.slopes_of_critical hx ht crit
  exact add_le_add (ha.trans (slope_le_term hx hu 0 u.α)) (hb.trans (slope_le_term hx hv 1 u.β))

/-- On any constant level through two transcendental residues, a reduced
equation of the component through the pair has two nonzero partials. -/
theorem FullRate.slopes_of_constant (hf : FullRate O H x u) (hx : ∀ i, x i ∈ O)
    (ht : ∀ i, Transcendental k (rho hx i))
    (hc : aeval (rho hx) H ∈ Set.range (algebraMap k (ResidueField O))) :
    1 ≤ u.α ∧ 1 ≤ u.β := by
  obtain ⟨c,hc⟩ := hc
  have hn : H - C c ≠ 0 := by
    intro e
    exact hf.nx (by rw [sub_eq_zero.mp e,pderiv_C,map_zero])
  have hv : aeval (rho hx) (H - C c) = 0 := by rw [map_sub,aeval_C,hc,sub_self]
  obtain ⟨P,hp,hd⟩ := CriticalPair.exists_regular_equation ht hn hv
  exact ⟨one_le_of_partial hx hf.hi hf.mx P hp (hd 0),
    one_le_of_partial hx hf.hi hf.my P hp (hd 1)⟩

/-- Exclusive factors are units even when the constant level is critical. -/
theorem MixedPair.two_le_of_constant (h : MixedPair H U V) (hf : FullRate O H x u)
    (hx : ∀ i, x i ∈ O) (ht : ∀ i, Transcendental k (rho hx i))
    (hc : aeval (rho hx) H ∈ Set.range (algebraMap k (ResidueField O))) :
    2 ≤ slotCharge O U V x u := by
  have hu := CriticalPair.exclusive_ne_zero_of_constant ht hc h.iu (.inr ⟨h.hx,h.nx⟩)
  have hv := CriticalPair.exclusive_ne_zero_of_constant ht hc h.iv (.inl ⟨h.hy,h.ny⟩)
  obtain ⟨ha,hb⟩ := hf.slopes_of_constant hx ht hc
  exact add_le_add (ha.trans (slope_le_term hx hu 0 u.α)) (hb.trans (slope_le_term hx hv 1 u.β))

end ER.Program
