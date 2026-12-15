import ER.LogSlope
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Reduction of a slot at a discrete valuation

Given an inclusion of the constant field in a valuation subring,
use the induced algebra structure on its residue field. Polynomial
evaluations commute with reduction, and a unit partial at a zero of
the reduced polynomial gives a positive logarithmic slope.
-/

noncomputable section

namespace ER.SlotResidue

open MvPolynomial IsLocalRing ER.DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} {a b : E}
variable {ι κ : Type} {x : ι → E} {y : κ → E}

/-- Use this as a local instance to obtain both k-algebra structures
on the valuation ring and on its residue field. -/
@[instance_reducible] def constants (hk : ∀ c : k, algebraMap k E c ∈ O) : Algebra k O :=
  ((algebraMap k E).codRestrict O hk).toAlgebra

theorem tower (hk : ∀ c : k, algebraMap k E c ∈ O) :
    letI := constants hk
    IsScalarTower k O E := by
  let _ := constants hk
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The residue class of an element of the ambient field integral at O. -/
def red (ha : a ∈ O) : ResidueField O := residue O ⟨a,ha⟩

/-- Reduce an integral tuple coordinatewise. -/
def rho (hx : ∀ i, x i ∈ O) : ι → ResidueField O := fun i => red (hx i)

theorem red_eq (ha : a ∈ O) (hb : b ∈ O) (e : a = b) : red ha = red hb := by
  subst b
  rfl

theorem red_ne_zero_iff_val (ha : a ∈ O) :
    red ha ≠ 0 ↔ O.valuation a = 1 :=
  (residue_ne_zero_iff_isUnit (⟨a,ha⟩ : O)).trans (O.valuation_eq_one_iff _)

theorem red_eq_zero_iff [IsDiscreteValuationRing O] (ha : a ∈ O) (hn : a ≠ 0) :
    red ha = 0 ↔ w O a < 0 := by
  rw [w_lt_zero_iff O hn]
  exact (residue_eq_zero_iff (⟨a,ha⟩ : O)).trans ValuationSubring.coe_mem_nonunits_iff.symm

theorem red_ne_zero_iff [IsDiscreteValuationRing O] (ha : a ∈ O) (hn : a ≠ 0) :
    red ha ≠ 0 ↔ w O a = 0 :=
  (red_ne_zero_iff_val ha).trans (w_eq_zero_iff O hn).symm

theorem ne_zero_of_red (ha : a ∈ O) (hn : red ha ≠ 0) : a ≠ 0 := by
  intro h
  have hv := (red_ne_zero_iff_val ha).mp hn
  simp [h] at hv

section Algebra

variable [Algebra k O] [IsScalarTower k O E]

theorem aeval_mem (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  let u : ι → O := fun i => ⟨x i,hx i⟩
  have he : aeval x P = (aeval u P : O) := aeval_algebraMap_apply E u P
  rw [he]
  exact (aeval u P).property

theorem aeval_rho (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval (rho hx) P = red (aeval_mem hx P) := by
  let u : ι → O := fun i => ⟨x i,hx i⟩
  have he : aeval x P = (aeval u P : O) := aeval_algebraMap_apply E u P
  apply (aeval_algebraMap_apply (ResidueField O) u P).trans
  apply congrArg (residue O)
  exact Subtype.ext he.symm

theorem aeval_rho_eq (hx : ∀ i, x i ∈ O) (hy : ∀ i, y i ∈ O)
    {P : MvPolynomial ι k} {Q : MvPolynomial κ k} (he : aeval x P = aeval y Q) :
    aeval (rho hx) P = aeval (rho hy) Q := by
  rw [aeval_rho,aeval_rho]
  exact red_eq _ _ he

theorem poly_mem (ha : a ∈ O) (P : Polynomial k) :
    Polynomial.aeval a P ∈ O := by
  let u : O := ⟨a,ha⟩
  have he : Polynomial.aeval a P = (Polynomial.aeval u P : O) :=
    Polynomial.aeval_algebraMap_apply E u P
  rw [he]
  exact (Polynomial.aeval u P).property

theorem poly_red (ha : a ∈ O) (P : Polynomial k) :
    Polynomial.aeval (red ha) P = red (poly_mem ha P) := by
  let u : O := ⟨a,ha⟩
  have he : Polynomial.aeval a P = (Polynomial.aeval u P : O) :=
    Polynomial.aeval_algebraMap_apply E u P
  apply (Polynomial.aeval_algebraMap_apply (ResidueField O) u P).trans
  apply congrArg (residue O)
  exact Subtype.ext he.symm

variable [IsDiscreteValuationRing O]

theorem aeval_rho_eq_zero_iff (hx : ∀ i, x i ∈ O) {P : MvPolynomial ι k}
    (hn : aeval x P ≠ 0) : aeval (rho hx) P = 0 ↔ w O (aeval x P) < 0 := by
  rw [aeval_rho,red_eq_zero_iff _ hn]

theorem aeval_rho_ne_zero_iff (hx : ∀ i, x i ∈ O) {P : MvPolynomial ι k}
    (hn : aeval x P ≠ 0) : aeval (rho hx) P ≠ 0 ↔ w O (aeval x P) = 0 := by
  rw [aeval_rho,red_ne_zero_iff _ hn]

theorem poly_red_ne_zero_iff (ha : a ∈ O) {P : Polynomial k}
    (hn : Polynomial.aeval a P ≠ 0) :
    Polynomial.aeval (red ha) P ≠ 0 ↔ w O (Polynomial.aeval a P) = 0 := by
  rw [poly_red, red_ne_zero_iff _ hn]


/-- A nonzero vanishing polynomial has strictly lower weight than its
unit partial, giving a positive lower bound for this direction. -/
theorem one_le_of_partial {z : Fin 2 → E} {j : Fin 2} {α : ℤ}
    (hz : ∀ i, z i ∈ O) (hi : AlgebraicIndependent k z)
    (hs : ER.Slope.Maximal (k := k) O z j α)
    (P : MvPolynomial (Fin 2) k) (h0 : aeval (rho hz) P = 0)
    (hd : aeval (rho hz) (pderiv j P) ≠ 0) : 1 ≤ α := by
  have hd' : pderiv j P ≠ 0 := by
    intro e
    exact hd (by rw [e,map_zero])
  have hP : P ≠ 0 := by
    intro e
    exact hd' (by rw [e,map_zero])
  have hn : aeval z P ≠ 0 := mt (algebraicIndependent_iff.mp hi P) hP
  have hm : aeval z (pderiv j P) ≠ 0 := mt (algebraicIndependent_iff.mp hi _) hd'
  have hw := (aeval_rho_eq_zero_iff hz hn).mp h0
  have hv := (aeval_rho_ne_zero_iff hz hm).mp hd
  have hh := hs.le P hd'
  rw [w_div O hm hn,hv] at hh
  omega

theorem one_le_of_mem_range {z : Fin 2 → E} {j : Fin 2} {α : ℤ}
    (hz : ∀ i, z i ∈ O) (hi : AlgebraicIndependent k z)
    (hs : ER.Slope.Maximal (k := k) O z j α)
    (hr : rho hz j ∈ Set.range (algebraMap k (ResidueField O))) : 1 ≤ α := by
  obtain ⟨c,hc⟩ := hr
  apply one_le_of_partial hz hi hs (X j - C c)
  · rw [map_sub,aeval_X,aeval_C,hc,sub_self]
  · simp

/-- Trivial weights on all polynomial evaluations preserve
transcendence under reduction. -/
theorem transcendental_red (ha : a ∈ O) (ht : Transcendental k a)
    (hw : ∀ P : Polynomial k, P ≠ 0 → w O (Polynomial.aeval a P) = 0) :
    Transcendental k (red ha) := by
  apply transcendental_iff.mpr
  intro P hp
  by_contra hn
  have hne : Polynomial.aeval a P ≠ 0 := mt (transcendental_iff.mp ht P) hn
  exact (poly_red_ne_zero_iff ha hne).mpr (hw P hn) hp

/-- The same criterion for a whole transcendence set. -/
theorem independent_rho (hx : ∀ i, x i ∈ O) (hi : AlgebraicIndependent k x)
    (hw : ∀ P : MvPolynomial ι k, P ≠ 0 → w O (aeval x P) = 0) :
    AlgebraicIndependent k (rho hx) := by
  apply algebraicIndependent_iff.mpr
  intro P hp
  by_contra hn
  have hne : aeval x P ≠ 0 := mt (algebraicIndependent_iff.mp hi P) hn
  exact (aeval_rho_ne_zero_iff hx hne).mpr (hw P hn) hp

variable {A : Type} [Field A] [Algebra k A] [Algebra A E] [IsScalarTower k A E]

theorem transcendental_red_of_pin (ha : a ∈ O) (ht : Transcendental k a)
    (hA : ∀ c : A, algebraMap A E c ∈ O)
    (hp : a ∈ Set.range (algebraMap A E)) : Transcendental k (red ha) := by
  apply transcendental_red ha ht
  obtain ⟨b,hb⟩ := hp
  intro P _
  rw [← hb,Polynomial.aeval_algebraMap_apply]
  exact w_const O hA _

theorem independent_rho_of_pins (hx : ∀ i, x i ∈ O) (hi : AlgebraicIndependent k x)
    (hA : ∀ c : A, algebraMap A E c ∈ O)
    (hp : ∀ i, x i ∈ Set.range (algebraMap A E)) :
    AlgebraicIndependent k (rho hx) := by
  apply independent_rho hx hi
  choose b hb using hp
  have he : (algebraMap A E) ∘ b = x := funext hb
  intro P _
  rw [← he,aeval_algebraMap_apply]
  exact w_const O hA _

end Algebra

end ER.SlotResidue
