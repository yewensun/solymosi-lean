import ER.SeparatedCopies
import ER.SeparatedDelta
import ER.SeparatedMoving

/-!
# Pairwise ramification count for arbitrary extracted copies

For two independent rows, sum the local loss e-gcd(e,f) over the points
of the two fibers above each critical value of the first row. Moving
critical values give d times the moving ramification and the constant
ones give precisely the double sums of the profiles. The complementary
symmetric cost ef+gcd(e,f)-e-f therefore has a strict upper bound on the
large-ramification branch. No assertion of geometric irreducibility enters.
-/

namespace ER.Separated

open Polynomial Finset ER.Ramification
open scoped Classical

variable {L : Type} [Field L] [CharZero L] {P Q : L[X]} {S : Set L}

theorem fixed_loss (hp : P.natDegree ≠ 0) (hq : Q.natDegree ≠ 0)
    (hm : ∀ v ∈ S, (profile P v).Perm (profile Q v)) :
    (∑ a ∈ criticalPoints P with P.eval a ∈ S, ∑ b ∈ fiber Q (P.eval a),
      loss ((P - C (P.eval a)).rootMultiplicity a)
        ((Q - C (P.eval a)).rootMultiplicity b)) = defects (profiles P S) := by
  have he : {a ∈ criticalPoints P | P.eval a ∈ fixedValues P S} =
      {a ∈ criticalPoints P | P.eval a ∈ S} := by
    ext a
    rw [mem_filter,mem_filter,mem_fixedValues]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,⟨a,h.1,rfl⟩,h.2⟩⟩
  rw [← he, ← sum_fiberwise_eq_sum_filter (criticalPoints P) (fixedValues P S)
    (fun a => P.eval a)]
  simp only [defects, profiles, List.map_map, Function.comp_def, sum_map_toList]
  apply sum_congr rfl
  intro v hv
  rw [← fiber_delta hp hq (hm v (mem_fixedValues.mp hv).2)]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

variable [IsAlgClosed L]

theorem collision_loss (hp : P.natDegree ≠ 0) (hq : Q.natDegree = P.natDegree)
    (hm : ∀ v ∈ S, (profile P v).Perm (profile Q v))
    (hs : ∀ a b : L, P.derivative.eval a = 0 → Q.derivative.eval b = 0 →
      P.eval a = Q.eval b → P.eval a ∈ S) :
    collisionSum P Q loss = P.natDegree * movingRam P S + defects (profiles P S) := by
  rw [collisionSum, ← moving_loss hp hq hs, ← fixed_loss hp (hq.trans_ne hp) hm, add_comm,
    sum_filter_add_sum_filter_not]

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra K L]
  {x z : L} {F : Biv K} {g : L[X]}

omit [CharZero L] in
theorem Extraction.collision_loss (e : Extraction F x) (hi : ER.IndecompOver F)
    (h : AlgebraicIndependent K ![x,z])
    (hg : specializeY F z - C (algebraMap K L e.c) = g ^ e.k) :
    collisionSum e.H g loss = e.ramification := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  have hx : Transcendental K x := h.transcendental 0
  have hz : Transcendental K z := h.transcendental 1
  refine ER.Separated.collision_loss e.nonconstant (e.copy_degree hx hz hg) ?_
    (fun _ _ => e.shared_critical h hg)
  rintro _ ⟨v,rfl⟩
  exact e.profile_copy hi hx hz hg v

omit [CharZero L] in
theorem Extraction.deficit_identity (e : Extraction F x) (hi : ER.IndecompOver F)
    (h : AlgebraicIndependent K ![x,z])
    (hg : specializeY F z - C (algebraMap K L e.c) = g ^ e.k) :
    collisionSum e.H g deficit + e.ramification = e.H.natDegree * (e.H.natDegree - 1) := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  have hx : Transcendental K x := h.transcendental 0
  have hz : Transcendental K z := h.transcendental 1
  rw [← e.collision_loss hi h hg]
  exact ER.Separated.deficit_identity e.nonconstant (e.copy_degree hx hz hg)

omit [CharZero L] in
theorem LargeRow.deficit_lt (hlarge : LargeRow F) (hi : ER.IndecompOver F)
    (h : AlgebraicIndependent K ![x,z]) (e : Extraction F x)
    (hg : specializeY F z - C (algebraMap K L e.c) = g ^ e.k) :
    collisionSum e.H g deficit + 2 * e.H.natDegree < e.H.natDegree * (e.H.natDegree - 1) := by
  have hx : Transcendental K x := h.transcendental 0
  rw [← e.deficit_identity hi h hg]
  exact Nat.add_lt_add_left (hlarge.2 L x hx |>.2 e) _

end ER.Separated
