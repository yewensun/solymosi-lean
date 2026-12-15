import ER.SeparatedProfile

/-!
# Splitting the total multiplicity count for a row collision

For every critical point of P, each point of the corresponding Q-fiber
contributes the product of its multiplicity with the derivative multiplicity
on the P-side. This contribution splits into a symmetric deficit and the
oriented ramification loss.
-/

namespace ER.Separated

open Polynomial Finset

variable {L : Type} [Field L]

/-- Sum a local cost over all pairs in the marked fibers. -/
noncomputable def collisionSum (P Q : L[X]) (cost : ℕ → ℕ → ℕ) : ℕ :=
  ∑ a ∈ criticalPoints P, ∑ b ∈ fiber Q (P.eval a),
    cost (rootMultiplicity a (P - C (P.eval a))) (rootMultiplicity b (Q - C (P.eval a)))

def deficit (e f : ℕ) : ℕ := e * f + Nat.gcd e f - e - f

/-- The natural-number subtractions are exact for positive multiplicities. -/
theorem deficit_add_loss {e f : ℕ} (he : 0 < e) (hf : 0 < f) :
    deficit e f + ER.Ramification.loss e f = (e - 1) * f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hmul := Nat.le_mul_of_pos_right n hf
  have hg := Nat.gcd_pos_of_pos_left f he
  have hle := Nat.gcd_le_left f he
  rw [deficit, ER.Ramification.loss, Nat.succ_mul, Nat.succ_sub_one]
  omega

variable [CharZero L] [IsAlgClosed L] {P Q : L[X]}

/-- The count also holds when the two polynomial degrees differ. -/
theorem deficit_identity_general (hp : P.natDegree ≠ 0) (hq : Q.natDegree ≠ 0) :
    collisionSum P Q deficit + collisionSum P Q ER.Ramification.loss =
      Q.natDegree * (P.natDegree - 1) := by
  rw [collisionSum, collisionSum, ← sum_add_distrib]
  calc
    _ = ∑ a ∈ criticalPoints P, P.derivative.rootMultiplicity a * Q.natDegree := by
      apply sum_congr rfl
      intro a _
      have ha : a ∈ fiber P (P.eval a) := (mem_fiber hp).mpr rfl
      have he := ramification_at hp ha
      have hsum : ∑ b ∈ fiber Q (P.eval a), rootMultiplicity b (Q - C (P.eval a)) =
          Q.natDegree := (sum_multiplicities (Q - C (P.eval a))).trans natDegree_sub_C
      rw [← sum_add_distrib, ← hsum, mul_sum]
      apply sum_congr rfl
      intro b hb
      have hf := profile_positive hq (P.eval a) _ (mem_profile.mpr ⟨b,hb,rfl⟩)
      rw [deficit_add_loss (by omega) hf, ← he, Nat.add_sub_cancel]
    _ = Q.natDegree * (P.natDegree - 1) := by
      rw [← sum_mul, criticalPoints, sum_multiplicities, natDegree_derivative, mul_comm]

theorem deficit_identity (hp : P.natDegree ≠ 0) (hq : Q.natDegree = P.natDegree) :
    collisionSum P Q deficit + collisionSum P Q ER.Ramification.loss =
      P.natDegree * (P.natDegree - 1) := by
  rw [deficit_identity_general hp (hq.trans_ne hp), hq]

end ER.Separated
