import ER.SeparatedDeficit

/-!
# Ramification loss above moving critical values

Outside the prescribed set the polynomials have no common critical value.
Consequently every point of the second fiber is simple, and each contributes
the full derivative multiplicity of the chosen first point.
-/

namespace ER.Separated

open Polynomial Finset
open scoped Classical

variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
  {P Q : L[X]} {S : Set L}

theorem moving_loss (hp : P.natDegree ≠ 0) (hq : Q.natDegree = P.natDegree)
    (hs : ∀ a b : L, P.derivative.eval a = 0 → Q.derivative.eval b = 0 →
      P.eval a = Q.eval b → P.eval a ∈ S) :
    (∑ a ∈ criticalPoints P with P.eval a ∉ S, ∑ b ∈ fiber Q (P.eval a),
      ER.Ramification.loss ((P - C (P.eval a)).rootMultiplicity a)
        ((Q - C (P.eval a)).rootMultiplicity b)) = P.natDegree * movingRam P S := by
  rw [movingRam, mul_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha,hv⟩ := mem_filter.mp ha
  have hcrit := (mem_criticalPoints hp).mp ha
  have he := ramification_at hp ((mem_fiber hp).mpr (rfl : P.eval a = P.eval a))
  have hq' : Q.natDegree ≠ 0 := hq.trans_ne hp
  have hsum : ∑ b ∈ fiber Q (P.eval a), (Q - C (P.eval a)).rootMultiplicity b =
      P.natDegree := (sum_multiplicities (Q - C (P.eval a))).trans (natDegree_sub_C.trans hq)
  rw [← hsum, sum_mul]
  apply sum_congr rfl
  intro b hb
  have hn : ¬ Q.derivative.IsRoot b :=
    fun hz => hv (hs a b hcrit hz ((mem_fiber hq').mp hb).symm)
  have hf := ramification_at hq' hb
  rw [rootMultiplicity_eq_zero hn, zero_add] at hf
  rw [← hf, ← he, ER.Ramification.loss, Nat.gcd_one_right, Nat.add_sub_cancel, one_mul]

end ER.Separated
