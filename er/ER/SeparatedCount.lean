import ER.SeparatedReduction

/-!
# A one-sided collision bound suffices

The derivative count and primitivity of the fixed fibers already force
the lower bound in the numerical classification. For a single fixed
value and moving contribution one, its two multiplicities are coprime.
With at least two fixed values the ordinary defect bounds suffice.
-/

namespace ER.Ramification

/-- The lower count follows from the derivative constraint and the
exclusion of a common divisor of all multiplicities on any one fiber. -/
theorem lower_of_primitive {d r : ℕ} {ps : List (List ℕ)}
    (hm : 1 ≤ r) (hp : ∀ p ∈ ps, Profile d p)
    (hk : ∀ p ∈ ps, ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ p, k ∣ a)
    (hd : r + fixed d ps = d - 1) : 2 * d ≤ d * r + defects ps + 2 := by
  by_cases hr : 2 ≤ r
  · have h := Nat.mul_le_mul_left d hr
    omega
  have h1 : r = 1 := by omega
  subst r
  rw [Nat.mul_one]
  cases ps with
  | nil =>
    change 1 + 0 = d - 1 at hd
    omega
  | cons p ps =>
    have hp' := hp p (by simp)
    cases ps with
    | nil =>
      change 1 + ((d - p.length) + 0) = d - 1 at hd
      by_cases hsmall : d ≤ 2
      · omega
      have hlen : p.length = 2 := by omega
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hlen
      have hg : Nat.gcd a b ≤ 1 := by
        by_contra! h
        apply hk [a,b] (by simp) (Nat.gcd a b) h
        intro n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact Nat.gcd_dvd_left _ _
        · exact Nat.gcd_dvd_right _ _
      have hsum : a + b = d := by simpa using hp'.total
      change 2 * d ≤ d + (delta [a,b] + 0) + 2
      have he : delta [a,b] = (a - Nat.gcd a b) + (b - Nat.gcd a b) := by
        simp [delta,loss,Nat.gcd_comm b a]
      rw [he]
      omega
    | cons q ps =>
      have hlo := hp'.delta_lower
      have hlo' := (hp q (by simp)).delta_lower
      change 1 + ((d - p.length) + ((d - q.length) + fixed d ps)) = d - 1 at hd
      change 2 * d ≤ d + (delta p + (delta q + defects ps)) + 2
      omega

end ER.Ramification

namespace ER.Separated

open Polynomial

/-- The numerical alternatives require only the upper bound on the
collision count, in addition to primitivity and a moving critical value. -/
theorem classify_upper {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    {f : L[X]} {S : Set L} {y : L}
    (hf : f.natDegree ≠ 0) (hy : f.derivative.eval y = 0) (hv : f.eval y ∉ S)
    (hk : ∀ v ∈ fixedValues f S, ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ profile f v, k ∣ a)
    (hu : f.natDegree * movingRam f S + ER.Ramification.defects (profiles f S) ≤
      2 * f.natDegree) :
    ER.Ramification.Alternatives f.natDegree (movingRam f S) (profiles f S) := by
  have hm := moving_positive hf hy hv
  have hd := profiles_derivative hf S
  have hp : ∀ p ∈ profiles f S, ER.Ramification.Profile f.natDegree p := by
    intro p h
    obtain ⟨v,hw,rfl⟩ := mem_profiles.mp h
    exact valid_profile hf hw (hk v hw)
  have hprim : ∀ p ∈ profiles f S, ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ p, k ∣ a := by
    intro p h
    obtain ⟨v,hw,rfl⟩ := mem_profiles.mp h
    exact hk v hw
  exact ER.Ramification.classify ⟨by omega, hm, hp, hd,
    ER.Ramification.lower_of_primitive hm hp hprim hd, hu⟩

end ER.Separated
