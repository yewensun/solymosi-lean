import ER.SeparatedProfile

/-!
# A two-point fiber of a polynomial

Distinct multiplicities distinguish the roots canonically. In characteristic
zero, away from this fiber the derivative can vanish only at the weighted
average whose weights are the multiplicities of the opposite roots. The
identity without division holds in every characteristic.
-/

namespace ER.Separated

open Polynomial
open scoped Classical

variable {L : Type} [Field L] {H : L[X]} {v y α β : L} {a b : ℕ}

/-- The two entries determine the factorization, and each multiplicity
singles out exactly one root. -/
theorem two_profile_roots [IsAlgClosed L] (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hp : profile H v = [a,b]) (hd : H.natDegree ≠ 0) :
    ∃ α β : L, α ≠ β ∧ H - C v = C H.leadingCoeff * (X - C α)^a * (X - C β)^b ∧
      (H - C v).rootMultiplicity α = a ∧ (H - C v).rootMultiplicity β = b ∧
      (∀ z, (H - C v).rootMultiplicity z = a → z = α) ∧
      (∀ z, (H - C v).rootMultiplicity z = b → z = β) := by
  unfold profile at hp
  obtain ⟨α,l,hlist,hα,hl⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨β,t,ht,hβ,ht'⟩ := List.map_eq_cons_iff.mp hl
  rw [ht, List.map_eq_nil_iff.mp ht'] at hlist
  have hne : α ≠ β := by
    intro he
    exact hab (hα.symm.trans ((congrArg (fun z => (H-C v).rootMultiplicity z) he).trans hβ))
  have hf : (H - C v).roots.toFinset = {α, β} := by
    change fiber H v = _
    ext z
    rw [← Finset.mem_toList, hlist]
    simp
  have hsplit (z : L) (hz : 0 < (H - C v).rootMultiplicity z) : z = α ∨ z = β := by
    have hm : z ∈ (H - C v).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (sub_C_nonzero hd v)]
      exact (rootMultiplicity_pos (sub_C_nonzero hd v)).mp hz
    simpa only [hf, Finset.mem_insert, Finset.mem_singleton] using hm
  refine ⟨α,β,hne,?_,hα,hβ,?_,?_⟩
  · have hc : (H - C v).leadingCoeff = H.leadingCoeff := by
      rw [← coeff_natDegree, natDegree_sub_C, coeff_sub, coeff_C_of_ne_zero hd,
        sub_zero, coeff_natDegree]
    refine (IsAlgClosed.splits (H - C v)).eq_prod_roots.trans ?_
    rw [hc, prod_multiset_root_eq_finset_root, hf, Finset.prod_pair hne, hα, hβ, mul_assoc]
  · intro z hz
    rcases hsplit z (hz.symm ▸ ha) with h | rfl
    · exact h
    · exact (hab (hz.symm.trans hβ)).elim
  · intro z hz
    rcases hsplit z (hz.symm ▸ hb) with rfl | h
    · exact (hab (hα.symm.trans hz)).elim
    · exact h

/-- Clear the two linear denominators in the logarithmic derivative. -/
theorem two_root_relation (ha : 0 < a) (hb : 0 < b)
    (he : H - C v = C H.leadingCoeff * (X - C α)^a * (X - C β)^b)
    (hy : H.derivative.eval y = 0) (hv : H.eval y ≠ v) :
    ((a : L) + (b : L)) * y = (a : L) * β + (b : L) * α := by
  have hid : (X - C α) * (X - C β) * derivative (H - C v) =
      (C (a : L) * (X - C β) + C (b : L) * (X - C α)) * (H - C v) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [he, derivative_mul, derivative_C_mul, derivative_pow_succ, derivative_pow_succ,
      derivative_X_sub_C, derivative_X_sub_C, pow_succ, pow_succ, Nat.cast_succ,
      Nat.cast_succ]
    ring
  have h := congrArg (Polynomial.eval y) hid
  simp only [derivative_sub, derivative_C, sub_zero, eval_mul, eval_add,
    eval_sub, eval_X, eval_C, hy, mul_zero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr hv)
  linear_combination hz

/-- The marked critical point outside the two-point fiber satisfies a
linear equation determined by the roots and their multiplicities. -/
theorem two_roots [IsAlgClosed L] (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hp : profile H v = [a,b]) (hd : H.natDegree ≠ 0)
    (hy : H.derivative.eval y = 0) (hv : H.eval y ≠ v) :
    ∃ α β : L, α ≠ β ∧ H - C v = C H.leadingCoeff * (X - C α)^a * (X - C β)^b ∧
      ((a : L) + (b : L)) * y = (a : L) * β + (b : L) * α ∧
      (H - C v).rootMultiplicity α = a ∧ (H - C v).rootMultiplicity β = b ∧
      (∀ z, (H - C v).rootMultiplicity z = a → z = α) ∧
      (∀ z, (H - C v).rootMultiplicity z = b → z = β) := by
  obtain ⟨α,β,hne,he,hm⟩ := two_profile_roots ha hb hab hp hd
  exact ⟨α,β,hne,he,two_root_relation ha hb he hy hv,hm⟩

end ER.Separated
