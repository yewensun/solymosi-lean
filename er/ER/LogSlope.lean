import ER.LogOrder
import ER.SweepFrame

/-!
# Attainment of the maximal directional logarithmic slopes

An integral tuple achieving the maximal Jacobian weight is a
transcendence basis. Each derivative dual to this basis has logarithmic
slope at most one. Expanding an arbitrary derivation in these dual
derivations gives a single upper bound valid for every field element.
This applies to the partial derivations of any algebraically independent
pair, after extending the pair to a transcendence basis.
-/

noncomputable section

namespace ER.Slope

open ER.LogFrame ER.LogOrder ER.FormFrame ER.DiscreteOrder
open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {n : ℕ}

/-- The inequality is required only for polynomials whose indicated
partial is nonzero. The maximum is attained on that same domain. -/
structure Maximal (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (x : Fin 2 → E) (j : Fin 2) (u : ℤ) : Prop where
  attained : ∃ P : MvPolynomial (Fin 2) k, pderiv j P ≠ 0 ∧
    w O (aeval x (pderiv j P) / aeval x P) = u
  le : ∀ P : MvPolynomial (Fin 2) k, pderiv j P ≠ 0 →
    w O (aeval x (pderiv j P) / aeval x P) ≤ u

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {D δ : Fin n → Derivation k E E} {d : ℤ}
variable {u z : Fin n → E} {x : Fin 2 → E} {j : Fin 2}

theorem Maximal.unique {a b : ℤ}
    (ha : Maximal (k := k) O x j a) (hb : Maximal (k := k) O x j b) : a = b := by
  obtain ⟨P,hP,rfl⟩ := ha.attained
  obtain ⟨Q,hQ,rfl⟩ := hb.attained
  exact le_antisymm (hb.le P hP) (ha.le Q hQ)

theorem Maximal.coord {a : ℤ} (h : Maximal (k := k) O x j a) :
    -w O (x j) ≤ a := by
  have ht := h.le (X j) (by simp)
  simpa [one_div] using ht

/-- A rational logarithmic derivative is a difference of two polynomial
logarithmic derivatives. Vanishing terms require separate treatment
since the convention for the weight of zero is zero. -/
theorem Maximal.rational_le {a : ℤ} (h : Maximal (k := k) O x j a)
    (P Q : MvPolynomial (Fin 2) k)
    (hne : aeval x (pderiv j P) / aeval x P - aeval x (pderiv j Q) / aeval x Q ≠ 0) :
    w O (aeval x (pderiv j P) / aeval x P - aeval x (pderiv j Q) / aeval x Q) ≤ a := by
  by_cases hp : pderiv j P = 0
  · have hq : pderiv j Q ≠ 0 := by
      intro hq
      simp [hp,hq] at hne
    simpa [hp] using h.le Q hq
  by_cases hq : pderiv j Q = 0
  · simpa [hq] using h.le P hp
  exact (w_sub_le O hne).trans (max_le (h.le P hp) (h.le Q hq))

private theorem jacobian_update (D : Fin n → Derivation k E E)
    (u : Fin n → E) (i : Fin n) (a : E) :
    jacobian D (Function.update u i a) =
      (jacobian D u).updateCol i (fun h => D h a) := by
  ext h t
  by_cases ht : t = i <;> simp [jacobian, ht]

variable [CharZero k]

/-- Replace column i by the logarithmic differential of a and factor
the result using the derivations dual to the original coordinates. -/
theorem replace_log (hu : IsTranscendenceBasis k u) (hδ : jacobian δ u = 1)
    (D : Fin n → Derivation k E E) (i : Fin n) (a : E) :
    mixedDet D {i} (Function.update u i a) =
      (jacobian D u).det * (δ i a / a) := by
  have he : (Matrix.of fun h t =>
      if t ∈ ({i} : Finset (Fin n))
        then D h (Function.update u i a t) / Function.update u i a t
        else D h (Function.update u i a t)) =
      (jacobian D u).updateCol i (a⁻¹ • fun h => D h a) := by
    ext h t
    by_cases ht : t = i <;> simp [jacobian, ht,div_eq_mul_inv,mul_comm]
  unfold mixedDet
  rw [he,Matrix.det_updateCol_smul,← jacobian_update,← FormFrame.det_mul hu hδ,
    jacobian_update δ,hδ,← Matrix.cramer_apply,Matrix.cramer_one]
  change a⁻¹ * ((jacobian D u).det * δ i a) = _
  rw [div_eq_mul_inv]
  ring

theorem dual_log_le (hd : Maximum O D d) (hu : IsTranscendenceBasis k u)
    (hδ : jacobian δ u = 1) (hi : ∀ i, u i ∈ O)
    (hn : (jacobian D u).det ≠ 0) (hw : w O (jacobian D u).det = d)
    (i : Fin n) (a : E) : w O (δ i a / a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases h : δ i a / a = 0
  · simp [h]
  have hm := hd.mixed_le {i} (Function.update u i a)
    (by simp [ha]) (by
      intro j hj
      have hji : j ≠ i := by simpa using hj
      rw [Function.update_of_ne hji]
      exact hi j)
    (by rw [replace_log hu hδ]; exact mul_ne_zero hn h)
  rw [replace_log hu hδ,w_mul O hn h,hw] at hm
  omega

/-- The upper bound may depend on the derivation, but is independent of
the argument of its logarithmic derivative. -/
theorem bounded_log (hd : Maximum O D d) (hz : IsTranscendenceBasis k z)
    (A : Derivation k E E) : ∃ b : ℤ, ∀ a : E, w O (A a / a) ≤ b := by
  obtain ⟨v,hv,hw⟩ := hd.attained
  let u : Fin n → E := fun i => v i
  have hn : (jacobian D u).det ≠ 0 := hv
  have hu : IsTranscendenceBasis k u := basis_of_det hz hn
  obtain ⟨δ,hδ⟩ := exists_dual hu
  have hbound := dual_log_le hd hu hδ (fun i => (v i).property) hn hw
  let b : ℤ := ∑ i, |w O (A (u i))|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi (i : Fin n) : w O (A (u i)) ≤ b := by
    apply (le_abs_self _).trans
    exact Finset.single_le_sum (f := fun j => |w O (A (u j))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨b+1,?_⟩
  intro a
  have eq : A a / a = ∑ i, A (u i) * (δ i a / a) := by
    rw [chain_rule hu hδ A a,Finset.sum_div]
    simp only [mul_div_assoc]
  by_cases h : A a / a = 0
  · rw [h,w_zero]
    omega
  rw [eq] at h ⊢
  apply w_sum_le O h
  intro i _
  by_cases hh : A (u i) * (δ i a / a) = 0
  · rw [hh,w_zero]
    omega
  rw [w_mul O (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)]
  exact add_le_add (hi i) (hbound i a)

/-- Extend one of the formal partial derivatives on a polynomial ring
in algebraically independent elements to the whole ambient field. -/
theorem extend_pderiv {ι : Type} [Fintype ι] {y : ι → E}
    (hy : AlgebraicIndependent k y) (j : ι) :
    ∃ A : Derivation k E E, ∀ P : MvPolynomial ι k,
      A (aeval y P) = aeval y (pderiv j P) := by
  classical
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset
    (R := k) (s := Set.range y) hy.to_subtype_range
  obtain ⟨A,hA,_⟩ := exists_derivation hb
    (fun t : s => if (t:E) = y j then (1:E) else 0)
  have h (i : ι) : A (y i) = if i = j then 1 else 0 := by
    simpa [hy.injective.eq_iff] using hA ⟨y i,hs (Set.mem_range_self i)⟩
  refine ⟨A,?_⟩
  intro P
  rw [ER.SweepFrame.deriv_aeval]
  simp [h,mul_ite]

/-- Integer boundedness and a nonempty test set give an attained
maximum for either direction of an independent slot. -/
theorem exists_maximal (hd : Maximum O D d) (hz : IsTranscendenceBasis k z)
    (hx : AlgebraicIndependent k x) (j : Fin 2) :
    ∃ a : ℤ, Maximal (k := k) O x j a := by
  obtain ⟨A,hA⟩ := extend_pderiv hx j
  obtain ⟨b,hb⟩ := bounded_log hd hz A
  let S := {a : ℤ | ∃ P : MvPolynomial (Fin 2) k, pderiv j P ≠ 0 ∧
    w O (aeval x (pderiv j P) / aeval x P) = a}
  have hs : S.Nonempty := ⟨_,X j,by simp,rfl⟩
  have hbb : BddAbove S := by
    refine ⟨b,?_⟩
    rintro _ ⟨P,_,rfl⟩
    rw [← hA P]
    exact hb _
  refine ⟨sSup S, Int.csSup_mem hs hbb, ?_⟩
  intro P hP
  exact le_csSup hbb (show w O (aeval x (pderiv j P) / aeval x P) ∈ S from ⟨P,hP,rfl⟩)

end ER.Slope

