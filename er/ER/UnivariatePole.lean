import ER.NoConstantSlices
import ER.CutDerivative
import ER.SlotResidue

/-!
# A pole in one coordinate and a bounded opposite coordinate

A nonconstant univariate polynomial with integral coefficients and unit
leading term preserves a pole. For a bivariate polynomial a bounded value
can then occur only at a zero of the leading coefficient in the residue
field. With algebraically closed constants this forces a constant residue.
-/

namespace ER

open Polynomial DiscreteOrder SlotResidue

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

theorem pole_eval₂_of_leading_unit {A : Type} [CommRing A] (f : A →+* E)
    (hf : ∀ a, f a ∈ O) {P : A[X]} (hP : 0 < P.natDegree)
    (hn : f P.leadingCoeff ≠ 0) (hu : w O (f P.leadingCoeff) = 0)
    {z : E} (hz : 0 < w O z) :
    0 < w O (P.eval₂ f z) := by
  have hne : z ≠ 0 := fun h => (w_pos_iff O z).mp hz (h ▸ O.zero_mem)
  let g := fun i => f (P.coeff i) * z ^ i
  have hn' : g P.natDegree ≠ 0 := by
    unfold g
    rw [coeff_natDegree]
    exact mul_ne_zero hn (pow_ne_zero _ hne)
  have hw : w O (g P.natDegree) = (P.natDegree : ℤ) * w O z := by
    unfold g
    rw [coeff_natDegree, w_mul O hn (pow_ne_zero _ hne), hu, zero_add, w_pow]
  have hp : 0 < w O (g P.natDegree) := by
    rw [hw]
    exact mul_pos (by exact_mod_cast hP) hz
  have hmax (i : ℕ) (hi : i ∈ Finset.range (P.natDegree + 1)) (hne' : i ≠ P.natDegree) :
      w O (g i) < w O (g P.natDegree) := by
    have hi' : i < P.natDegree := lt_of_le_of_ne
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne'
    by_cases h : f (P.coeff i) = 0
    · simpa [g, h] using hp
    have hb := (w_nonpos_iff O _).mpr (hf (P.coeff i))
    rw [hw, show g i = f (P.coeff i) * z ^ i from rfl, w_mul O h (pow_ne_zero _ hne), w_pow]
    exact (add_le_of_nonpos_left hb).trans_lt (mul_lt_mul_of_pos_right
      (show (i : ℤ) < P.natDegree by exact_mod_cast hi') hz)
  rw [eval₂_eq_sum_range]
  exact hp.trans_eq (dominant_term O (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn' hmax).2.symm

variable {H : MvPolynomial (Fin 2) k} {i j : Fin 2} {x : Fin 2 → E}

theorem pole_of_slice (hn : NoConstantSlices H) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hxi : 0 < w O (x i)) (c : k) :
    0 < w O (MvPolynomial.aeval (Function.update x j (algebraMap k E c)) H) := by
  have hd : 0 < (NoConstantSlices.slice H j c).natDegree := by
    by_contra! hd
    obtain ⟨d, he⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    refine hn j c ⟨d, ?_⟩
    intro y hy
    rw [← NoConstantSlices.aeval_slice (x := y) H hij.symm (c := c) hy, ← he, aeval_C]
    rfl
  have hp : NoConstantSlices.slice H j c ≠ 0 := by
    intro he
    simp [he] at hd
  rw [← NoConstantSlices.aeval_slice H hij.symm (c := c) (Function.update_self _ _ _),
    Function.update_of_ne hij]
  exact pole_eval₂_of_leading_unit (algebraMap k E) hk hd
    ((map_ne_zero_iff _ (algebraMap k E).injective).mpr (leadingCoeff_ne_zero.mpr hp))
    (w_const O hk _) hxi

namespace UnivariatePole

noncomputable def row (i : Fin 2) : MvPolynomial (Fin 2) k →ₐ[k] k[X][X] :=
  MvPolynomial.aeval (fun l => if l = i then X else C X)

theorem eval_row (hij : i ≠ j) (H : MvPolynomial (Fin 2) k) (x : Fin 2 → E) :
    (row i H).eval₂ (aeval (x j)).toRingHom (x i) = MvPolynomial.aeval x H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have hc : row i (MvPolynomial.C a) = C (C a) := by
      rw [row, MvPolynomial.aeval_C]
      rfl
    rw [hc, eval₂_C, MvPolynomial.aeval_C]
    exact aeval_C _ _
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, hp, map_mul, MvPolynomial.aeval_X]
    congr 1
    by_cases hl : l = i
    · simp [row, hl]
    · have hl' : l = j := by omega
      simp [row, hl', hij.symm]

theorem row_pderiv (i : Fin 2) (H : MvPolynomial (Fin 2) k) :
    row i (MvPolynomial.pderiv i H) = derivative (row i H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have hc : row i (MvPolynomial.C a) = C (C a) := by
      rw [row, MvPolynomial.aeval_C]
      rfl
    rw [hc, derivative_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    have hx : row i (MvPolynomial.X l : MvPolynomial (Fin 2) k) =
        if l = i then X else C X := by
      rw [row, MvPolynomial.aeval_X]
    by_cases hl : l = i
    · subst l
      simp [MvPolynomial.pderiv_X, hp, derivative_mul, hx, mul_comm]
    · simp [MvPolynomial.pderiv_X, hp, derivative_mul, hx, hl, mul_comm]

theorem degree_pos [CharZero k] (hij : i ≠ j) (hH : H.degreeOf i ≠ 0) :
    0 < (row i H).natDegree := by
  by_contra! hd
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
  have he : row i (MvPolynomial.pderiv i H) = 0 := by
    rw [row_pderiv, ← ha, derivative_C]
  apply pderiv_ne_zero_of_degreeOf hH
  apply MvPolynomial.funext
  intro y
  have eq := eval_row hij (MvPolynomial.pderiv i H) y
  rw [he, eval₂_zero, MvPolynomial.aeval_eq_eval] at eq
  rw [← eq, map_zero]

theorem pole_of_transcendental [CharZero k]
    (hH : H.degreeOf i ≠ 0) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hxi : 0 < w O (x i)) (hxj : x j ∈ O)
    (ht : let := constants hk; Transcendental k (red hxj)) :
    0 < w O (MvPolynomial.aeval x H) := by
  let := constants hk
  let : IsScalarTower k O E := tower hk
  have hd := degree_pos hij hH
  have hp : row i H ≠ 0 := by
    intro he
    simp [he] at hd
  have hn : aeval (red hxj) (row i H).leadingCoeff ≠ 0 :=
    fun h => (leadingCoeff_ne_zero.mpr hp) (transcendental_iff.mp ht _ h)
  have hn' : aeval (x j) (row i H).leadingCoeff ≠ 0 := by
    rw [poly_red hxj (row i H).leadingCoeff] at hn
    exact ne_zero_of_red (poly_mem hxj (row i H).leadingCoeff) hn
  rw [← eval_row hij]
  have hw := (poly_red_ne_zero_iff (k := k) hxj hn').mp hn
  exact pole_eval₂_of_leading_unit (aeval (R := k) (x j)).toRingHom
    (poly_mem (k := k) hxj) hd hn' hw hxi

end UnivariatePole

theorem constant_residue_of_bounded [CharZero k] [IsAlgClosed k]
    (hH : H.degreeOf i ≠ 0) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hxi : 0 < w O (x i)) (hxj : x j ∈ O)
    (hb : w O (MvPolynomial.aeval x H) ≤ 0) :
    ∃ c : k, w O (algebraMap k E c - x j) < 0 ∨ algebraMap k E c = x j := by
  let := constants hk
  have ha : IsAlgebraic k (red hxj) := by
    by_contra ht
    exact (not_lt.mpr hb) (UnivariatePole.pole_of_transcendental hH hk hij hxi hxj ht)
  obtain ⟨c, hc⟩ := Separated.algebraic_iff_constant.mp ha
  refine ⟨c, ?_⟩
  by_cases he : algebraMap k E c = x j
  · exact Or.inr he
  left
  rw [← red_eq_zero_iff (sub_mem (hk c) hxj) (sub_ne_zero.mpr he)]
  change IsLocalRing.residue O (algebraMap k O c - (⟨x j, hxj⟩ : O)) = 0
  rw [map_sub, sub_eq_zero]
  exact hc

end ER
