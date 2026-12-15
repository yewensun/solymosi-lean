import ER.AbsoluteGT
import ER.SweepFrame

/-!
# A maximal integral differential frame gives a divisorial valuation

Start from a maximal Jacobian, and choose a polynomial with nonunit value.
Passing to successive partial derivatives gives such a polynomial with a
unit partial. Exchanging that coordinate preserves maximality. Maximality
then forces the new coordinate to be a uniformizer, and excludes a second
nonunit coordinate, even after a further exchange.
-/

namespace ER.AbsoluteFrame

open MvPolynomial FormFrame SweepFrame

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
variable {O : ValuationSubring E} {u : Fin n → E}

private theorem val_polynomial (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hu : ∀ i, u i ∈ O) (P : MvPolynomial (Fin n) k) :
    O.valuation (aeval u P) ≤ 1 := by
  rw [O.valuation_le_one_iff]
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hk c
  | add P Q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X P i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hu i)

private theorem exists_small_eval (hne : O ≠ ⊤) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hu : ∀ i, u i ∈ O) (hb : IsTranscendenceBasis k u) :
    ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ O.valuation (aeval u P) < 1 := by
  by_contra! h
  let A := IntermediateField.adjoin k (Set.range u)
  have hA (x : A) : algebraMap A E x ∈ O := by
    change (x : E) ∈ O
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff k u x).mp x.property
    rw [e]
    by_cases hq : Q = 0
    · rw [hq, map_zero, div_zero]
      exact O.zero_mem
    rw [← O.valuation_le_one_iff, O.valuation.map_div,
      le_antisymm (val_polynomial hk hu Q) (h Q hq), div_one]
    exact val_polynomial hk hu P
  let _ : Algebra A O := ((algebraMap A E).codRestrict O hA).toAlgebra
  have : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ha : Algebra.IsAlgebraic A E := hb.isAlgebraic_field
  apply hne
  apply top_unique
  intro x _
  have hi : IsIntegral O x := (Algebra.IsAlgebraic.isAlgebraic (R := A) x).isIntegral.tower_top
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact a.property

private theorem ppartial_support {P : MvPolynomial (Fin n) k} {i : Fin n}
    {d : Fin n →₀ ℕ} (hd : d ∈ (pderiv i P).support) :
    d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

private theorem ppartial_vars (P : MvPolynomial (Fin n) k) (i : Fin n) :
    (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨d, hd, hj⟩ := (mem_vars_iff_mem_support j).mp hj
  refine (mem_vars_iff_mem_support j).mpr ⟨_, ppartial_support hd, ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) _)

private theorem ppartial_degree {P : MvPolynomial (Fin n) k} {i : Fin n}
    (hp : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun s => s.sum fun _ e => e)
  have h := le_totalDegree (ppartial_support hd)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h
  rw [totalDegree, he]
  exact h

variable [CharZero k]

private theorem ppartial_ne_zero {P : MvPolynomial (Fin n) k} {i : Fin n}
    (hi : i ∈ P.vars) : pderiv i P ≠ 0 := by
  obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hle : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi))
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hn : (m i : k) + 1 ≠ 0 := by
    rw [← Nat.cast_succ, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero _
  have hcoeff : (pderiv i P).coeff m ≠ 0 := by
    rw [coeff_pderiv, hm]
    exact mul_ne_zero (mem_support_iff.mp hd) hn
  intro he
  exact hcoeff (by simp [he])

private theorem exists_unit_partial (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hu : ∀ i, u i ∈ O) (P : MvPolynomial (Fin n) k)
    (hp : P ≠ 0) (hl : O.valuation (aeval u P) < 1) :
    ∃ (Q : MvPolynomial (Fin n) k) (i : Fin n), i ∈ P.vars ∧
      O.valuation (aeval u Q) < 1 ∧ O.valuation (aeval u (pderiv i Q)) = 1 := by
  have hn : P.vars.Nonempty := by
    by_contra! h
    have hc := vars_eq_empty_iff_eq_C.mp h
    have h0 : P.coeff 0 ≠ 0 := by
      intro e
      exact hp (hc.trans (by rw [e, map_zero]))
    apply hl.not_ge
    rw [hc, aeval_C]
    have ht := (O.valuation_le_one_iff _).mpr (hk (P.coeff 0)⁻¹)
    rw [map_inv₀, map_inv₀] at ht
    have hv := O.valuation.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap k E).injective).mpr h0)
    exact (inv_le_one₀ hv).mp ht
  obtain ⟨i, hi⟩ := hn
  rcases (val_polynomial hk hu (pderiv i P)).lt_or_eq with h | h
  · obtain ⟨Q, j, hj, hq⟩ :=
      exists_unit_partial hk hu (pderiv i P) (ppartial_ne_zero hi) h
    exact ⟨Q, j, ppartial_vars P i hj, hq⟩
  · exact ⟨P, i, hi, hl, h⟩
termination_by P.totalDegree
decreasing_by exact ppartial_degree (ppartial_ne_zero hi)

private structure Peak (O : ValuationSubring E) (D : Fin n → Derivation k E E)
    (u : Fin n → E) : Prop where
  mem : ∀ i, u i ∈ O
  nz : (jacobian D u).det ≠ 0
  upper : ∀ v : Fin n → E, (∀ i, v i ∈ O) →
    O.valuation (jacobian D v).det ≤ O.valuation (jacobian D u).det

namespace Peak

variable {D : Fin n → Derivation k E E}

omit [CharZero k] in
private theorem cofactor_le (h : Peak O D u) (i : Fin n) {a : E} (ha : O.valuation a ≤ 1) :
    O.valuation (cofactor D u i a) ≤ O.valuation (jacobian D u).det := by
  rw [cofactor_apply]
  apply h.upper
  intro j
  by_cases hj : j = i
  · rw [hj, Function.update_self]
    exact (O.valuation_le_one_iff _).mp ha
  rw [Function.update_of_ne hj]
  exact h.mem j

omit [CharZero k] in
private theorem strict (h : Peak O D u) (i : Fin n) {a b : E}
    (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * cofactor D u i b) < O.valuation (jacobian D u).det := by
  rw [map_mul]
  exact (mul_le_mul' le_rfl (h.cofactor_le i hb)).trans_lt
    (mul_lt_of_lt_one_left (O.valuation.pos_iff.mpr h.nz) ha)

omit [CharZero k] in
/-- A coordinate of a maximal frame cannot be a product of two nonunits. -/
private theorem uniformizer (h : Peak O D u) (i : Fin n) (a : E) (ha : O.valuation a < 1) :
    O.valuation a ≤ O.valuation (u i) := by
  by_contra! hl
  have ha' : 0 < O.valuation a := zero_le.trans_lt hl
  have hb : O.valuation (u i / a) < 1 := by
    rw [O.valuation.map_div]
    exact (div_lt_one₀ ha').mpr hl
  have hc : O.valuation (cofactor D u i (a * (u i / a))) < O.valuation (jacobian D u).det := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (O.valuation.map_add _ _).trans_lt
      (max_lt (h.strict i ha hb.le) (h.strict i hb ha.le))
  rw [mul_div_cancel₀ _ (O.valuation.pos_iff.mp ha'), cofactor_self] at hc
  exact lt_irrefl _ hc

omit [CharZero k] in
private theorem unique_small (h : Peak O D u) {i j : Fin n} (hi0 : u i ≠ 0)
    (hi : O.valuation (u i) < 1) (hj : O.valuation (u j) < 1) : j = i := by
  by_contra hji
  have hb : O.valuation (u j / u i) ≤ 1 := by
    rw [O.valuation.map_div]
    exact (div_le_one₀ (O.valuation.pos_iff.mpr hi0)).mpr (h.uniformizer i _ hj)
  have hc := h.strict j hi hb
  have he : cofactor D u j (u j) = u i * cofactor D u j (u j / u i) := by
    have e := (cofactor D u j).leibniz (u i) (u j / u i)
    rwa [mul_div_cancel₀ _ hi0, cofactor_of_ne D u j (Ne.symm hji), smul_zero,
      add_zero, smul_eq_mul] at e
  rw [← he, cofactor_self] at hc
  exact lt_irrefl _ hc

omit [CharZero k] in
private theorem exchange (h : Peak O D u) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (P : MvPolynomial (Fin n) k) (i : Fin n)
    (hp : O.valuation (aeval u (pderiv i P)) = 1) :
    Peak O D (Function.update u i (aeval u P)) := by
  have he : O.valuation (jacobian D (Function.update u i (aeval u P))).det =
      O.valuation (jacobian D u).det := by
    rw [← cofactor_apply, deriv_aeval, Finset.sum_eq_single i]
    · rw [cofactor_self, map_mul, hp, one_mul]
    · intro j _ hj
      rw [cofactor_of_ne D u i hj, mul_zero]
    · simp
  constructor
  · intro j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact (O.valuation_le_one_iff _).mp (val_polynomial hk h.mem P)
    rw [Function.update_of_ne hj]
    exact h.mem j
  · rw [← O.valuation.pos_iff, he]
    exact O.valuation.pos_iff.mpr h.nz
  · rw [he]
    exact h.upper

end Peak

/-- A valuation with an attained nonzero maximum of the Jacobians of
integral tuples has a uniformizing basis with independent residue classes. -/
theorem divisorial_of_max (O : ValuationSubring E) (hne : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (z : Fin n → E) (D : Fin n → Derivation k E E)
    (hz : IsTranscendenceBasis k z) (_hd : jacobian D z = 1) (u : Fin n → E)
    (hu : ∀ i, u i ∈ O) (hnz : (jacobian D u).det ≠ 0)
    (hmax : ∀ v : Fin n → E, (∀ i, v i ∈ O) →
      O.valuation (jacobian D v).det ≤ O.valuation (jacobian D u).det) :
    Divisorial k n O := by
  have hm : Peak O D u := ⟨hu, hnz, hmax⟩
  obtain ⟨P, hp, hl⟩ := exists_small_eval hne hk hu (basis_of_det hz hnz)
  obtain ⟨Q, i, _, hq, hi⟩ := exists_unit_partial hk hu P hp hl
  let v := Function.update u i (aeval u Q)
  have hm' : Peak O D v := hm.exchange hk Q i hi
  have hb := basis_of_det hz hm'.nz
  have hs : O.valuation (v i) < 1 := by simpa [v] using hq
  refine ⟨v, i, hb, hb.1.ne_zero i, hs, hm'.uniformizer i, ?_⟩
  intro R hr hiR
  refine (val_polynomial hk hm'.mem R).eq_of_not_lt ?_
  intro ht
  obtain ⟨S, j, hj, hs', hu'⟩ := exists_unit_partial hk hm'.mem R hr ht
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hiR
  have hm'' := hm'.exchange hk S j hu'
  apply hji
  apply hm''.unique_small (i := i)
  · rw [Function.update_of_ne hji.symm]
    exact hb.1.ne_zero i
  · rwa [Function.update_of_ne hji.symm]
  · rwa [Function.update_self]

end ER.AbsoluteFrame
