import Mathlib

/-!
Sequential avoidance of a polynomial exceptional locus and a separate count
on the initial rectangular grid. No independence of successive choices is needed.
-/
namespace ER
open MvPolynomial
open scoped NNRat

/-- A strategy can force `Q` by excluding at most `D` values before each
coordinate is chosen. The next strategy may depend on the value just chosen. -/
inductive Avoidable (D : ℕ) : {n : ℕ} → ((Fin n → ℂ) → Prop) → Prop
  | empty {Q : (Fin 0 → ℂ) → Prop} (good : ∀ x, Q x) : Avoidable D Q
  | step {n : ℕ} {Q : (Fin (n + 1) → ℂ) → Prop} (bad : Finset ℂ)
      (bound : bad.card ≤ D)
      (next : ∀ a ∉ bad, Avoidable D (n := n) (fun x => Q (Fin.cons a x))) :
      Avoidable D Q

private lemma has_nonzero_value {σ : Type} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) : ∃ x, eval x P ≠ 0 := by
  by_contra! hz
  exact hP (MvPolynomial.funext fun x => (hz x).trans (map_zero _).symm)

/-- Fixing the first variable to a scalar cannot increase total degree. -/
lemma totalDegree_specialize {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (a : ℂ) :
    (Polynomial.eval (C a) (finSuccEquiv ℂ n P)).totalDegree ≤ P.totalDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_mul _ _).trans
  rw [← map_pow, totalDegree_C, add_zero]
  exact (Nat.le_add_right _ i).trans
    (totalDegree_coeff_finSuccEquiv_add_le P i (Polynomial.mem_support_iff.mp hi))

lemma eval_specialize {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (a : ℂ)
    (x : Fin n → ℂ) :
    eval x (Polynomial.eval (C a) (finSuccEquiv ℂ n P)) = eval (Fin.cons a x) P := by
  rw [eval_polynomial_eval_finSuccEquiv, eval_C]
  congr 1

/-- Use a fixed witness for nonvanishing to find the forbidden first
coordinates. Each allowed choice leaves a nonzero polynomial in the tail. -/
theorem polynomial_avoidable {n D : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ≠ 0) (hD : P.totalDegree ≤ D) :
    Avoidable D (fun x => eval x P ≠ 0) := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := has_nonzero_value hP
    exact .empty fun y => by rwa [Subsingleton.elim y x]
  | succ n ih =>
    obtain ⟨x, hx⟩ := has_nonzero_value hP
    let t : Fin n → ℂ := Fin.tail x
    let q := (finSuccEquiv ℂ n P).map (eval t)
    have hq : q ≠ 0 := by
      intro hz
      apply hx
      calc
        eval x P = eval (Fin.cons (x 0) t) P := by rw [show Fin.cons (x 0) t = x from
          Fin.cons_self_tail x]
        _ = q.eval (x 0) := eval_eq_eval_mv_eval' _ _ _
        _ = 0 := by rw [hz, Polynomial.eval_zero]
    refine .step q.roots.toFinset ?_ ?_
    · calc
        _ ≤ q.roots.card := q.roots.toFinset_card_le
        _ ≤ q.natDegree := q.card_roots'
        _ ≤ (finSuccEquiv ℂ n P).natDegree := Polynomial.natDegree_map_le
        _ = P.degreeOf 0 := natDegree_finSuccEquiv P
        _ ≤ P.totalDegree := degreeOf_le_totalDegree _ _
        _ ≤ D := hD
    · intro a ha
      have hr : Polynomial.eval (C a) (finSuccEquiv ℂ n P) ≠ 0 := by
        intro hz
        apply ha
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots hq).mpr
        change q.eval a = 0
        rw [show q.eval a = eval (Fin.cons a t) P from (eval_eq_eval_mv_eval' _ _ _).symm,
          ← eval_specialize, hz, map_zero]
      simpa only [eval_specialize] using ih hr ((totalDegree_specialize P a).trans hD)

/-- Extract actual forbidden sets. Their value at index `i` is unchanged by
modifying the input at any indices from `i` onwards. -/
theorem Avoidable.strategy {n D : ℕ} {Q : (Fin n → ℂ) → Prop} (h : Avoidable D Q) :
    ∃ bad : Fin n → (Fin n → ℂ) → Finset ℂ,
      (∀ i x, (bad i x).card ≤ D) ∧
      (∀ i x y, (∀ j, j < i → x j = y j) → bad i x = bad i y) ∧
      (∀ x, (∀ i, x i ∉ bad i x) → Q x) := by
  induction h with
  | empty good =>
    exact ⟨fun _ _ => ∅, by simp, fun _ _ _ _ => rfl, fun x _ => good x⟩
  | @step n Q first bound _ ih =>
    have exists_tail (a : ℂ) :
        ∃ ban : Fin n → (Fin n → ℂ) → Finset ℂ,
          (∀ i x, (ban i x).card ≤ D) ∧
          (∀ i x y, (∀ j, j < i → x j = y j) → ban i x = ban i y) ∧
          (a ∉ first → ∀ x, (∀ i, x i ∉ ban i x) → Q (Fin.cons a x)) := by
      by_cases ha : a ∈ first
      · exact ⟨fun _ _ => ∅, by simp, fun _ _ _ _ => rfl, fun h' => (h' ha).elim⟩
      obtain ⟨f, hf, hfix, hwin⟩ := ih a ha
      exact ⟨f, hf, hfix, fun _ => hwin⟩
    choose ban size fixed wins using exists_tail
    let b : Fin (n + 1) → (Fin (n + 1) → ℂ) → Finset ℂ :=
      Fin.cons (fun _ => first) (fun i x => ban (x 0) i (Fin.tail x))
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i x
      cases i using Fin.cases
      · exact bound
      · exact size _ _ _
    · intro i x y hxy
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change ban (x 0) i (Fin.tail x) = ban (y 0) i (Fin.tail y)
        rw [hxy 0 (Fin.succ_pos i)]
        exact fixed _ _ _ _ fun j hj => hxy j.succ (Fin.succ_lt_succ_iff.mpr hj)
    · intro x hx
      have hgood := wins (x 0) (hx 0) (Fin.tail x) (fun i => hx i.succ)
      rwa [Fin.cons_self_tail] at hgood

/-- Sharp degree factor on unequal coordinate sets, without dividing by
cardinalities. In particular empty grids are allowed. -/
theorem exceptional_card_mul_le {n D m : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ≠ 0) (hD : P.totalDegree ≤ D)
    (S : Fin n → Finset ℂ) (hm : ∀ i, m ≤ (S i).card) :
    ((Fintype.piFinset S).filter fun x => eval x P = 0).card * m ≤
      D * (Fintype.piFinset S).card := by
  obtain rfl | hm' := Nat.eq_zero_or_pos m
  · simp
  have hmQ : 0 < (m : ℚ≥0) := by exact_mod_cast hm'
  have hprod : 0 < ∏ i, ((S i).card : ℚ≥0) := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast hm'.trans_le (hm i)
  have h :=
    calc
      (((Fintype.piFinset S).filter fun x => eval x P = 0).card : ℚ≥0) /
          ∏ i, ((S i).card : ℚ≥0) ≤
          P.support.sup (fun s => ∑ i, (s i / (S i).card : ℚ≥0)) :=
        schwartz_zippel_sup_sum hP S
      _ ≤ D / (m : ℚ≥0) := by
        apply Finset.sup_le
        intro s hs
        calc
          _ ≤ ∑ i, (s i / m : ℚ≥0) := by
            apply Finset.sum_le_sum
            intro i _
            exact div_le_div_of_nonneg_left (by positivity) hmQ (by exact_mod_cast hm i)
          _ = (∑ i, (s i : ℚ≥0)) / m := (Finset.sum_div ..).symm
          _ ≤ D / (m : ℚ≥0) := by
            apply div_le_div_of_nonneg_right _ hmQ.le
            have hdeg := (le_totalDegree hs).trans hD
            rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
            exact_mod_cast hdeg
  rw [Fintype.card_piFinset]
  exact_mod_cast (div_le_div_iff₀ hprod hmQ).mp h

/-- A single function of the previous choices, in chronological order,
suffices to implement the strategy. It is bounded even on unreachable lists. -/
theorem Avoidable.lists {m D : ℕ} {Q : (Fin m → ℂ) → Prop} (h : Avoidable D Q) :
    ∃ b : List ℂ → Finset ℂ, (∀ l, (b l).card ≤ D) ∧
      ∀ y : Fin m → ℂ, (∀ i : Fin m, y i ∉ b ((List.ofFn y).take i.val)) → Q y := by
  obtain ⟨bad, size, fixed, wins⟩ := h.strategy
  let pad (l : List ℂ) (i : Fin m) := l[i.val]?.getD 0
  let b (l : List ℂ) := if hl : l.length < m then bad ⟨l.length, hl⟩ (pad l) else ∅
  refine ⟨b, ?_, ?_⟩
  · intro l
    unfold b
    split
    · exact size _ _
    · simp
  · intro y hy
    apply wins
    intro i
    have heq : b ((List.ofFn y).take i.val) = bad i y := by
      have hlen : ((List.ofFn y).take i.val).length = i.val := by
        rw [List.length_take, List.length_ofFn, min_eq_left i.isLt.le]
      have hlt : ((List.ofFn y).take i.val).length < m := hlen.trans_lt i.isLt
      unfold b
      rw [dite_eq_left hlt, show (⟨_, hlt⟩ : Fin m) = i from Fin.ext hlen]
      apply fixed
      intro j hj
      simp [pad, show j.val < i.val from hj]
    rw [← heq]
    exact hy i

private lemma totalDegree_bind_linear {σ τ : Type} (P : MvPolynomial σ ℂ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (s i) (hf i)).trans_eq (mul_one _))

private lemma eval_bind_linear {σ τ : Type} (P : MvPolynomial σ ℂ)
    (f : σ → MvPolynomial τ ℂ) (x : τ → ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P :=
  eval₂Hom_bind₁ (RingHom.id ℂ) x f P

/-- Separate the initial coordinates from the future gate outputs. A
nonzero polynomial on the initial coordinates controls all initial states
for which sequential avoidance could fail. -/
theorem split_avoid {p m D : ℕ} {P : MvPolynomial (Fin p ⊕ Fin m) ℂ}
    (hP : P ≠ 0) (hD : P.totalDegree ≤ D) :
    ∃ Q : MvPolynomial (Fin p) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      ∀ x : Fin p → ℂ, eval x Q ≠ 0 →
        Avoidable D (fun y : Fin m → ℂ => eval (Sum.elim x y) P ≠ 0) := by
  obtain ⟨z, hz⟩ := has_nonzero_value hP
  let t := z ∘ Sum.inr
  let f : Fin p ⊕ Fin m → MvPolynomial (Fin p) ℂ := Sum.elim X (fun j => C (t j))
  have heval (x : Fin p → ℂ) : eval x (bind₁ f P) = eval (Sum.elim x t) P := by
    rw [eval_bind_linear]
    have eq : (fun i => eval x (f i)) = Sum.elim x t := by
      funext i
      cases i <;> simp [f]
    rw [eq]
  refine ⟨bind₁ f P, ?_, ?_, ?_⟩
  · intro hzero
    apply hz
    rw [← Sum.elim_comp_inl_inr z, ← heval, hzero, map_zero]
  · exact (totalDegree_bind_linear P f (by intro i; cases i <;> simp [f])).trans hD
  · intro x hx
    let g : Fin p ⊕ Fin m → MvPolynomial (Fin m) ℂ := Sum.elim (fun i => C (x i)) X
    have htail (y : Fin m → ℂ) : eval y (bind₁ g P) = eval (Sum.elim x y) P := by
      rw [eval_bind_linear]
      have eq : (fun i => eval y (g i)) = Sum.elim x y := by
        funext i
        cases i <;> simp [g]
      rw [eq]
    have hne : bind₁ g P ≠ 0 := by
      intro hzero
      apply hx
      rw [heval, ← htail, hzero, map_zero]
    have hdeg := (totalDegree_bind_linear P g (by intro i; cases i <;> simp [g])).trans hD
    simpa only [htail] using polynomial_avoidable hne hdeg

/-- Integer Cartesian grids may be used directly, via the injective cast
into the coefficient field. -/
theorem exceptional_int_card_mul_le {n D m : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ≠ 0) (hD : P.totalDegree ≤ D)
    (S : Fin n → Finset ℤ) (hm : ∀ i, m ≤ (S i).card) :
    ((Fintype.piFinset S).filter fun x => eval (fun i => (x i : ℂ)) P = 0).card * m ≤
      D * (Fintype.piFinset S).card := by
  let T (i : Fin n) := (S i).image (fun z : ℤ => (z : ℂ))
  have hcard (i : Fin n) : (T i).card = (S i).card :=
    Finset.card_image_of_injective _ Int.cast_injective
  have hpi : (Fintype.piFinset T).card = (Fintype.piFinset S).card := by
    simp only [Fintype.card_piFinset, hcard]
  rw [← hpi]
  refine le_trans (Nat.mul_le_mul_right m ?_)
    (exceptional_card_mul_le hP hD T (fun i => (hm i).trans_eq (hcard i).symm))
  apply Finset.card_le_card_of_injOn (fun x i => (x i : ℂ))
  · intro x hx
    obtain ⟨hx, hzero⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_image.mpr ⟨x i, Fintype.mem_piFinset.mp hx i, rfl⟩, hzero⟩
  · intro x _ y _ he
    funext i
    exact Int.cast_injective (congrFun he i)

end ER
