import Solymosi.LinearGTSlots

/-!
# Comparing the translated minors with alternating path loss

At a place having a pole we retain only positive weights, with exponent
the degree. At a place having no pole we retain all contacts and use
exponent two, the least ramification index at a critical point.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder MvPolynomial Solymosi Solymosi.AddWeights

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {k E : Type} [Field k] [Field E] [Algebra k E]
  {q : Polynomial k} {x : Vertex a b m → E}
  {O : ValuationSubring E} [IsDiscreteValuationRing O]

def linMode (poles : Bool) (u : ℤ) := if poles then max u 0 else u

def linExp (q : Polynomial k) (poles : Bool) (_ : ℕ) := if poles then q.natDegree else 2

theorem linExp_ge (hq : 2 ≤ q.natDegree) (poles : Bool) (i : ℕ) : 2 ≤ linExp q poles i := by
  cases poles <;> simp [linExp,hq]

def linWeight (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (q : Polynomial k) (x : Vertex a b m → E) (poles : Bool) (p : Raw s) :=
  Function.extend D.v (fun v => linMode poles (W O q (x v))) (fun _ => 0) p

@[simp] theorem linWeight_v (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (q : Polynomial k) (x : Vertex a b m → E) (poles : Bool) (v : Vertex a b m) :
    D.linWeight O q x poles (D.v v) = linMode poles (W O q (x v)) :=
  D.inj.extend_apply (fun v => linMode poles (W O q (x v))) (fun _ => 0) v

theorem linWeight_A (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (q : Polynomial k) (x : Vertex a b m → E) (poles : Bool) (i : Fin m) (t : Bool) :
    D.linWeight O q x poles (D.slotPath i t,(D.e i).val.1.2) =
      linMode poles (W O q (D.linA x i t)) := by
  obtain ⟨v,hv⟩ := (D.linLabels i t).1
  rw [linA,← hv,linWeight_v,extend_v]

theorem linWeight_U (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (q : Polynomial k) (x : Vertex a b m → E) (poles : Bool) (i : Fin m) (t : Bool) :
    D.linWeight O q x poles (D.slotPath i t,(D.e i).val.1.2+1) =
      linMode poles (W O q (D.linU x i t)) := by
  obtain ⟨v,hv⟩ := (D.linLabels i t).2
  rw [linU,← hv,linWeight_v,extend_v]

theorem linInterior (hw : ∀ j, W O q (x (D.g.pin j)) = 0)
    (poles : Bool) (p : Index s) (i : ℕ) (h : D.linWeight O q x poles (p,i) ≠ 0) :
    0 < p.1.1 ∧ p.1.1 < K ∧ p.1.2 = 0 ∧ 0 < i ∧ i < L := by
  have he : ∃ v, D.v v = (p,i) := by
    by_contra hp
    exact h (by rw [linWeight,Function.extend_apply' _ _ _ hp])
  obtain ⟨v,hv⟩ := he
  have hnp : ∀ j, v ≠ D.g.pin j := by
    intro j hj
    apply h
    rw [← hv,linWeight_v,hj,hw]
    simp [linMode]
  have hi := D.internal_of_not_pin v hnp
  rw [hv] at hi
  exact hi

private theorem linIneq (a b n l : ℤ) (d : ℕ) (poles : Bool)
    (hb : poles = false → b ≤ 0)
    (hp : 0 < b → n = (d : ℤ) * b)
    (hn : b < 0 → n ≤ 2*b) (hz : b = 0 → n = 0) (hl : l ≤ n - 2*b) :
    -min ((((if poles then d else 2 : ℕ) : ℤ) - 1) * linMode poles b)
       (linMode poles a - linMode poles b) ≤ max a n - a - b - l := by
  cases poles
  · simp only [linMode,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat]
    have := hb rfl
    omega
  · simp only [linMode,↓reduceIte]
    by_cases h : 0 < b
    · rw [max_eq_left h.le,sub_mul,one_mul,← hp h]
      omega
    · rw [max_eq_right (not_lt.mp h),mul_zero]
      omega

theorem linSlotBound (hd : ∀ v, Data O q (x v)) (poles : Bool)
    (hb : poles = false → ∀ v, W O q (x v) ≤ 0) (i : Fin m) (t : Bool) :
    -slotLoss (linExp q poles) (D.linWeight O q x poles) (D.slotPath i t) (D.e i).val.1.2 ≤
    D.linC O q x i t - w O (D.linMul q x i t) := by
  have hu := (D.linAt hd i t).2
  rw [slotLoss,linWeight_A,linWeight_U]
  apply linIneq _ _ _ _ _ _ _ hu.pole_eq hu.neg hu.M_zero hu.bound
  intro hp
  exact (D.linAt (P := fun z => W O q z ≤ 0) (hb hp) i t).2

theorem linLossBound [CharZero k] (hq : 2 ≤ q.natDegree) (ht : ∀ v, Transcendental k (x v))
    (hd : ∀ v, Data O q (x v)) (poles : Bool)
    (hb : poles = false → ∀ v, W O q (x v) ≤ 0) :
    -D.loss (linExp q poles) (D.linWeight O q x poles) ≤
      (∑ i, (D.linC O q x i true + D.linC O q x i false)) - w O (D.linTotal q x) := by
  rw [D.linTotal_weight O hq ht,← Finset.sum_sub_distrib,loss,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ha := D.linSlotBound hd poles hb i true
  have hb' := D.linSlotBound hd poles hb i false
  simp only [slotPath,Bool.false_eq_true,↓reduceIte] at ha hb'
  omega

end ER.Alternating.Grid.Layout
