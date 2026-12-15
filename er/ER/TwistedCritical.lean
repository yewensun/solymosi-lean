import ER.TwistedVariation

/-!
# The two small-budget cases for critical slots

Marking a vertex is encoded by a nonzero integral weight. The two slot
charges at a gate dominate the corresponding absolute differences. Each
critical slot with two unmarked endpoints costs at least two in addition
to the variation. These simple bounds isolate every exceptional critical
slot at total cost below four.
-/

namespace ER.Twisted.Layout

open Program Finset

variable {a b m u v s : ℕ} [NeZero s] (L : Layout a b m u v s)

def IdleIn (w : Vertex a b m → ℤ) (i : Fin m) : Prop :=
  w (L.program.inX i) = 0 ∧ w (L.program.inY i) = 0

/-- Both endpoints of the output slot have zero weight. -/
def IdleOut (w : Vertex a b m → ℤ) (i : Fin m) : Prop :=
  w (outX i) = 0 ∧ w (outY i) = 0

/-- A critical unmarked slot must contribute two. No additional condition
on marked critical slots is required. -/
structure CriticalBudget (w : Vertex a b m → ℤ) (ci co : Fin m → Prop)
    (f g : Fin m → ℤ) : Prop where
  pinned : L.Pinned w
  boundIn : ∀ i, |w (L.program.inX i) - w (L.program.inY i)| ≤ f i
  boundOut : ∀ i, |w (outX i) - w (outY i)| ≤ g i
  criticalIn : ∀ i, ci i → L.IdleIn w i → 2 ≤ f i
  criticalOut : ∀ i, co i → IdleOut w i → 2 ≤ g i

namespace CriticalBudget

variable {L} {w : Vertex a b m → ℤ} {ci co : Fin m → Prop} {f g : Fin m → ℤ}
  (H : L.CriticalBudget w ci co f g)

private def excess (L : Layout a b m u v s) (w : Vertex a b m → ℤ)
    (f g : Fin m → ℤ) (i : Fin m) :=
  f i + g i - (|w (L.program.inX i) - w (L.program.inY i)| + |w (outX i) - w (outY i)|)

include H

private theorem excess_nonneg (i : Fin m) : 0 ≤ excess L w f g i :=
  sub_nonneg.mpr (add_le_add (H.boundIn i) (H.boundOut i))

theorem variation_le : L.variation w ≤ ∑ i, (f i + g i) :=
  sum_le_sum (fun i _ => add_le_add (H.boundIn i) (H.boundOut i))

omit H in
private theorem excess_sum :
    ∑ i, excess L w f g i = (∑ i, (f i + g i)) - L.variation w := by
  simp only [excess, sum_sub_distrib, variation]

private theorem excess_le (i : Fin m) :
    excess L w f g i ≤ (∑ j, (f j + g j)) - L.variation w := by
  rw [← excess_sum (L := L) (w := w)]
  exact single_le_sum (fun j _ => H.excess_nonneg j) (mem_univ i)

private theorem excess_in (i : Fin m) (hc : ci i) (hi : L.IdleIn w i) :
    2 ≤ excess L w f g i := by
  have := H.criticalIn i hc hi
  have := H.boundOut i
  simp only [excess, hi.1, hi.2, sub_zero, abs_zero, zero_add]
  omega

private theorem excess_out (i : Fin m) (hc : co i) (ho : IdleOut w i) :
    2 ≤ excess L w f g i := by
  have := H.criticalOut i hc ho
  have := H.boundIn i
  simp only [excess, ho.1, ho.2, sub_zero, abs_zero, add_zero]
  omega

/-- With a mark, all critical slots meet the single active track. -/
theorem marked_case (hsmall : (∑ i, (f i + g i)) < 4) (hw : ∃ x, w x ≠ 0) :
    (∃! p, L.Active w p) ∧
    ∀ i, (ci i → ¬ L.IdleIn w i) ∧ (co i → ¬ IdleOut w i) := by
  have hd := L.variation_two H.pinned hw
  refine ⟨L.unique_active H.pinned (H.variation_le.trans_lt hsmall) hw, ?_⟩
  intro i
  have he := H.excess_le i
  constructor
  · intro hc hi
    have := H.excess_in i hc hi
    omega
  · intro hc ho
    have := H.excess_out i hc ho
    omega

/-- A critical slot in a small budget always faces an unmarked,
noncritical slot. This also covers the completely unmarked case. -/
theorem isolated (hsmall : (∑ i, (f i + g i)) < 4) (i : Fin m) :
    (ci i → IdleOut w i ∧ ¬ co i) ∧ (co i → L.IdleIn w i ∧ ¬ ci i) := by
  by_cases hw : ∃ x, w x ≠ 0
  · have hc := (H.marked_case hsmall hw).2 i
    have hi : L.IdleIn w i ∨ IdleOut w i :=
      L.idle_slot H.pinned (H.variation_le.trans_lt hsmall) i
    constructor
    · intro hci
      have ho := hi.resolve_left (hc.1 hci)
      exact ⟨ho, fun hco => hc.2 hco ho⟩
    · intro hco
      have hin := hi.resolve_right (hc.2 hco)
      exact ⟨hin, fun hci => hc.1 hci hin⟩
  · push Not at hw
    have hi : L.IdleIn w i := ⟨hw _, hw _⟩
    have ho : IdleOut w i := ⟨hw _, hw _⟩
    have hn (hci : ci i) (hco : co i) : False := by
      have he := H.excess_le i
      simp only [excess, hw, sub_zero, abs_zero, add_zero] at he
      have := H.criticalIn i hci hi
      have := H.criticalOut i hco ho
      have := L.variation_nonneg w
      omega
    exact ⟨fun hci => ⟨ho, hn hci⟩, fun hco => ⟨hi, fun hci => hn hci hco⟩⟩

/-- If no vertex is marked and a critical slot exists, it is unique.
The Boolean index is false for the input and true for the output. -/
theorem unmarked_case (hsmall : (∑ i, (f i + g i)) < 4) (hw : ∀ x, w x = 0)
    (hex : ∃ i, ci i ∨ co i) :
    ∃! x : Fin m × Bool, if x.2 then co x.1 else ci x.1 := by
  have he (i : Fin m) (hc : ci i ∨ co i) : 2 ≤ excess L w f g i := by
    rcases hc with hi | ho
    · exact H.excess_in i hi ⟨hw _, hw _⟩
    · exact H.excess_out i ho ⟨hw _, hw _⟩
  obtain ⟨i, hi⟩ := hex
  have huniq (j : Fin m) (hj : ci j ∨ co j) : j = i := by
    by_contra hne
    have hpair := sum_le_sum_of_subset_of_nonneg (f := excess L w f g)
      (subset_univ ({j,i} : Finset (Fin m))) (fun t _ _ => H.excess_nonneg t)
    rw [sum_pair hne, excess_sum] at hpair
    have := L.variation_nonneg w
    have := he i hi
    have := he j hj
    omega
  have hiso := H.isolated hsmall i
  rcases hi with hci | hco
  · refine ⟨(i, false), hci, ?_⟩
    rintro ⟨j, b⟩ hj
    cases b
    · exact Prod.ext (huniq j (.inl hj)) rfl
    · obtain rfl := huniq j (.inr hj)
      exact ((hiso.1 hci).2 hj).elim
  · refine ⟨(i, true), hco, ?_⟩
    rintro ⟨j, b⟩ hj
    cases b
    · obtain rfl := huniq j (.inl hj)
      exact ((hiso.2 hco).2 hj).elim
    · exact Prod.ext (huniq j (.inr hj)) rfl

/-- A sharper gate bound available only opposite an unmarked noncritical
slot suffices to force the total cost to be at least four. -/
theorem four_of_critical (C : Fin m → ℤ)
    (hC : ∀ i, f i + g i ≤ C i)
    (hIn : ∀ i, ci i → IdleOut w i → ¬ co i → 4 ≤ C i)
    (hOut : ∀ i, co i → L.IdleIn w i → ¬ ci i → 4 ≤ C i)
    (hex : ∃ i, ci i ∨ co i) : 4 ≤ ∑ i, C i := by
  by_contra! hsmall
  have hsum := sum_le_sum (s := univ) (fun i _ => hC i)
  obtain ⟨i, hi⟩ := hex
  have hiso := H.isolated (hsum.trans_lt hsmall) i
  have hl : 4 ≤ C i := by
    rcases hi with h | h
    · exact hIn i h (hiso.1 h).1 (hiso.1 h).2
    · exact hOut i h (hiso.2 h).1 (hiso.2 h).2
  have hnon : ∀ j ∈ univ, 0 ≤ C j := fun j _ =>
    (add_nonneg ((abs_nonneg _).trans (H.boundIn j)) ((abs_nonneg _).trans (H.boundOut j))).trans
      (hC j)
  exact (not_le_of_gt hsmall) (hl.trans (single_le_sum hnon (mem_univ i)))

end CriticalBudget
end ER.Twisted.Layout
