import ER.AltWiring

/-!
# Ordering the interfaces

Ties within an interface can be broken arbitrarily. The parity of a
gate position is determined by its interface, so overlapping edges on
one side of a fixed interface must coincide.
-/

namespace ER.Alternating.Grid

open Finset

variable {K L s m : ℕ} [NeZero s]

private theorem ordered_equiv {α : Type} [Fintype α] (f : α → ℕ)
    (h : Fintype.card α = m) :
    ∃ e : Fin m ≃ α, Monotone (fun i => f (e i)) := by
  let key (a : α) := toLex (f a, Fintype.equivFin α a)
  have hi : Function.Injective key := by
    intro a b he
    exact (Fintype.equivFin α).injective (congrArg (fun t => (ofLex t).2) he)
  let := LinearOrder.lift' key hi
  let e := Fintype.orderIsoFinOfCardEq α h
  refine ⟨e.toEquiv, ?_⟩
  intro i j hij
  exact Prod.Lex.monotone_fst (key (e i)) (key (e j)) (e.monotone hij)

theorem ordered_gates (hm : (gates K L s).card = m) :
    ∃ e : Fin m ≃ Gate K L s, Monotone (fun i => (e i).val.1.1) :=
  ordered_equiv (fun g : Gate K L s => g.val.1.1) ((Fintype.card_coe _).trans hm)

private theorem uniq_index (g h : Gate K L s) (hj : g.val.1.1 = h.val.1.1)
    (hi : g.val.1.2 ≤ h.val.1.2+1) (hi' : h.val.1.2 ≤ g.val.1.2+1) :
    g.val.1.2 = h.val.1.2 := by
  have h₁ := (mem_gates.mp g.property).2.2
  have h₂ := (mem_gates.mp h.property).2.2
  omega

private theorem uniq_left (g h : Gate K L s) (he : left K g.val = left K h.val)
    (hi : g.val.1.2 ≤ h.val.1.2+1) (hi' : h.val.1.2 ≤ g.val.1.2+1) : g = h := by
  have hj := congrArg (fun p : Index s => p.1.1) he
  have hr := congrArg Prod.snd he
  exact Subtype.ext (Prod.ext (Prod.ext hj (uniq_index g h hj hi hi')) hr)

private theorem uniq_right (g h : Gate K L s) (he : right K g.val = right K h.val)
    (hi : g.val.1.2 ≤ h.val.1.2+1) (hi' : h.val.1.2 ≤ g.val.1.2+1) : g = h := by
  have hj : g.val.1.1 = h.val.1.1 :=
    Nat.succ.inj (congrArg (fun p : Index s => p.1.1) he)
  have ht := uniq_index g h hj hi hi'
  have hr := congrArg Prod.snd he
  simp only [right, ht, add_left_inj] at hr
  exact Subtype.ext (Prod.ext (Prod.ext hj ht) hr)

variable (e : Fin m ≃ Gate K L s) (h : Monotone (fun i => (e i).val.1.1))

private theorem input_inj :
    Function.Injective (Sum.elim (fun i => xIn K (e i).val) (fun i => yIn K (e i).val)) := by
  apply Sum.elim_injective.mpr
  refine ⟨?_,?_,?_⟩
  · intro i j he
    apply e.injective
    apply uniq_left _ _ (congrArg Prod.fst he)
    all_goals
      have ht := congrArg Prod.snd he
      simp only [xIn] at ht
      split_ifs at ht <;> omega
  · intro i j he
    apply e.injective
    apply uniq_left _ _ (congrArg Prod.fst he)
    all_goals
      have ht := congrArg Prod.snd he
      simp only [yIn] at ht
      split_ifs at ht <;> omega
  · intro i j he
    have ht := congrArg Prod.snd he
    simp only [xIn, yIn] at ht
    split_ifs at ht <;> omega

private theorem output_inj :
    Function.Injective (Sum.elim (fun i => xOut K (e i).val) (fun i => yOut K (e i).val)) := by
  apply Sum.elim_injective.mpr
  refine ⟨?_,?_,?_⟩
  · intro i j he
    apply e.injective
    apply uniq_right _ _ (congrArg Prod.fst he)
    all_goals
      have ht := congrArg Prod.snd he
      simp only [xOut] at ht
      split_ifs at ht <;> omega
  · intro i j he
    apply e.injective
    apply uniq_right _ _ (congrArg Prod.fst he)
    all_goals
      have ht := congrArg Prod.snd he
      simp only [yOut] at ht
      split_ifs at ht <;> omega
  · intro i j he
    have ht := congrArg Prod.snd he
    simp only [xOut,yOut] at ht
    split_ifs at ht <;> omega

include h in
private theorem precedes (i j : Fin m) (he : right K (e i).val = left K (e j).val) :
    i < j := by
  have hj : (e i).val.1.1+1 = (e j).val.1.1 := congrArg (fun p : Index s => p.1.1) he
  by_contra! hji
  have hle : (e j).val.1.1 ≤ (e i).val.1.1 := h hji
  omega

def wiring : Wiring m (Raw s) where
  xIn i := xIn K (e i).val
  yIn i := yIn K (e i).val
  xOut i := xOut K (e i).val
  yOut i := yOut K (e i).val
  injIn := input_inj e
  injOut := output_inj e
  sepXY := by
    intro i j he
    have ht := congrArg Prod.snd he
    simp only [xOut,yIn] at ht
    split_ifs at ht <;> omega
  sepYX := by
    intro i j he
    have ht := congrArg Prod.snd he
    simp only [yOut,xIn] at ht
    split_ifs at ht <;> omega
  ltX i j he := precedes e h i j (congrArg Prod.fst he)
  ltY i j he := precedes e h i j (congrArg Prod.fst he)

end ER.Alternating.Grid
