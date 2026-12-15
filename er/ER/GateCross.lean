import ER.GateFrame
import ER.CrossOrder

/-!
# Equation pivots for both crossed orders
The Boolean on an argument of pairAt is true for the input slot. It also
records which of the two X vertices is new in a chosen order.
-/
noncomputable section
namespace ER.Program
open MvPolynomial Matrix
variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable {H : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
variable {g : Program a b m} {dir : Bool} {r : Fin m → ℕ}

def pairAt (g : Program a b m) (z : Fin (size a b m) → E) (i : Fin m) (u : Bool) : Fin 2 → E :=
  ![g.value z (g.newX u i), g.value z (g.newY (!u) i)]

theorem pairAt_eq (g : Program a b m) (hc : g.CutCompatible H z) (i : Fin m) (u : Bool) :
    g.pairAt z i u =
      ![cut z (if u then i.castSucc else i.succ) (g.xSlot i),
        cut z (if u then i.castSucc else i.succ) (g.ySlot i)] := by
  cases u <;> simp only [pairAt, newX, newY, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, g.value_inX hc, g.value_inY hc, value_outX, value_outY]

theorem pairAt_independent (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (i : Fin m) (u : Bool) : AlgebraicIndependent k (g.pairAt z i u) := by
  rw [g.pairAt_eq hc]
  exact g.slot_independent hH hc hp _ _

theorem newX_ne_newY (g : Program a b m) (dir : Bool) (i : Fin m) :
    g.newX dir i ≠ g.newY dir i := by
  rw [← g.crossPerm_outX, ← g.crossPerm_outY]
  exact (g.crossPerm dir).injective.ne (outX_ne_outY i i)

theorem Ordered.old_ne (ho : g.Ordered dir r) (i : Fin m) :
    g.newX (!dir) i ≠ g.newX dir i ∧ g.newX (!dir) i ≠ g.newY dir i ∧
    g.newY (!dir) i ≠ g.newX dir i ∧ g.newY (!dir) i ≠ g.newY dir i := by
  have hx (v : Vertex a b m) (h : Before (g.crossPerm dir) r i v) :
      v ≠ g.newX dir i ∧ v ≠ g.newY dir i := by
    rw [← g.crossPerm_outX, ← g.crossPerm_outY]
    rcases h with ⟨j,rfl⟩ | ⟨j,hj,hj'⟩
    · exact ⟨(g.crossPerm dir).injective.ne (outX_ne_start i j).symm,
        (g.crossPerm dir).injective.ne (outY_ne_start i j).symm⟩
    have hji : j ≠ i := fun e => (ne_of_lt hj) (congrArg r e)
    rcases hj' with rfl | rfl
    · exact ⟨(g.crossPerm dir).injective.ne (outX_injective.ne hji),
        (g.crossPerm dir).injective.ne (outX_ne_outY _ _)⟩
    · exact ⟨(g.crossPerm dir).injective.ne (outX_ne_outY _ _).symm,
        (g.crossPerm dir).injective.ne (outY_injective.ne hji)⟩
  exact ⟨(hx _ (ho i).1).1,(hx _ (ho i).1).2,hx _ (ho i).2⟩

theorem gateRows_eq (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (i : Fin m) (dir : Bool) :
    let A := Slot.deriv (g.value z) (g.newX dir i) (g.newY (!dir) i) H
    let B := Slot.deriv (g.value z) (g.newX (!dir) i) (g.newY dir i) H
    g.gateRows H z i = if dir then B - A else A - B := by
  cases dir <;> rfl

theorem Ordered.gateRows_X (ho : g.Ordered dir r) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (i : Fin m) :
    g.gateRows H z i (g.newX dir i) ^ 2 = (aeval (g.pairAt z i dir) (pderiv 0 H)) ^ 2 := by
  obtain ⟨hx,_,hy,_⟩ := ho.old_ne i
  rw [g.gateRows_eq H z i dir]
  simp only [ite_apply, Pi.sub_apply, Slot.deriv_x (g.value z) _ _ H hy.symm,
    Slot.deriv_other (g.value z) _ _ H hx (g.newX_ne_newY dir i).symm, zero_sub, sub_zero, pairAt]
  split <;> simp

theorem Ordered.gateRows_Y (ho : g.Ordered dir r) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (i : Fin m) :
    g.gateRows H z i (g.newY dir i) ^ 2 = (aeval (g.pairAt z i (!dir)) (pderiv 1 H)) ^ 2 := by
  obtain ⟨_,hx,_,hy⟩ := ho.old_ne i
  rw [g.gateRows_eq H z i dir]
  simp only [ite_apply, Pi.sub_apply, Slot.deriv_y (g.value z) _ _ H hx,
    Slot.deriv_other (g.value z) _ _ H (g.newX_ne_newY dir i) hy, zero_sub, sub_zero, pairAt,
    Bool.not_not]
  split <;> simp

theorem gateRows_support (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (i : Fin m) (dir : Bool) (v : Vertex a b m)
    (h : g.gateRows H z i v ≠ 0) :
    v = g.newX dir i ∨ v = g.newY dir i ∨ v = g.newX (!dir) i ∨ v = g.newY (!dir) i := by
  by_contra! hc
  rw [g.gateRows_eq H z i dir] at h
  simp only [ite_apply, Pi.sub_apply, Slot.deriv_other (g.value z) _ _ H hc.1.symm hc.2.2.2.symm,
    Slot.deriv_other (g.value z) _ _ H hc.2.2.1.symm hc.2.1.symm, sub_zero, ite_self, ne_eq,
    not_true_eq_false] at h

end ER.Program
