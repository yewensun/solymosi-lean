import ER.ChronoRows

/-!
# The local determinant of a logarithmic sweep

A gate contributes the Jacobian of the new observable and the level
equation, divided by the observable. Reversing the sweep negates the
equation row. Squaring retains the determinant without the sign.
-/

noncomputable section
namespace ER.Program
open Matrix MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable (g : Program a b m) (H : MvPolynomial (Fin 2) k)
variable (z : Fin (size a b m) → E)

def chronoFactor (dir : Bool) (i : Fin m) (P : MvPolynomial (Fin 2) k) : E :=
  let u := g.pairAt z i dir
  (aeval u (pderiv 0 P) * aeval u (pderiv 1 H) -
   aeval u (pderiv 1 P) * aeval u (pderiv 0 H)) / aeval u P

def ChronoAttained (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (dir : Bool) (i : Fin m) (c : ℤ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) k, g.chronoFactor H z dir i P ≠ 0 ∧
    w O (g.chronoFactor H z dir i P) = c

variable (dir : Bool)

theorem chrono_gate_support (i : Fin m) (v : Vertex a b m)
    (h : g.gateRows H z i (g.chronoPerm dir v) ≠ 0) :
    v = outX i ∨ v = outY i ∨
      SweepDet.rank' (fun l => (chronoRank dir l).val) v < (chronoRank dir i).val + 1 := by
  obtain ⟨hx,hy⟩ := g.chrono_before dir i
  rcases g.gateRows_support H z i dir _ h with he | he | he | he
  · rw [← g.chronoPerm_outX] at he
    exact .inl ((g.chronoPerm dir).injective he)
  · rw [← he] at hy
    exact .inr (.inr hy.rank_lt)
  · rw [← he] at hx
    exact .inr (.inr hx.rank_lt)
  · rw [← g.chronoPerm_outY] at he
    exact .inr (.inl ((g.chronoPerm dir).injective he))

variable (P : Fin m → MvPolynomial (Fin 2) k)

theorem chrono_log_support (i : Fin m) (v : Vertex a b m)
    (h : g.chronoRows z dir P (finSumFinEquiv (.inr i)) (g.chronoPerm dir v) ≠ 0) :
    v = outX i ∨ v = outY i := by
  by_contra! hn
  have hx := (g.chronoPerm dir).injective.ne hn.1
  have hy := (g.chronoPerm dir).injective.ne hn.2
  rw [chronoPerm_outX] at hx
  rw [chronoPerm_outY] at hy
  rw [chronoRows_right] at h
  exact h (Slot.logDeriv_other _ _ _ _ hx.symm hy.symm)

theorem chrono_pivot_sq (i : Fin m) :
    (g.gateRows H z i (g.chronoPerm dir (outY i)) *
      g.chronoRows z dir P (finSumFinEquiv (.inr i)) (g.chronoPerm dir (outX i)) -
     g.gateRows H z i (g.chronoPerm dir (outX i)) *
      g.chronoRows z dir P (finSumFinEquiv (.inr i)) (g.chronoPerm dir (outY i))) ^ 2 =
      (g.chronoFactor H z dir i (P i)) ^ 2 := by
  obtain ⟨hx,hy⟩ := g.chrono_before dir i
  have hxx := hx.ne_outX
  have hxy := hx.ne_outY
  have hyx := hy.ne_outX
  have hyy := hy.ne_outY
  simp only [chronoPerm_outX, chronoPerm_outY] at hxx hxy hyx hyy
  have hn := g.chrono_ne dir i
  rw [chronoPerm_outY, chronoPerm_outX, chronoRows_right, chronoRows_right,
    Slot.logDeriv_x _ _ _ _ hn, Slot.logDeriv_y _ _ _ _ hn, g.gateRows_eq H z i dir]
  simp only [ite_apply, Pi.sub_apply, Slot.deriv_other _ _ _ _ hxx hyx,
    Slot.deriv_other _ _ _ _ hxy hyy, Slot.deriv_x _ _ _ _ hn,
    Slot.deriv_y _ _ _ _ hn, chronoFactor, pairAt, div_eq_mul_inv]
  split <;> ring

end ER.Program
