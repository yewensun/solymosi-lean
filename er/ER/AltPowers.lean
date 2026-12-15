import ER.AltWiring

/-!
# The alternating power equations

The two variables on a slot are ordered by their parity. This keeps the
same X and Y wires at each face even when the terminal coordinate is X.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open MvPolynomial

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)

def powers (k : Type) [Field k] (r : ℕ → ℕ) (i : Fin m) : MvPolynomial (Fin 2) k :=
  let j := (D.e i).val.1.2
  if j % 2 = 0 then X 0 + X 1 ^ r j else X 1 + X 0 ^ r j

variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {r : ℕ → ℕ}

/-- Both derivatives are nonzero away from the coordinate axes. -/
theorem powers_partial (hr : ∀ i < L, 2 ≤ r i) (i : Fin m) (z : Fin 2 → E)
    (hz : ∀ j, z j ≠ 0) (j : Fin 2) : aeval z (pderiv j (D.powers k r i)) ≠ 0 := by
  have hp : 0 < r (D.e i).val.1.2 :=
    lt_of_lt_of_le (by decide) (hr _ (mem_gates.mp (D.e i).property).2.1)
  have hn : (r (D.e i).val.1.2 : k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hne : (r (D.e i).val.1.2 : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero_iff _ (algebraMap k E).injective).mpr hn
  unfold powers
  dsimp only
  split <;> fin_cases j <;>
    simp [hz,hne]

end ER.Alternating.Grid.Layout
