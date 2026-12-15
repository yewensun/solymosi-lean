import ER.RectCharge

/-!
# Recovering a rectangular history from the boundary and the gate levels

Sweep from left to right. In each column the horizontal inputs determine
the vertical inputs up to algebraic extension. The latter, together with
the bottom pin, give every vertical output. Now the same levels determine
all the horizontal outputs up to algebraic extension.
-/

namespace ER

open IntermediateField
open MvPolynomial (aeval)

variable {k E : Type} [Field k] [Field E] [Algebra k E]

namespace Program

/-- The common value on the two slots of each gate. -/
noncomputable def levels {a b m : ℕ} (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) : Fin m → E :=
  fun i => aeval (g.pairAt z i true) H

theorem levels_eq {a b m : ℕ} (g : Program a b m) {H : MvPolynomial (Fin 2) k}
    {z : Fin (size a b m) → E} (hc : g.CutCompatible H z) (i : Fin m) (u : Bool) :
    g.levels H z i = aeval (g.pairAt z i u) H := by
  cases u
  · rw [levels, g.pairAt_eq hc, g.pairAt_eq hc]
    exact (hc i).2
  rfl

end Program

namespace Rect

open Program

variable {n : ℕ} [NeZero n] {z : Fin (Size n) → E} {H : MvPolynomial (Fin 2) k}

/-- The relative function field of a generic rectangular history is
algebraic over the field of its gate levels and its exterior coordinates. -/
theorem algebraic_over_levels (hH : ∀ i, H.degreeOf i ≠ 0)
    (hc : (program n).CutCompatible H z)
    (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (ht : adjoin k (Set.range z) = ⊤) :
    Algebra.IsAlgebraic (adjoin (boundaryField k z) (Set.range ((program n).levels H z))) E := by
  let B := boundaryField k z
  let L := adjoin B (Set.range ((program n).levels H z))
  let T := ((algebraicClosure L E).restrictScalars B).restrictScalars k
  have base (x : E) (hx : x ∈ L) : x ∈ T :=
    (algebraicClosure L E).algebraMap_mem (⟨x,hx⟩ : L)
  have pin (x : E) (hx : x ∈ B) : x ∈ T := base x (L.algebraMap_mem (⟨x,hx⟩ : B))
  have closed {x : E} (ha : IsAlgebraic T x) : x ∈ T := by
    change IsAlgebraic (algebraicClosure L E) x at ha
    exact mem_algebraicClosure_iff.mpr (ha.restrictScalars L)
  have level (i j : Fin n) : aeval ![X z i j.castSucc, Y z i.castSucc j] H ∈ T := by
    rw [← pair_in hc i j]
    exact base _ (subset_adjoin _ _ (Set.mem_range_self (time i j)))
  have column (j : Fin n) (hx : ∀ i, X z i j.castSucc ∈ T) (i : Fin (n+1)) :
      Y z i j ∈ T := by
    cases i using Fin.lastCases with
    | last => exact pin _ (y_bottom_mem hc j)
    | cast i =>
      exact closed (algebraic_of_level (hH 1) (x_transcendental hp i j.castSucc) T
        (hx i) (level i j))
  have hx (j : Fin (n+1)) : ∀ i, X z i j ∈ T := by
    induction j using Fin.induction with
    | zero => exact fun i => pin _ (x_left_mem z i)
    | succ j ih =>
      intro i
      apply closed
      apply algebraic_of_level_left (hH 0) (y_transcendental hc (hH 1) hp i.succ j) T
        (column j ih i.succ)
      rw [← equation hc i j]
      exact level i j
  have hs : adjoin k (Set.range z) ≤ T := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨q,rfl⟩
    rcases coordinate hc q with ⟨i,j,hij⟩ | ⟨i,j,hij⟩
    · exact hij ▸ hx j i
    · exact hij ▸ column j (hx j.castSucc) i
  rw [ht] at hs
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hs (mem_top (x := x)))⟩

end Rect

end ER
