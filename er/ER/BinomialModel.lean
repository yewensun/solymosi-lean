import Mathlib
import ER.OneValuation
import ER.DiscreteOrder

/-!
# A polynomial with one binomial factor on the torus

The signed slope allows either orientation of the exponent of the second
coordinate. The polynomial identity is needed only on nonzero pairs.
-/

namespace ER.OneRoot

open ER.DiscreteOrder

variable {k : Type} [Field k]

structure Model (H : MvPolynomial (Fin 2) k) (e : ℕ) (B s : ℤ) (c : k) : Prop where
  he : 0 < e
  hB : 0 < B
  hb : 0 < B + (e : ℤ) * s
  hs : s ≠ 0
  hc : c ≠ 0
  degree : ∀ i, H.degreeOf i ≠ 0
  eqn : ∀ {E : Type} [Field E] [Algebra k E] (x y : E), x ≠ 0 → y ≠ 0 →
    MvPolynomial.aeval ![x,y] H = Valued.binomial 1 (e : ℤ) B s (algebraMap k E c) x y

variable {E : Type} [Field E]

/-- The positive part of the monomial weight and the excess of its
difference from the distinguished constant. -/
noncomputable def slotCost (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (s : ℤ) (c x y : E) : ℤ :=
  max (w O (Valued.monomial 1 s x y)) 0 +
    Valued.excess (normalized O) c (Valued.monomial 1 s x y)

variable [Algebra k E] {H : MvPolynomial (Fin 2) k} {e : ℕ} {B s : ℤ} {c : k} {x : Fin 2 → E}

theorem Model.ne_zero (h : Model H e B s c) : H ≠ 0 := by
  intro hz
  exact h.degree 0 (by rw [hz, MvPolynomial.degreeOf_zero])

theorem Model.eval (h : Model H e B s c) (hx : AlgebraicIndependent k x) :
    MvPolynomial.aeval x H =
      Valued.binomial 1 (e : ℤ) B s (algebraMap k E c) (x 0) (x 1) := by
  have he : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  exact (congrArg (fun u => MvPolynomial.aeval u H) he.symm).trans
    (h.eqn _ _ (hx.transcendental 0).ne_zero (hx.transcendental 1).ne_zero)

theorem Model.nonzero (h : Model H e B s c) (hx : AlgebraicIndependent k x) :
    Valued.binomial 1 (e : ℤ) B s (algebraMap k E c) (x 0) (x 1) ≠ 0 := by
  rw [← h.eval hx]
  exact (map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hx)).mpr h.ne_zero

end ER.OneRoot
