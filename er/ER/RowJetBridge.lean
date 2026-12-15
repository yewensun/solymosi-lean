import ER.RowInterpolate
import ER.RowJetOrder

/-!
# From simultaneous interpolation to branchwise vanishing

The jet condition is indexed only by the critical points of the first
polynomial. A nonzero deficit forces such a point, and divisibility of m
by the degree factorial covers every positive root multiplicity.
-/

namespace ER.RowJet

open Polynomial ER.Separated ER.DiscreteOrder

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- The simultaneous jet conditions in the conclusion of `interpolate`. -/
def Jets (P Q : K[X]) (m : ℕ) (R : Biv K) : Prop :=
  ∀ a ∈ criticalPoints P, ∀ b ∈ fiber Q (P.eval a),
    let e := (P - C (P.eval a)).rootMultiplicity a
    let f := (Q - C (P.eval a)).rootMultiplicity b
    R ∈ jetIdeal P Q a b (m * deficit e f) (m * deficit e f / e)

variable {P Q : K[X]} {m p q : ℕ} {R : Biv K} {x y : E} {a b : K}

private theorem multiplicity_bounds (hp : P.natDegree ≠ 0) (a : K) :
    0 < (P - C (P.eval a)).rootMultiplicity a ∧
      (P - C (P.eval a)).rootMultiplicity a ≤ P.natDegree := by
  have hn := sub_C_nonzero hp (P.eval a)
  constructor
  · rw [rootMultiplicity_pos hn, IsRoot.def, eval_sub, eval_C, sub_self]
  · have h := natDegree_le_of_dvd ((P - C (P.eval a)).pow_rootMultiplicity_dvd a) hn
    rwa [natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_sub_C] at h

/-- Every integral branch at a matching pair satisfies the required
order bound, including branches away from the chosen critical fibers. -/
theorem Jets.order [CharZero K] (hj : Jets P Q m R)
    (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (hk : ∀ c : K, algebraMap K E c ∈ O) (hx : x ∈ O) (hy : y ∈ O)
    (heq : aeval x P = aeval y Q) (hR : MvPolynomial.aeval ![x,y] R ≠ 0)
    (hp' : P.natDegree ≠ 0) (hq' : Q.natDegree ≠ 0) (hab : P.eval a = Q.eval b)
    (hp : 0 < p) (hq : 0 < q)
    (hbal : (P - C (P.eval a)).rootMultiplicity a * p =
      (Q - C (Q.eval b)).rootMultiplicity b * q)
    (hdiv : P.natDegree.factorial ∣ m)
    (wx : w O (x - algebraMap K E a) = -(p:ℤ))
    (wy : w O (y - algebraMap K E b) = -(q:ℤ)) :
    w O (MvPolynomial.aeval ![x,y] R) ≤
      -(m:ℤ) * (((P - C (P.eval a)).rootMultiplicity a : ℤ)*p - p - q + 1) := by
  obtain ⟨he,hle⟩ := multiplicity_bounds hp' a
  have hf := (multiplicity_bounds hq' b).1
  have hd := (Nat.dvd_factorial he hle).trans hdiv
  apply deficit_order O hk hx hy heq hR he hf hp hq hbal hd wx wy
  intro hδ
  have hc := ((one_lt_rootMultiplicity_iff_isRoot (sub_C_nonzero hp' (P.eval a))).mp
    (one_lt_of_deficit he hδ)).2
  rw [derivative_sub,derivative_C,sub_zero] at hc
  have ht := hj a ((mem_criticalPoints hp').mpr hc) b ((mem_fiber hq').mpr hab.symm)
  dsimp only at ht
  rw [← hab]
  exact ht

end ER.RowJet
