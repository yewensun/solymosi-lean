import ER.SeparatedMixed

/-!
# Moving critical values on a mixed curve

Suppose (x,y) is generic on P=0. If F has a vanishing i-partial there
and P has a nonzero i-partial, an algebraic value of F would force every
partial of F to vanish. The proof differentiates the minimal polynomial
of the putative algebraic value and uses separability in characteristic zero.
-/

namespace ER.Separated

open MvPolynomial (pderiv)
open Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
  {P F : Biv K} {x y : L}

omit [CharZero K] in
/-- The formal derivative of a polynomial in its active direction has
strictly smaller degree, so it is nonzero at the generic point. -/
private theorem partial_nonvanishing
    (hgen : ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 ↔ P ∣ Q)
    {i : Fin 2} (hi : pderiv i P ≠ 0) :
    MvPolynomial.aeval ![x,y] (pderiv i P) ≠ 0 := by
  intro hz
  obtain ⟨Q, hQ⟩ := (hgen _).mp hz
  have hd := pderiv_degree_lt i hi
  rw [hQ] at hi hd
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)] at hd
  omega

/-- The minimal polynomial, if it existed, would give a multiple of P.
Its quotient vanishes on the curve by the i-partial identity. The j-partial
identity would then contradict separability. -/
theorem value_transcendental_of_partial {i j : Fin 2} (hi : pderiv i P ≠ 0)
    (hgen : ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 ↔ P ∣ Q)
    (hFi : P ∣ pderiv i F) (hFj : ¬ P ∣ pderiv j F) :
    Transcendental K (MvPolynomial.aeval ![x,y] F) := by
  let e : Biv K →ₐ[K] L := MvPolynomial.aeval ![x,y]
  change ¬ IsAlgebraic K (e F)
  intro halg
  let M := minpoly K (e F)
  have hM : aeval (e F) M = 0 := minpoly.aeval K (e F)
  have hsep : M.Separable := (minpoly.irreducible halg.isIntegral).separable
  have hnonzero : e (aeval F (derivative M)) ≠ 0 := by
    rw [← aeval_algHom_apply]
    exact hsep.aeval_derivative_ne_zero hM
  have hvanish : e (aeval F M) = 0 := by
    rw [← aeval_algHom_apply]
    exact hM
  obtain ⟨R, hR⟩ := (hgen _).mp hvanish
  have hP : e P = 0 := (hgen _).mpr (dvd_refl _)
  have identity (k : Fin 2) :
      e (aeval F (derivative M)) * e (pderiv k F) = e (pderiv k P) * e R := by
    have he := congrArg (pderiv k) hR
    rw [partial_outer, MvPolynomial.pderiv_mul] at he
    simpa only [map_mul, map_add, hP, zero_mul, add_zero] using congrArg e he
  have hRi := identity i
  have hzero : e (pderiv i F) = 0 := (hgen _).mpr hFi
  rw [hzero, mul_zero] at hRi
  have hz : e R = 0 :=
    (mul_eq_zero.mp hRi.symm).resolve_left (partial_nonvanishing hgen hi)
  have hRj := identity j
  rw [hz, mul_zero] at hRj
  exact hFj ((hgen _).mp ((mul_eq_zero.mp hRj).resolve_left hnonzero))

/-- A mixed factor occurring only in the y-partial gives a moving critical
value at every generic point of the curve. -/
theorem value_transcendental (hm : Mixed P)
    (hgen : ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 ↔ P ∣ Q)
    (hy : P ∣ pderiv 1 F) (hx : ¬ P ∣ pderiv 0 F) :
    Transcendental K (MvPolynomial.aeval ![x,y] F) :=
  value_transcendental_of_partial hm.2 hgen hy hx

/-- The corresponding assertion in the other orientation. -/
theorem value_transcendental_flip (hm : Mixed P)
    (hgen : ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 ↔ P ∣ Q)
    (hx : P ∣ pderiv 0 F) (hy : ¬ P ∣ pderiv 1 F) :
    Transcendental K (MvPolynomial.aeval ![x,y] F) :=
  value_transcendental_of_partial hm.1 hgen hx hy

/-- In particular both projections of a generic mixed point are transcendental.
Apply the two preceding statements to the individual coordinate polynomials. -/
theorem coordinates_transcendental (hm : Mixed P)
    (hgen : ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 ↔ P ∣ Q) :
    Transcendental K x ∧ Transcendental K y := by
  have h1 : ¬ P ∣ 1 := by
    rw [← hgen 1, map_one]
    exact one_ne_zero
  have hx := value_transcendental (F := MvPolynomial.X 0) hm hgen
    (by rw [MvPolynomial.pderiv_X_of_ne zero_ne_one]; exact dvd_zero _)
    (by rw [MvPolynomial.pderiv_X_self]; exact h1)
  have hy := value_transcendental_flip (F := MvPolynomial.X 1) hm hgen
    (by rw [MvPolynomial.pderiv_X_of_ne one_ne_zero]; exact dvd_zero _)
    (by rw [MvPolynomial.pderiv_X_self]; exact h1)
  simpa only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] using And.intro hx hy

end ER.Separated
