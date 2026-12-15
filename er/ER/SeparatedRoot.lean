import ER.SeparatedMixed

/-!
# A root over a transcendental first coordinate

Regard the equation as a polynomial in Y over K[X] and evaluate only its
coefficients at x. For x transcendental this coefficient map is injective,
so the Y-degree is preserved. Positive degree supplies a root over an
algebraically closed field. Degree zero and a root force the equation to
vanish identically.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L]

noncomputable def specializeY (P : Biv K) (x : L) : L[X] :=
  (row (flip P)).map (aeval x).toRingHom

theorem eval_specializeY (P : Biv K) (x y : L) :
    (specializeY P x).eval y = MvPolynomial.aeval ![x,y] P := by
  unfold specializeY
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.map_mul, eval_mul, hP]
    fin_cases i <;> simp

theorem specializeY_degree (P : Biv K) {x : L} (hx : Transcendental K x) :
    (specializeY P x).natDegree = dx (flip P) :=
  natDegree_map_eq_of_injective (f := (aeval x).toRingHom)
    (transcendental_iff_injective.mp hx) _

variable [CharZero K] {P : Biv K}

/-- No nonzero equation over K becomes identically zero at such an x. -/
theorem specializeY_injective {x : L} (hx : Transcendental K x) :
    Function.Injective (fun Q : Biv K => specializeY Q x) := by
  intro F G he
  apply flip_injective
  apply row_injective
  exact Polynomial.map_injective (aeval x).toRingHom (transcendental_iff_injective.mp hx) he

/-- A mixed polynomial depends on Y, even after choosing x. -/
theorem exists_y [IsAlgClosed L] (hp : Mixed P) {x : L} (hx : Transcendental K x) :
    ∃ y : L, MvPolynomial.aeval ![x,y] P = 0 := by
  have hP : pderiv 0 (flip P) ≠ 0 := by
    rw [flip_Xderiv]
    exact fun he => hp.2 (flip_injective (he.trans (map_zero flip).symm))
  have hd : 0 < (specializeY P x).natDegree := by
    rw [specializeY_degree P hx]
    exact dx_pos hP
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨y, by rw [← eval_specializeY]; exact hy⟩

/-- With Y-degree zero, a root over transcendental x implies P = 0. -/
theorem zeroPureY {x y : L} (hx : Transcendental K x)
    (hz : MvPolynomial.aeval ![x,y] P = 0) (hd : dx (flip P) = 0) : P = 0 := by
  have he := eq_C_of_natDegree_eq_zero ((specializeY_degree P hx).trans hd)
  rw [← eval_specializeY, he, eval_C] at hz
  apply specializeY_injective hx
  change specializeY P x = specializeY (0 : Biv K) x
  rw [he, hz, map_zero]
  simp [specializeY]

end ER.Separated

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Specialization of the X-coordinate commutes with differentiation in Y. -/
theorem derivative_specializeY (F : Biv K) (x : L) :
    derivative (specializeY F x) = specializeY (pderiv 1 F) x := by
  unfold specializeY
  rw [derivative_map, ← row_dx, flip_Xderiv]

theorem aeval_yp_ext (Q : K[X]) (x y : L) :
    MvPolynomial.aeval ![x,y] (yp Q) = aeval y Q := by
  induction Q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | monomial n a _ => simp

/-- A generic point of a mixed equation has transcendental Y-coordinate:
any polynomial relation on Y would contradict the positive X-degree of P. -/
theorem y_transcendental [CharZero K] {P : Biv K} (hp : Mixed P) {x y : L}
    (hgate : ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 → P ∣ Q) :
    Transcendental K y := by
  rw [transcendental_iff_injective]
  intro f g he
  by_contra h
  have hz : MvPolynomial.aeval ![x,y] (yp (f-g)) = 0 := by
    rw [aeval_yp_ext, map_sub, he, sub_self]
  obtain ⟨R, hR⟩ := hgate _ hz
  have hh := yp_ne (sub_ne_zero.mpr h)
  rw [hR] at hh
  have hy : (yp (f-g)).degreeOf 0 = 0 := by
    apply degree_zero_of_pderiv_zero
    rw [yp, partial_outer, MvPolynomial.pderiv_X_of_ne one_ne_zero, mul_zero]
  rw [hR, MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at hy
  have hlt := pderiv_degree_lt 0 hp.1
  omega

end ER.Separated
