import ER.RowPoint

/-!
# Weighted local coordinates along an alternating path

Separating a first-coordinate increment by a divided difference and
factoring the Taylor series of the fixed row give an exact polynomial
after extracting the common parameter power. The two scale factors
normalize its special fiber to the sum of a linear term and a power.
-/

noncomputable section

namespace ER.Separated

open MvPolynomial

variable {k : Type} [Field k]

namespace AltTaylor

/-- The first divided difference on a fixed row is a bivariate polynomial
whose restriction to the row is the first partial derivative. -/
theorem divided (F : Biv k) (x y : k) :
    ∃ G : Biv k, eval ![x,y] G = eval ![x,y] (pderiv 0 F) ∧
      ∀ (E : Type) [Field E] [Algebra k E] (z v : E),
        aeval ![algebraMap k E x + z,v] F = aeval ![algebraMap k E x,v] F +
          z * aeval ![algebraMap k E x + z,v] G := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by intros; simp⟩
  | add F H hF hH =>
    obtain ⟨G,hG,hg⟩ := hF
    obtain ⟨J,hJ,hj⟩ := hH
    refine ⟨G + J, by simp [hG,hJ], ?_⟩
    intro E _ _ z v
    simp only [map_add, hg E z v, hj E z v]
    ring
  | mul_X F i hF =>
    obtain ⟨G,hG,hg⟩ := hF
    fin_cases i
    · refine ⟨F + C x * G, ?_, ?_⟩
      · simp [hG]
      · intro E _ _ z v
        simp [hg E z v]
        ring
    · refine ⟨G * X 1, ?_, ?_⟩
      · simp [hG,mul_comm]
      · intro E _ _ z v
        simp [hg E z v]
        ring

/-- Factoring the row increment leaves its first nonzero coefficient
as the constant term of the quotient. -/
theorem row_increment {F : Biv k} {x y : k} {r : ℕ} (hr : 2 ≤ r)
    (hlo : ∀ j, 0 < j → j < r → (Polynomial.taylor y (specializeY F x)).coeff j = 0) :
    ∃ Q : Polynomial k, Q.eval 0 = (Polynomial.taylor y (specializeY F x)).coeff r ∧
      ∀ (E : Type) [Field E] [Algebra k E] (v : E),
        aeval ![algebraMap k E x,algebraMap k E y + v] F =
          algebraMap k E (eval ![x,y] F) + v ^ r * Polynomial.aeval v Q := by
  let T := Polynomial.taylor y (specializeY F x)
  have hT : T.coeff 0 = eval ![x,y] F := by
    unfold T
    rw [Polynomial.taylor_coeff_zero, eval_specializeY, aeval_eq_eval]
  have hd : Polynomial.X ^ r ∣ T - Polynomial.C (eval ![x,y] F) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_C]
    by_cases hj' : j = 0
    · simp [hj',hT]
    · rw [ite_eq_right hj', sub_zero]
      exact hlo j (Nat.pos_of_ne_zero hj') hj
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q, ?_, ?_⟩
  · have he := congrArg (fun p : Polynomial k => p.coeff r) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (show r ≠ 0 by omega),
      sub_zero, Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero] at he
    exact he.symm
  · intro E _ _ v
    have he := congrArg (Polynomial.aeval v) hQ
    unfold T at he
    rw [map_sub, Polynomial.taylor_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, add_comm v, aeval_specializeY, Polynomial.aeval_C,
      map_mul, map_pow, Polynomial.aeval_X] at he
    exact (sub_eq_iff_eq_add'.mp he)

abbrev RingPoly (k : Type) [Field k] := MvPolynomial (Fin 2) (Polynomial k)

variable {E : Type} [Field E] [Algebra k E]

/-- Specialize the coefficient parameter and both formal coordinates. -/
def spec (t A U : E) : RingPoly k →ₐ[k] E where
  toRingHom := (eval ![A,U]).comp (MvPolynomial.map (Polynomial.aeval t).toRingHom)
  commutes' c := by
    simp [MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq]

theorem spec_X (t A U : E) (j : Fin 2) : spec (k := k) t A U (X j) = ![A,U] j := by
  simp [spec]

theorem spec_T (t A U : E) : spec (k := k) t A U (C Polynomial.X) = t := by
  simp [spec]

theorem spec_biv (t A U : E) (G : Biv k) (M N : RingPoly k) :
    spec t A U (aeval ![M,N] G) = aeval ![spec t A U M, spec t A U N] G := by
  have he : (spec t A U).comp (aeval ![M,N]) = aeval ![spec t A U M, spec t A U N] := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    fin_cases j <;> rfl
  exact DFunLike.congr_fun he G

theorem spec_uni (t A U : E) (Q : Polynomial k) (N : RingPoly k) :
    spec t A U (Polynomial.aeval N Q) = Polynomial.aeval (spec t A U N) Q := by
  have he : (spec t A U).comp (Polynomial.aeval N) = Polynomial.aeval (spec t A U N) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
  exact DFunLike.congr_fun he Q

/-- The normalized chart involves no division by the formal parameter. -/
def chart (G : Biv k) (Q : Polynomial k) (x y a b D : k) (r w : ℕ) : RingPoly k :=
  let i := algebraMap k (RingPoly k)
  let t : RingPoly k := C Polynomial.X
  let z := i a * t ^ (r*w) * X 0
  let v := i b * t ^ w * X 1
  i ((D*a)⁻¹) * (i a * X 0 * aeval ![i x + z, i y + v] G +
    i (b^r) * X 1 ^ r * Polynomial.aeval v Q)

theorem spec_chart (G : Biv k) (Q : Polynomial k) (x y a b D : k) (r w : ℕ) (t A U : E) :
    spec t A U (chart G Q x y a b D r w) =
      algebraMap k E ((D*a)⁻¹) *
        (algebraMap k E a * A *
          aeval ![algebraMap k E x + algebraMap k E a*t^(r*w)*A,
            algebraMap k E y + algebraMap k E b*t^w*U] G +
          algebraMap k E (b^r) * U^r * Polynomial.aeval (algebraMap k E b*t^w*U) Q) := by
  simp only [chart, map_mul, map_add, map_pow, spec_biv, spec_uni, spec_X, spec_T,
    AlgHom.commutes]
  rfl

theorem chart_zero [CharZero k] (G : Biv k) (Q : Polynomial k) {x y a b D : k}
    {r w : ℕ} (hr : 2 ≤ r) (hw : 0 < w) (hD : D * a ≠ 0)
    (hG : eval ![x,y] G = D) (hQ : Q.eval 0 * b^r = D * a) :
    MvPolynomial.map (Polynomial.evalRingHom (0:k)) (chart G Q x y a b D r w) =
      X 0 + X 1 ^ r := by
  apply MvPolynomial.funext
  intro z
  let A := z 0
  let U := z 1
  have hz : z = ![A,U] := by funext i; fin_cases i <;> rfl
  rw [hz, ← Polynomial.coe_aeval_eq_evalRingHom]
  change spec 0 A U (chart G Q x y a b D r w) = _
  have hpow : r * w ≠ 0 := Nat.mul_ne_zero (by omega) hw.ne'
  rw [spec_chart]
  simp only [zero_pow hpow, zero_pow hw.ne', mul_zero, zero_mul, add_zero,
    Algebra.algebraMap_self_apply, aeval_eq_eval, Polynomial.coe_aeval_eq_eval, hG,
    map_add, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show a * A * D + b^r * U^r * Q.eval 0 = D*a * (A + U^r) by
    calc
      _ = D*a*A + Q.eval 0*b^r*U^r := by ring
      _ = _ := by rw [hQ]; ring]
  exact inv_mul_cancel_left₀ hD _

end AltTaylor

open AltTaylor

/-- A critical gate admits a polynomial deformation with special fiber
`A + U ^ r`. Equality in the deformed coordinates gives equality for
the original polynomial over every extension of the coefficient field. -/
theorem alt_taylor [CharZero k] {F : Biv k} {x y a b : k} {r w : ℕ}
    (hr : 2 ≤ r) (hw : 0 < w) (ha : a ≠ 0) (_hb : b ≠ 0)
    (hd : eval ![x,y] (pderiv 0 F) ≠ 0)
    (hlo : ∀ j, 0 < j → j < r → (Polynomial.taylor y (specializeY F x)).coeff j = 0)
    (hscale : (Polynomial.taylor y (specializeY F x)).coeff r * b^r =
      eval ![x,y] (pderiv 0 F) * a) :
    ∃ P : MvPolynomial (Fin 2) (Polynomial k),
      MvPolynomial.map (Polynomial.evalRingHom (0:k)) P = X 0 + X 1 ^ r ∧
      ∀ (E : Type) [Field E] [Algebra k E] (t A U B V : E), t ≠ 0 →
        eval ![A,U] (P.map (Polynomial.aeval t).toRingHom) =
          eval ![B,V] (P.map (Polynomial.aeval t).toRingHom) →
        aeval ![algebraMap k E x + algebraMap k E a*t^(r*w)*A,
          algebraMap k E y + algebraMap k E b*t^w*U] F =
          aeval ![algebraMap k E x + algebraMap k E a*t^(r*w)*B,
            algebraMap k E y + algebraMap k E b*t^w*V] F := by
  let D := eval ![x,y] (pderiv 0 F)
  have hD : D * a ≠ 0 := mul_ne_zero hd ha
  obtain ⟨G,hG,hg⟩ := divided F x y
  obtain ⟨Q,hQ,hq⟩ := row_increment hr hlo
  let P := chart G Q x y a b D r w
  refine ⟨P, chart_zero G Q hr hw hD hG (hQ ▸ hscale), ?_⟩
  intro E _ _ t A U B V _ he
  change spec t A U P = spec t B V P at he
  have heval (Z W : E) :
      aeval ![algebraMap k E x + algebraMap k E a*t^(r*w)*Z,
        algebraMap k E y + algebraMap k E b*t^w*W] F =
        algebraMap k E (eval ![x,y] F) +
          t^(r*w) * (algebraMap k E (D*a) * spec t Z W P) := by
    unfold P
    rw [hg E, hq E, spec_chart, ← mul_assoc (algebraMap k E (D*a)),
      ← map_mul, mul_inv_cancel₀ hD, map_one, one_mul, mul_pow, mul_pow, map_pow,
      ← pow_mul, Nat.mul_comm w r]
    ring
  rw [heval, heval, he]

end ER.Separated
