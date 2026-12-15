import ER.AffineFamily
import ER.FormIData

/-!
# Algebraic degeneration of the first row family

At the prepared center take the orders a, b, d of the three univariate
polynomials. After the coordinate changes the two terms in the binomial
have order d, so the parameter exponent removed from the output is a + e d.
The remaining factors give a polynomial family over the original field.
Its special fiber is normalized by the leading coefficients at the center.
-/

noncomputable section

namespace ER.FormILimit

open Polynomial ER.Separated

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem factor (P : k[X]) (hp : P ≠ 0) (α : k) :
    ∃ Q : k[X], Q.eval α ≠ 0 ∧ P = (X - C α) ^ P.rootMultiplicity α * Q := by
  obtain ⟨Q, hQ, h0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp α
  exact ⟨Q, by rwa [dvd_iff_isRoot, IsRoot.def] at h0, hQ⟩

/-- Substitute α + tY in a polynomial over k. -/
private def translated (α : k) : k[X] →ₐ[k] MvPolynomial (Fin 2) (Polynomial k) :=
  aeval (MvPolynomial.C (C α) + MvPolynomial.C X * MvPolynomial.X 1)

private theorem translated_zero (α : k) (P : k[X]) :
    MvPolynomial.map (evalRingHom (0 : k)) (translated α P) = MvPolynomial.C (P.eval α) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [translated,aeval_C,IsScalarTower.algebraMap_apply k (Polynomial k)
      (MvPolynomial (Fin 2) (Polynomial k)),Polynomial.algebraMap_eq,
      ← MvPolynomial.C_eq_algebraMap,MvPolynomial.map_C,coe_evalRingHom,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,eval_add,map_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,ih]
    simp [translated]

private theorem translated_eval (α : k) (P : k[X]) (t x y : L) :
    MvPolynomial.eval ![x,y]
      (MvPolynomial.map (Polynomial.aeval t).toRingHom (translated α P)) =
    Polynomial.aeval (algebraMap k L α + t * y) P := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [translated,aeval_C,IsScalarTower.algebraMap_apply k (Polynomial k)
      (MvPolynomial (Fin 2) (Polynomial k)),Polynomial.algebraMap_eq,
      ← MvPolynomial.C_eq_algebraMap]
    simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,map_mul,ih]
    simp [translated]

private theorem yp_eval (P : k[X]) (x y : L) :
    MvPolynomial.aeval ![x,y] (yp P) = Polynomial.aeval y P := by
  rw [yp,← Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X]
  rfl

private theorem scaled_factor {α : k} {n : ℕ} {P Q : k[X]}
    (he : P = (X - C α) ^ n * Q) (t y : L) :
    Polynomial.aeval (algebraMap k L α + t * y) P =
      t^n * y^n * Polynomial.aeval (algebraMap k L α + t * y) Q := by
  rw [he,map_mul,map_pow,map_sub,aeval_X,aeval_C,add_sub_cancel_left,mul_pow]

private def family (a b d e : ℕ) (α : k) (A U V : k[X]) :
    MvPolynomial (Fin 2) (Polynomial k) :=
  let x : MvPolynomial (Fin 2) (Polynomial k) := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) (Polynomial k) := MvPolynomial.X 1
  MvPolynomial.C (C (A.eval α)⁻¹) * (y^a * translated α A) *
    (MvPolynomial.C (C (V.eval α)⁻¹) *
      (y^b * translated α U * x + y^d * translated α V)) ^ e


private theorem family_zero (a b d e : ℕ) (α : k) (A U V : k[X])
    (ha : A.eval α ≠ 0) (hv : V.eval α ≠ 0) :
    MvPolynomial.map (evalRingHom (0 : k)) (family a b d e α A U V) =
      initial a b d e (-(U.eval α) / V.eval α) := by
  have ha' : MvPolynomial.C (A.eval α)⁻¹ * MvPolynomial.C (A.eval α) =
      (1 : MvPolynomial (Fin 2) k) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  have hv' : MvPolynomial.C (V.eval α)⁻¹ * MvPolynomial.C (V.eval α) =
      (1 : MvPolynomial (Fin 2) k) := by rw [← map_mul,inv_mul_cancel₀ hv,map_one]
  simp only [family,initial,MvPolynomial.map_C,MvPolynomial.map_X,map_mul,map_add,map_pow,
    translated_zero,coe_evalRingHom,eval_C,div_eq_mul_inv,map_neg]
  rw [mul_left_comm _ (_ ^ a),ha',mul_one,mul_add,
    mul_left_comm (MvPolynomial.C (V.eval α)⁻¹) (_ ^ d),hv',mul_one]
  ring

private theorem family_eval (a b d e : ℕ) (α : k) (A U V : k[X]) (t x y : L) :
    MvPolynomial.eval ![x,y]
      (MvPolynomial.map (Polynomial.aeval t).toRingHom (family a b d e α A U V)) =
    algebraMap k L (A.eval α)⁻¹ * (y^a * aeval (algebraMap k L α + t*y) A) *
      (algebraMap k L (V.eval α)⁻¹ *
        (y^b * aeval (algebraMap k L α + t*y) U * x +
         y^d * aeval (algebraMap k L α + t*y) V))^e := by
  simp only [family,map_mul,map_add,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,
    translated_eval,MvPolynomial.eval_C,MvPolynomial.eval_X]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
  rfl


/-- The signed weight occurs only at nonzero t. In particular a negative
weight never enters the expression defining the family over k[t]. -/
private theorem restore_scale (a b d e : ℕ) (t x y A U V a₀ v₀ ai vi : L)
    (ht : t ≠ 0) (ha : a₀ * ai = 1) (hv : v₀ * vi = 1) :
    (t^a * y^a * A) * ((t^b * y^b * U) * (t ^ ((d : ℤ) - b) * x) + t^d * y^d * V)^e =
      t ^ ((a + e*d : ℕ) : ℤ) * (a₀ * v₀^e) *
        (ai * (y^a * A) * (vi * (y^b * U * x + y^d * V))^e) := by
  have hpow : t^b * t ^ ((d : ℤ) - b) = t^d := by
    rw [zpow_sub₀ ht,zpow_natCast,zpow_natCast]
    field_simp
  let q := y^b * U * x + y^d * V
  have hi : (t^b * y^b * U) * (t ^ ((d : ℤ) - b) * x) + t^d * y^d * V =
      (t^d * v₀) * (vi * q) := by
    calc
      _ = (t^b * t ^ ((d : ℤ) - b)) * (y^b * U * x) + t^d * y^d * V := by ring
      _ = t^d * q := by rw [hpow]; unfold q; ring
      _ = _ := by rw [mul_assoc _ v₀,← mul_assoc v₀,hv,one_mul]
  have ho : y^a * A = a₀ * (ai * (y^a * A)) := by rw [← mul_assoc,ha,one_mul]
  rw [hi,mul_pow (t^d * v₀),mul_pow (t^d),zpow_natCast,pow_add,Nat.mul_comm e d,pow_mul]
  rw [mul_assoc (t^a) (y^a)]
  conv_lhs => rw [ho]
  unfold q
  ring


variable {W : MvPolynomial (Fin 2) k} {e : ℕ}

/-- A prepared row yields a regular family with the required two
positive endpoint heights. The input coordinates are transposed in W,
so the first coordinate carries the signed exponent. -/
theorem Prepared.degenerate (h : Prepared W e) :
    ∃ (P : MvPolynomial (Fin 2) (Polynomial k)) (a b d : ℕ) (c : k),
      Nonempty (AffineFamily W P) ∧
      MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P = initial a b d e c ∧
      c ≠ 0 ∧ 0 < e ∧ 0 < a + e*b ∧ 0 < a + e*d ∧ d ≠ b := by
  obtain ⟨A,ha,heA⟩ := factor h.A h.hA h.α
  obtain ⟨U,hu,heU⟩ := factor h.U h.hU h.α
  obtain ⟨V,hv,heV⟩ := factor h.V h.hV h.α
  let a := h.A.rootMultiplicity h.α
  let b := h.U.rootMultiplicity h.α
  let d := h.V.rootMultiplicity h.α
  let P := family a b d e h.α A U V
  refine ⟨P,a,b,d,-(U.eval h.α) / V.eval h.α,?_,family_zero a b d e h.α A U V ha hv,
    div_ne_zero (neg_ne_zero.mpr hu) hv,h.he,h.hB,h.hD,h.hs⟩
  refine ⟨⟨h.β,h.α,h.γ,A.eval h.α * (V.eval h.α)^e,(d : ℤ) - b,1,
    ((a + e*d : ℕ) : ℤ),mul_ne_zero ha (pow_ne_zero e hv),?_⟩⟩
  intro L _ _ t x y ht
  have hi (q : k) (hq : q ≠ 0) :
      algebraMap k L q * algebraMap k L q⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hq,map_one]
  unfold P
  conv_lhs => arg 2; rw [h.hW]
  rw [zpow_one,map_add,MvPolynomial.aeval_C,map_mul,map_pow,map_add,map_mul,
    map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,yp_eval,yp_eval,yp_eval,
    Matrix.cons_val_zero,add_sub_cancel_left,scaled_factor heA,scaled_factor heU,
    scaled_factor heV,family_eval,map_mul (algebraMap k L),map_pow (algebraMap k L)]
  exact congrArg (algebraMap k L h.γ + ·) (restore_scale a b d e t x y _ _ _ _ _ _ _
    ht (hi _ ha) (hi _ hv))

end ER.FormILimit
