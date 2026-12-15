import ER.FormIIData
import ER.GenericOrientation

/-!
# Preparation of the two-root degeneration

A constant ratio of the two coefficient polynomials would make the whole
expression multiplicative. Thus when their degrees agree, subtracting the
limiting ratio leaves a nonzero polynomial of strictly smaller degree.
-/
namespace ER.FormIILimit

open Polynomial Separated

variable {k : Type} [Field k] {H W : Biv k}

private theorem nonconstant_ratio {γ κ u v : k} {R D P : k[X]} {m n : ℕ}
    (hs : ¬ SpecialOver H)
    (hf : H = MvPolynomial.C κ + xp R * lineFactor γ u D P ^ m * lineFactor γ v D P ^ n)
    (c : k) : P ≠ C c * D := by
  intro hp
  apply hs
  right
  refine ⟨C κ + X, R * D ^ m * D ^ n,
    (X - C γ - C (u*c)) ^ m * (X - C γ - C (v*c)) ^ n, ?_⟩
  intro x y
  have he (w : k) : MvPolynomial.eval ![x,y] (lineFactor γ w D P) =
      D.eval x * (y - γ - w*c) := by
    simp [lineFactor, hp]
    ring
  rw [hf, map_add, map_mul, map_mul, map_pow, map_pow, he, he]
  simp [mul_pow]
  ring

/-- The signed constants are a and −b, with multiplicities scaled by
the exponent of the extracted row. -/
theorem prepare [CharZero k] (hs : ¬ SpecialOver H) (hf : FormII H) :
    Nonempty (Prepared (flipOver H)) := by
  obtain ⟨r,a,b,κ,γ,R,D,P,hr,ha,hb,hab,hcop,hR,hD,hP,_,hp,hf⟩ := hf
  refine ⟨⟨R,D,P,γ,κ,a,-(b:k),r*a,r*b,hR,hD,hP,Nat.cast_ne_zero.mpr ha.ne',
    neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hb.ne'),?_,Nat.mul_pos hr ha,Nat.mul_pos hr hb,
    ?_,?_,?_,nonconstant_ratio hs hf,?_⟩⟩
  · intro he
    have h : ((a + b : ℕ) : k) = 0 := by rw [Nat.cast_add, he, neg_add_cancel]
    exact Nat.cast_ne_zero.mpr (by omega : a+b ≠ 0) h
  · intro he
    have h := Nat.eq_of_mul_eq_mul_left hr he
    rw [h, Nat.coprime_self] at hcop
    omega
  · push_cast
    ring
  · rw [natDegree_mul hR (pow_ne_zero _ hP), natDegree_pow, Nat.mul_add] at hp
    exact Nat.pos_of_ne_zero hp
  · change Separated.flip H = _
    rw [hf]
    simp only [lineFactor, map_add, map_mul, map_pow, map_sub, flip_C, flip_xp, flip_X₁]

/-- Subtracting the value of the ratio at infinity cancels the leading term. -/
theorem Prepared.residual (h : Prepared W) (he : h.P.natDegree = h.D.natDegree) :
    ∃ (c : k) (U : k[X]), c ≠ 0 ∧ U ≠ 0 ∧ U = h.P - C c * h.D ∧
      U.natDegree < h.D.natDegree := by
  let c := h.P.leadingCoeff / h.D.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr h.hP) (leadingCoeff_ne_zero.mpr h.hD)
  have hu : h.P - C c * h.D ≠ 0 := sub_ne_zero.mpr (h.hnc c)
  refine ⟨c,_,hc,hu,rfl,?_⟩
  have hcd : C c * h.D ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) h.hD
  have hd : h.P.degree = (C c * h.D).degree := by
    rw [degree_eq_natDegree h.hP, degree_eq_natDegree hcd, natDegree_C_mul hc, he]
  have hl : h.P.leadingCoeff = (C c * h.D).leadingCoeff := by
    unfold c
    rw [leadingCoeff_mul, leadingCoeff_C,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr h.hD)]
  have hlt := degree_sub_lt_left hd h.hP hl
  rw [degree_eq_natDegree hu, degree_eq_natDegree h.hP, he] at hlt
  exact_mod_cast hlt

end ER.FormIILimit
