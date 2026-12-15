import ER.AffineFamily
import ER.FormIIData

/-!
# A polynomial family at infinity for Form II

Homogenize the three univariate polynomials in the variable t.
When the two degrees are equal we first subtract the limiting ratio
c from the rational function. Then U = P − cD has smaller degree,
and j is the resulting drop. The choice c = j = 0 handles unequal degrees.
All identities hold over arbitrary field extensions.
-/

noncomputable section

namespace ER.FormIILimit

open Polynomial ER.Separated

variable {k L : Type} [Field k] [Field L] [Algebra k L]

abbrev Family (k : Type) [Field k] := MvPolynomial (Fin 2) (Polynomial k)

/-- Evaluate the parameter first, then the two spatial variables. -/
def atParam (t x y : L) : Family k →+* L :=
  (MvPolynomial.eval ![x,y]).comp (MvPolynomial.map (Polynomial.aeval t).toRingHom)

@[simp] theorem atParam_C (t x y : L) (P : k[X]) :
    atParam t x y (MvPolynomial.C P) = aeval t P := by
  rw [atParam,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C]
  rfl

@[simp] theorem atParam_X₀ (t x y : L) :
    atParam (k := k) t x y (MvPolynomial.X 0) = x := by
  simp [atParam]

@[simp] theorem atParam_X₁ (t x y : L) :
    atParam (k := k) t x y (MvPolynomial.X 1) = y := by
  simp [atParam]

/-- Homogenization in the second spatial variable and t. -/
def hom (P : k[X]) : Family k :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    MvPolynomial.C (C (P.coeff i) * X^(P.natDegree - i)) * MvPolynomial.X 1 ^ i

theorem hom_zero (P : k[X]) (x y : k) :
    atParam 0 x y (hom P) = P.leadingCoeff * y^P.natDegree := by
  rw [hom,map_sum,
    Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro i hi hn
    have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn
    simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']

theorem hom_eval (P : k[X]) (t x y : L) (ht : t ≠ 0) :
    atParam t x y (hom P) = t^P.natDegree * aeval (t⁻¹ * y) P := by
  rw [hom,map_sum,aeval_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [map_mul,atParam_C,map_mul,aeval_C,map_pow,aeval_X,map_pow,atParam_X₁,
    pow_sub₀ _ ht hle,← inv_pow,Algebra.smul_def,mul_pow]
  ring

/-- The polynomial before division by its constant scale. -/
def family (R D U : k[X]) (u v c : k) (m n j : ℕ) : Family k :=
  hom R * (hom D * MvPolynomial.X 0 - MvPolynomial.C (C u) * hom U)^m *
    (MvPolynomial.C X ^ j *
      (hom D * MvPolynomial.X 0 - MvPolynomial.C (C v) * hom U) +
      MvPolynomial.C (C ((u-v)*c)) * hom D)^n

def order (R U : k[X]) (m n j : ℕ) : ℕ :=
  R.natDegree + U.natDegree*m + (U.natDegree + j)*n

private theorem factors (r w q d s p u v c x : L)
    (h : r * s = d) (hc : c * d = c * (r * w)) :
    (d * q * x - u * (r * (p - c * q)) = r * (q * (u*c + s*x) - u * p)) ∧
    (w * (d * q * x - v * (r * (p - c * q))) + (u-v)*c * (d * q) =
      (r * w) * (q * (u*c + s*x) - v * p)) := by
  constructor
  · linear_combination -q*x*h
  · linear_combination -w*q*x*h + (u-v)*q*hc


variable {W : Biv k}

private theorem yp_eval (P : k[X]) (x y : L) :
    MvPolynomial.aeval ![x,y] (yp P) = Polynomial.aeval y P := by
  rw [yp,← Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X]
  rfl

theorem Prepared.evaluate (h : Prepared W) (x y : L) :
    MvPolynomial.aeval ![x,y] W =
      algebraMap k L h.κ + aeval y h.R *
        (aeval y h.D * (x - algebraMap k L h.γ) - algebraMap k L h.u * aeval y h.P)^h.m *
        (aeval y h.D * (x - algebraMap k L h.γ) - algebraMap k L h.v * aeval y h.P)^h.n := by
  conv_lhs => arg 2; rw [h.hW]
  simp only [map_add,map_mul,map_sub,map_pow,yp_eval,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  rfl

theorem Prepared.family_eval (h : Prepared W) (U : k[X]) (c : k) (j : ℕ)
    (hU : U = h.P - C c * h.D) (hj : c = 0 ∨ U.natDegree + j = h.D.natDegree)
    (t x y : L) (ht : t ≠ 0) :
    atParam t x y (family h.R h.D U h.u h.v c h.m h.n j) =
      t ^ order h.R U h.m h.n j *
        (MvPolynomial.aeval
          ![algebraMap k L (h.γ + h.u*c) + t ^ ((h.D.natDegree : ℤ) - U.natDegree) * x,
            t⁻¹ * y] W - algebraMap k L h.κ) := by
  let z := t⁻¹ * y
  have hres : aeval z U = aeval z h.P - algebraMap k L c * aeval z h.D := by
    rw [hU,map_sub,map_mul,aeval_C]
  have hs : t ^ U.natDegree * t ^ ((h.D.natDegree : ℤ) - U.natDegree) = t^h.D.natDegree := by
    rw [zpow_sub₀ ht,zpow_natCast,zpow_natCast,mul_div_cancel₀ _ (pow_ne_zero _ ht)]
  have hc : algebraMap k L c * t^h.D.natDegree =
      algebraMap k L c * (t^U.natDegree * t^j) := by
    rcases hj with h0 | hd
    · simp [h0]
    · rw [← hd,pow_add]
  obtain ⟨h₁,h₂⟩ := factors _ _ (aeval z h.D) _ _ (aeval z h.P)
    (algebraMap k L h.u) (algebraMap k L h.v) _ x hs hc
  have he : algebraMap k L (h.γ + h.u*c) + t ^ ((h.D.natDegree : ℤ) - U.natDegree) * x -
      algebraMap k L h.γ =
      algebraMap k L h.u * algebraMap k L c + t ^ ((h.D.natDegree : ℤ) - U.natDegree) * x := by
    rw [map_add,map_mul,add_assoc,add_sub_cancel_left]
  rw [h.evaluate,add_sub_cancel_left,he]
  simp only [family,map_mul,map_add,map_sub,map_pow,atParam_C,atParam_X₀,
    aeval_C,aeval_X,hom_eval _ _ _ _ ht]
  dsimp [z] at hres h₁ h₂
  rw [hres,h₁,h₂]
  simp only [order,pow_add,pow_mul,mul_pow]
  ring

/-- Rescale the output by a nonzero field element. -/
def normalized (P : Family k) (r : k) : Family k :=
  MvPolynomial.C (Polynomial.C r⁻¹) * P

theorem Prepared.affine (h : Prepared W) (U : k[X]) (c : k) (j : ℕ)
    (hU : U = h.P - C c * h.D) (hj : c = 0 ∨ U.natDegree + j = h.D.natDegree)
    (r : k) (hr : r ≠ 0) :
    Nonempty (AffineFamily W (normalized (family h.R h.D U h.u h.v c h.m h.n j) r)) := by
  refine ⟨⟨h.γ + h.u*c,0,h.κ,r,(h.D.natDegree : ℤ) - U.natDegree,-1,
    -((order h.R U h.m h.n j : ℕ) : ℤ),hr,?_⟩⟩
  intro L _ _ t x y ht
  change _ = _ + _ * atParam t x y (normalized _ r)
  rw [map_zero,zero_add,zpow_neg_one,zpow_neg,zpow_natCast,normalized,map_mul,atParam_C,
    aeval_C,h.family_eval U c j hU hj t x y ht,← mul_assoc _ _ (t^_ * _),
    mul_assoc _ (algebraMap k L r),← map_mul,mul_inv_cancel₀ hr,map_one,mul_one,
    inv_mul_cancel_left₀ (pow_ne_zero _ ht),add_sub_cancel]

end ER.FormIILimit
