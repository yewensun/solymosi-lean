import ER.FormIIFamily
import ER.FormIIPrepare
import ER.BinomialPolynomial
import ER.DoubleModel

/-!
# The two special fibers of Form II

For unequal degrees the leading coefficients give two distinct roots.
For equal degrees cancellation at the first root lowers the degree by
a positive integer. The second factor then contributes only a power of
the second coordinate, so the special fiber has a single binomial.
-/

noncomputable section

namespace ER.FormIILimit

open Polynomial ER.Separated

private theorem amap {k : Type} [Field k] (x : k) : algebraMap k k x = x := rfl

variable {k : Type} [Field k] {W : Biv k}

private theorem normalized_zero [Infinite k] (P : Family k) (r : k) (hr : r ≠ 0)
    (Q : Biv k) (he : ∀ x y : k, atParam 0 x y P = r * MvPolynomial.eval ![x,y] Q) :
    MvPolynomial.map (evalRingHom (0 : k)) (normalized P r) = Q := by
  have heval : evalRingHom (0 : k) = (aeval (0 : k)).toRingHom := by
    apply RingHom.ext
    intro p
    change p.eval 0 = aeval (0 : k) p
    rw [coe_aeval_eq_eval]
  rw [heval]
  apply MvPolynomial.funext
  intro z
  obtain ⟨x,y,rfl⟩ : ∃ x y, z = ![x,y] := by
    refine ⟨z 0,z 1,?_⟩
    funext i
    fin_cases i <;> rfl
  change atParam 0 x y (normalized P r) = _
  rw [normalized,map_mul,atParam_C,aeval_C,amap,
    he,inv_mul_cancel_left₀ hr]

private theorem two_factor (D P u x y : k) (b d : ℕ) (hd : D ≠ 0) :
    D * y^b * x - u * (P * y^d) =
      D * (x * y^b - u * (P / D) * y^d) := by
  field_simp

private theorem one_factor (D P u x y : k) (b d : ℕ) (hu : u ≠ 0) (hp : P ≠ 0) :
    D * y^b * x - u * (P * y^d) =
      (-(u * P)) * (y^d - D / (u * P) * x * y^b) := by
  field_simp
  ring

theorem two_zero (R D P : k[X]) (u v : k) (m n : ℕ) (hd : D ≠ 0) (x y : k) :
    atParam 0 x y (family R D P u v 0 m n 0) =
      (R.leadingCoeff * D.leadingCoeff^m * D.leadingCoeff^n) *
        MvPolynomial.eval ![x,y]
          (TwoRoot.initial R.natDegree D.natDegree P.natDegree m n
            (u * (P.leadingCoeff / D.leadingCoeff)) (v * (P.leadingCoeff / D.leadingCoeff))) := by
  simp only [family,map_mul,map_pow,map_add,map_sub,hom_zero,atParam_C,atParam_X₀,
    aeval_C,amap,pow_zero,one_mul,mul_zero,zero_mul,
    add_zero,TwoRoot.eval_initial]
  rw [two_factor _ _ u _ _ _ _ (leadingCoeff_ne_zero.mpr hd),
    two_factor _ _ v _ _ _ _ (leadingCoeff_ne_zero.mpr hd),mul_pow,mul_pow D.leadingCoeff]
  ring

theorem one_zero (R D U : k[X]) (u v c : k) (m n j : ℕ) (hu : u ≠ 0)
    (hU : U ≠ 0) (hj : 0 < j) (x y : k) :
    atParam 0 x y (family R D U u v c m n j) =
      (R.leadingCoeff * (-(u * U.leadingCoeff))^m * ((u-v)*c * D.leadingCoeff)^n) *
        MvPolynomial.eval ![x,y]
          (FormILimit.initial (R.natDegree + D.natDegree*n) D.natDegree U.natDegree m
            (D.leadingCoeff / (u * U.leadingCoeff))) := by
  simp only [family,map_mul,map_pow,map_add,map_sub,hom_zero,atParam_C,atParam_X₀,
    aeval_C,aeval_X,amap,zero_pow hj.ne',zero_mul,
    zero_add,FormILimit.eval_initial]
  rw [one_factor _ _ _ _ _ _ _ hu (leadingCoeff_ne_zero.mpr hU),
    pow_add,pow_mul]
  simp only [mul_pow]
  ring


variable [CharZero k]

/-- For unequal degrees, both leading coefficients survive in each
factor. The two new roots are rescaled by the same nonzero ratio. -/
theorem Prepared.two_model (h : Prepared W) (hne : h.P.natDegree ≠ h.D.natDegree) :
    ∃ (P : Family k) (a b d m n : ℕ) (c f : k),
      Nonempty (AffineFamily W P) ∧
      MvPolynomial.map (evalRingHom (0 : k)) P = TwoRoot.initial a b d m n c f ∧
      TwoRoot.Data a b d m n c f := by
  let g := h.P.leadingCoeff / h.D.leadingCoeff
  let r := h.R.leadingCoeff * h.D.leadingCoeff ^ h.m * h.D.leadingCoeff ^ h.n
  have hd := leadingCoeff_ne_zero.mpr h.hD
  have hg : g ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr h.hP) hd
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr h.hR)
    (pow_ne_zero _ hd)) (pow_ne_zero _ hd)
  have ht : TwoRoot.Data h.R.natDegree h.D.natDegree h.P.natDegree h.m h.n
      (h.u*g) (h.v*g) := by
    refine ⟨mul_ne_zero h.hu hg,mul_ne_zero h.hv hg,fun e => h.huv (mul_right_cancel₀ hg e),
      h.hm,h.hn,h.hmn,Ne.symm hne,h.hp,?_⟩
    rw [← mul_assoc,← mul_assoc,← add_mul,h.hrel,zero_mul]
  exact ⟨_,_,_,_,_,_,_,_,h.affine h.P 0 0 (by simp) (.inl rfl) r hr,
    normalized_zero _ _ hr _ (two_zero h.R h.D h.P h.u h.v h.m h.n h.hD),ht⟩

variable [IsAlgClosed k]

/-- For equal degrees, translation cancels the leading term of one
factor. The second supplies an extra positive power of Y. -/
theorem Prepared.one_model (h : Prepared W) (he : h.P.natDegree = h.D.natDegree) :
    ∃ (P : Family k) (e : ℕ) (B s : ℤ) (c : k), Nonempty (AffineFamily W P) ∧
      OneRoot.Model (MvPolynomial.map (evalRingHom (0 : k)) P) e B s c ∧
      ¬ SpecialOver (MvPolynomial.map (evalRingHom (0 : k)) P) := by
  obtain ⟨c,U,hc,hU,heU,hlt⟩ := h.residual he
  let j := h.D.natDegree - U.natDegree
  have hj : 0 < j := Nat.sub_pos_of_lt hlt
  let a := h.R.natDegree + h.D.natDegree * h.n
  have ha : 0 < a := Nat.add_pos_right _
    (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hlt) h.hn)
  have hB := Nat.add_pos_left ha (h.m * h.D.natDegree)
  have hD := Nat.add_pos_left ha (h.m * U.natDegree)
  let u := h.u * U.leadingCoeff
  have hu : u ≠ 0 := mul_ne_zero h.hu (leadingCoeff_ne_zero.mpr hU)
  have hd := leadingCoeff_ne_zero.mpr h.hD
  have hg : h.D.leadingCoeff / u ≠ 0 := div_ne_zero hd hu
  let r := h.R.leadingCoeff * (-u)^h.m * ((h.u-h.v)*c * h.D.leadingCoeff)^h.n
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr h.hR)
    (pow_ne_zero _ (neg_ne_zero.mpr hu)))
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.huv) hc) hd))
  have h0 := normalized_zero _ _ hr _ (one_zero h.R h.D U h.u h.v c h.m h.n j h.hu hU hj)
  refine ⟨_,h.m,((a + h.m*h.D.natDegree : ℕ) : ℤ),(U.natDegree : ℤ) - h.D.natDegree,
    h.D.leadingCoeff / u,h.affine U c j heU (.inr (Nat.add_sub_of_le hlt.le)) r hr,?_⟩
  rw [h0]
  exact ⟨FormILimit.initial_model h.hm hB hD hlt.ne hg,
    FormILimit.initial_nonspecial h.hm hB hD hlt.ne hg⟩

/-- Form II degenerates to the single-binomial or the two-root model
after interchanging the two input coordinates. -/
theorem exists_model {H : Biv k} (hs : ¬ SpecialOver H) (hf : FormII H) :
    ∃ (P : MvPolynomial (Fin 2) (Polynomial k)), Nonempty (AffineFamily (flipOver H) P) ∧
      ((∃ (e : ℕ) (B s : ℤ) (c : k),
          OneRoot.Model (MvPolynomial.map (evalRingHom (0 : k)) P) e B s c ∧
          ¬ SpecialOver (MvPolynomial.map (evalRingHom (0 : k)) P)) ∨
        (∃ (a b d m n : ℕ) (c f : k),
          MvPolynomial.map (evalRingHom (0 : k)) P = TwoRoot.initial a b d m n c f ∧
          TwoRoot.Data a b d m n c f)) := by
  obtain ⟨h⟩ := prepare hs hf
  by_cases he : h.P.natDegree = h.D.natDegree
  · obtain ⟨P,e,B,s,c,ha,hg⟩ := h.one_model he
    exact ⟨P,ha,.inl ⟨e,B,s,c,hg⟩⟩
  obtain ⟨P,a,b,d,m,n,c,f,ha,hg⟩ := h.two_model he
  exact ⟨P,ha,.inr ⟨a,b,d,m,n,c,f,hg⟩⟩

end ER.FormIILimit
