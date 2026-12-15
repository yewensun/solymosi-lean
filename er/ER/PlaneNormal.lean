import ER.GenericPolynomial

/-!
# A rational parameter above an indecomposable polynomial

Let R be an integrally closed algebra over an algebraically closed field k,
with no units apart from the nonzero constants. For u ∈ R nonconstant and
u ∈ k(t) inside Frac(R), a fractional linear change gives a generator z of
k(t) integral over R. At a finite pole a this follows by reversing the
translated polynomial equation in t-a. Once z belongs to R, a reduced
denominator of u in z must evaluate to a unit. Thus u is polynomial in z,
and indecomposability forces k(t) = k(u).
-/

namespace ER

open Polynomial
open scoped IntermediateField

namespace PlaneNormal

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {u t : E}

/-- Choose a rational expression with coprime numerator and denominator. -/
private theorem reduced (hu : u ≠ 0) (h : u ∈ k⟮t⟯) :
    ∃ A B : k[X], IsCoprime B A ∧ aeval t B ≠ 0 ∧ u * aeval t B = aeval t A := by
  obtain ⟨P,Q,hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff k u).mp h
  have hQ : aeval t Q ≠ 0 := fun hz => hu (by rw [hPQ,hz,div_zero])
  replace hPQ := (eq_div_iff hQ).mp hPQ
  let := UniqueFactorizationMonoid.toGCDMonoid k[X]
  obtain ⟨B,A,hb,ha,hunit⟩ := extract_gcd Q P
  have hcop : IsRelPrime B A := fun _ h₁ h₂ =>
    isUnit_of_dvd_one ((dvd_gcd h₁ h₂).trans hunit.dvd)
  rw [hb,map_mul] at hQ
  refine ⟨A,B,isRelPrime_iff_isCoprime.mp hcop,right_ne_zero_of_mul hQ,?_⟩
  conv_rhs at hPQ => rw [ha, map_mul]
  conv_lhs at hPQ => rw [hb, map_mul]
  apply mul_left_cancel₀ (left_ne_zero_of_mul hQ)
  rw [← hPQ]
  ring

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra R E]

/-- The reciprocal of a nonzero root of an equation with constant term one
is integral. -/
private theorem integral_inverse {W : R[X]} (ht : t ≠ 0)
    (hc : W.coeff 0 = 1) (he : aeval t W = 0) : IsIntegral R t⁻¹ := by
  let := invertibleOfNonzero ht
  refine ⟨W.reverse, ?_, ?_⟩
  · rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (hc ▸ one_ne_zero), hc]
  · rw [← invOf_eq_inv t, eval₂_reverse_eq_zero_iff]
    exact he

variable [Algebra k R] [IsScalarTower k R E] {H : R}

private theorem integral_polynomial {P : k[X]} (hp : P.natDegree ≠ 0)
    (he : algebraMap R E H = aeval t P) : IsIntegral R t := by
  have hp' : P ≠ 0 := fun h => hp (by rw [h,natDegree_zero])
  apply IsIntegral.of_aeval_monic ((monic_mul_leadingCoeff_inv hp').map (algebraMap k R))
  · rw [natDegree_map, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp'))]
    exact hp
  · rw [aeval_map_algebraMap, map_mul, aeval_C, ← he, IsScalarTower.algebraMap_apply k R E]
    exact isIntegral_algebraMap.mul isIntegral_algebraMap

/-- If a is a pole, shifting a to zero makes the constant term of
A(T)-H B(T) invertible. -/
private theorem integral_at_pole {A B : k[X]} {a : k}
    (ha : A.eval a ≠ 0) (hb : B.eval a = 0) (ht : t - algebraMap k E a ≠ 0)
    (he : algebraMap R E H * aeval t B = aeval t A) :
    IsIntegral R (t - algebraMap k E a)⁻¹ := by
  let j := algebraMap k R
  let W := ((A.map j - C H * B.map j).comp (X + C (j a))) * C (j (A.eval a)⁻¹)
  apply integral_inverse (W := W) ht
  · unfold W
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_comp, eval_add, eval_X, eval_C, zero_add,
      eval_sub, eval_mul, eval_C, eval_map_apply, eval_map_apply, hb, map_zero, mul_zero,
      sub_zero, eval_C, ← map_mul, mul_inv_cancel₀ ha, map_one]
  · unfold W j
    rw [map_mul, aeval_comp, map_add, aeval_X, aeval_C,
      ← IsScalarTower.algebraMap_apply k R E, sub_add_cancel, map_sub, map_mul, aeval_C,
      aeval_map_algebraMap, aeval_map_algebraMap, he, sub_self, zero_mul]

/-- Normalize a rational generator by one fractional linear change of
coordinate, obtaining an integral generator of the same intermediate field. -/
theorem integral_parameter [IsAlgClosed k]
    (hu : Transcendental k (algebraMap R E H))
    (h : algebraMap R E H ∈ k⟮t⟯) :
    ∃ z : E, IsIntegral R z ∧ k⟮z⟯ = k⟮t⟯ := by
  obtain ⟨A,B,hcop,hb,he⟩ := reduced hu.ne_zero h
  by_cases hd : B.natDegree = 0
  · refine ⟨t,?_,rfl⟩
    let P := A * C (B.coeff 0)⁻¹
    have hp : algebraMap R E H = aeval t P := by
      rw [show P = _ from rfl, map_mul, aeval_C, map_inv₀, ← he]
      conv_rhs => lhs; rhs; rw [eq_C_of_natDegree_eq_zero hd, aeval_C]
      rw [eq_C_of_natDegree_eq_zero hd, aeval_C] at hb
      rw [mul_inv_cancel_right₀ hb]
    apply integral_polynomial _ hp
    intro hz
    rw [eq_C_of_natDegree_eq_zero hz, aeval_C] at hp
    exact hu (hp.symm ▸ isAlgebraic_algebraMap _)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root B
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'
  have hn : A.eval a ≠ 0 := by
    have hc := hcop.map (evalRingHom a)
    change IsCoprime (B.eval a) (A.eval a) at hc
    rw [show B.eval a = 0 from ha] at hc
    exact (hc.symm.isUnit_of_dvd (dvd_zero _)).ne_zero
  have ht : t - algebraMap k E a ≠ 0 := by
    intro hz
    apply hb
    rw [sub_eq_zero.mp hz, aeval_algebraMap_apply]
    simp [show B.eval a = 0 from ha]
  refine ⟨_, integral_at_pole hn ha ht he, le_antisymm ?_ ?_⟩
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self k t)
      (IntermediateField.algebraMap_mem _ _))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have hm := IntermediateField.mem_adjoin_simple_self k (t - algebraMap k E a)⁻¹
    simpa only [inv_inv, sub_add_cancel] using
      add_mem (inv_mem hm) (IntermediateField.algebraMap_mem _ a)

/-- If z and u lie in the ring and u is rational in z, the denominator
evaluated at z is a unit and can be absorbed into the numerator. -/
theorem polynomial_parameter [IsFractionRing R E]
    (units : ∀ r : R, IsUnit r → ∃ c : k, r = algebraMap k R c)
    (hu : algebraMap R E H ≠ 0) {G : R}
    (h : algebraMap R E H ∈ k⟮algebraMap R E G⟯) :
    ∃ P : k[X], H = aeval G P := by
  obtain ⟨A,B,hcop,hb,he⟩ := reduced hu h
  have he' : H * aeval G B = aeval G A := by
    apply IsFractionRing.injective R E
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, he]
  have hunit : IsUnit (aeval G B) :=
    (hcop.map (aeval G).toRingHom).isUnit_of_dvd ⟨H,he'.symm.trans (mul_comm _ _)⟩
  obtain ⟨c,hc⟩ := units _ hunit
  have hcn : c ≠ 0 := fun hz => hunit.ne_zero (by rw [hc,hz,map_zero])
  refine ⟨A * C c⁻¹,?_⟩
  rw [map_mul, aeval_C, ← he', hc, mul_assoc, ← map_mul, mul_inv_cancel₀ hcn, map_one, mul_one]

/-- An indecomposable element of a normal domain with only scalar units
generates every rational intermediate field containing it. -/
theorem normal_parameter [IsAlgClosed k] [IsIntegrallyClosed R] [IsFractionRing R E]
    (units : ∀ r : R, IsUnit r → ∃ c : k, r = algebraMap k R c)
    (hi : ∀ (G : R) (P : k[X]), H = aeval G P → P.natDegree ≤ 1)
    (hu : Transcendental k (algebraMap R E H)) (h : algebraMap R E H ∈ k⟮t⟯) :
    t ∈ k⟮algebraMap R E H⟯ := by
  obtain ⟨z,hz,heq⟩ := integral_parameter hu h
  obtain ⟨G,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  rw [← heq] at h
  obtain ⟨P,hP⟩ := polynomial_parameter units hu.ne_zero h
  have hp : algebraMap R E H = aeval (algebraMap R E G) P := by
    rw [aeval_algebraMap_apply, ← hP]
  have hd : P.natDegree ≠ 0 := by
    intro hz
    rw [eq_C_of_natDegree_eq_zero hz, aeval_C] at hp
    exact hu (hp.symm ▸ isAlgebraic_algebraMap _)
  have hp' : P ≠ 0 := fun he => hd (by rw [he,natDegree_zero])
  have hn : P.natDegree = 1 := Nat.le_antisymm (hi G P hP) (Nat.pos_of_ne_zero hd)
  have hf := eq_X_add_C_of_degree_eq_one (p := P) (by rw [degree_eq_natDegree hp',hn]; rfl)
  rw [hf,map_add,map_mul,aeval_C,aeval_C,aeval_X] at hp
  have hl : algebraMap k E P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr (leadingCoeff_ne_zero.mpr hp')
  rw [← IntermediateField.adjoin_simple_le_iff, ← heq,
    IntermediateField.adjoin_simple_le_iff]
  have hg : algebraMap R E G =
      (algebraMap R E H - algebraMap k E (P.coeff 0)) / algebraMap k E P.leadingCoeff := by
    rw [hp, add_sub_cancel_right, mul_div_cancel_left₀ _ hl]
  rw [hg]
  exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self k _)
    (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)

end PlaneNormal

/-- An indecomposable polynomial in two independent variables is a
generator of any rational intermediate field containing it. -/
theorem plane_normal {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    {x : Fin 2 → E} (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    {H : MvPolynomial (Fin 2) k} (hH : IndecompOver H)
    (hu : Transcendental k (MvPolynomial.aeval x H)) {t : E}
    (h : MvPolynomial.aeval x H ∈ k⟮t⟯) : t ∈ k⟮MvPolynomial.aeval x H⟯ := by
  let R := MvPolynomial (Fin 2) k
  let : Algebra R E := (MvPolynomial.aeval x : R →ₐ[k] E).toRingHom.toAlgebra
  have : IsScalarTower k R E := .of_algebraMap_eq fun c =>
    ((MvPolynomial.aeval x : R →ₐ[k] E).commutes c).symm
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (algebraicIndependent_iff_injective_aeval.mp hx)
  have : IsFractionRing R E := by
    apply IsFractionRing.of_field
    intro z
    apply (IntermediateField.mem_adjoin_range_iff k x z).mp
    rw [hgen]
    exact IntermediateField.mem_top
  refine PlaneNormal.normal_parameter (R := R) (H := H) ?_ ?_ hu h
  · intro r hr
    obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hr
    exact ⟨c,hc⟩
  · intro G P he
    exact le_of_not_gt fun hp => hH ⟨G,P,hp,he⟩

end ER
