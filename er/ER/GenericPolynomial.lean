import ER.Descent
import ER.Families
import ER.GenericField

/-!
# Polynomial families over the field of germs

The degree bound supplies a common finite support for a family. Equality
of two polynomials over the ultrapower specializes on a large set of
indices, so an exceptional form or a decomposition would specialize too.
-/

namespace ER

open Filter

def IndecompOver {K : Type} [Field K] (H : MvPolynomial (Fin 2) K) : Prop :=
  ¬ ∃ (G : MvPolynomial (Fin 2) K) (P : Polynomial K), 1 < P.natDegree ∧
    H = Polynomial.aeval G P

def SpecialOver {K : Type} [Field K] (H : MvPolynomial (Fin 2) K) : Prop :=
  (∃ P U V : Polynomial K, ∀ x y : K,
    MvPolynomial.eval ![x,y] H = P.eval (U.eval x + V.eval y)) ∨
  (∃ P U V : Polynomial K, ∀ x y : K,
    MvPolynomial.eval ![x,y] H = P.eval (U.eval x * V.eval y))

theorem not_special_degreeOf_ne_zero {K : Type} [Field K]
    {H : MvPolynomial (Fin 2) K} (h : ¬ SpecialOver H) (i : Fin 2) : H.degreeOf i ≠ 0 := by
  intro hz
  have hi : i ∉ H.vars := fun hm => (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm) hz
  have he (v : Fin 2 → Polynomial K) (x : K) :
      (MvPolynomial.aeval v H).eval x = MvPolynomial.eval (fun j => (v j).eval x) H := by
    clear h hi hz
    induction H using MvPolynomial.induction_on with
    | C a => simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  apply h
  left
  fin_cases i
  · refine ⟨Polynomial.X, 0, MvPolynomial.aeval ![0, Polynomial.X] H, ?_⟩
    intro x y
    rw [Polynomial.eval_X, Polynomial.eval_zero, zero_add, he]
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro j hj _
    fin_cases j
    · exact (hi hj).elim
    · simp
  · refine ⟨Polynomial.X, MvPolynomial.aeval ![Polynomial.X, 0] H, 0, ?_⟩
    intro x y
    rw [Polynomial.eval_X, Polynomial.eval_zero, add_zero, he]
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro j hj _
    fin_cases j
    · simp
    · exact (hi hj).elim


namespace JointlyGeneric

variable {σ τ : Type} {d : ℕ} {F : ℕ → CPoly}

/-- The projection to the quotient by equality on a large set. -/
noncomputable abbrev germHom (U : Ultrafilter (Index σ)) : (Index σ → ℂ) →+* Ultra U :=
  Germ.coeRingHom (U : Filter (Index σ))

/-- Specialize all function coefficients at a single index. -/
abbrev specialize (t : Index σ) : (Index σ → ℂ) →+* ℂ :=
  Pi.evalRingHom (fun _ : Index σ => ℂ) t

theorem lift_mvPolynomial (U : Ultrafilter (Index σ)) (P : MvPolynomial τ (Ultra U)) :
    ∃ Q : MvPolynomial τ (Index σ → ℂ), MvPolynomial.map (germHom U) Q = P := by
  apply MvPolynomial.map_surjective
  intro x
  exact Germ.inductionOn x (fun f => ⟨f, rfl⟩)

/-- A polynomial identity with lifted coefficients holds on a large set of indices. -/
theorem eventually_map_eq (U : Ultrafilter (Index σ))
    {P Q : MvPolynomial τ (Index σ → ℂ)}
    (h : MvPolynomial.map (germHom U) P = MvPolynomial.map (germHom U) Q) :
    ∀ᶠ t in (U : Filter (Index σ)),
      MvPolynomial.map (specialize t) P = MvPolynomial.map (specialize t) Q := by
  classical
  have hev : ∀ᶠ t in (U : Filter (Index σ)), ∀ m ∈ P.support ∪ Q.support,
      P.coeff m t = Q.coeff m t := by
    apply (eventually_all_finset _).mpr
    intro m _
    have he := congrArg (fun H : MvPolynomial τ (Ultra U) => H.coeff m) h
    simp only [MvPolynomial.coeff_map] at he
    exact Germ.coe_eq.mp he
  filter_upwards [hev] with t ht
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  by_cases hm : m ∈ P.support ∪ Q.support
  · exact ht m hm
  rw [Finset.mem_union, not_or] at hm
  rw [MvPolynomial.notMem_support_iff.mp hm.1, MvPolynomial.notMem_support_iff.mp hm.2]

theorem eventually_natDegree_le (U : Ultrafilter (Index σ))
    (P : Polynomial (Index σ → ℂ)) :
    ∀ᶠ t in (U : Filter (Index σ)), (P.map (germHom U)).natDegree ≤
      (P.map (specialize t)).natDegree := by
  by_cases hz : P.map (germHom U) = 0
  · simp [hz]
  let n := (P.map (germHom U)).natDegree
  have hne : germHom U (P.coeff n) ≠ 0 := by
    rw [← Polynomial.coeff_map]
    exact Polynomial.leadingCoeff_ne_zero.mpr hz
  have hev : ∀ᶠ t in (U : Filter (Index σ)), P.coeff n t ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun ht => hne (Germ.coe_eq.mpr ht)
  filter_upwards [hev] with t ht
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.coeff_map]
  exact ht

private noncomputable def exponent (a : Exponents d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (a j).val

private noncomputable def supportBox (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.univ : Finset (Exponents d)).image exponent

private theorem support_subset_box {P : CPoly} (hd : P.totalDegree ≤ d) :
    P.support ⊆ supportBox d := by
  intro m hm
  have hb (j : Fin 2) : m j ≤ d :=
    (MvPolynomial.le_degreeOf_of_mem_support j hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree P j).trans hd)
  let a : Exponents d := fun j => ⟨m j, Nat.lt_succ_of_le (hb j)⟩
  refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
  apply Finsupp.equivFunOnFinite.injective
  unfold exponent
  rw [Equiv.apply_symm_apply]
  rfl

/-- The common lift uses a fixed box of monomials. -/
noncomputable def familyLift (σ : Type) (d : ℕ) (F : ℕ → CPoly) :
    MvPolynomial (Fin 2) (Index σ → ℂ) :=
  ∑ m ∈ supportBox d, MvPolynomial.monomial m (fun t : Index σ => (F t.1).coeff m)

theorem familyLift_coeff (σ : Type) (hd : ∀ i, (F i).totalDegree ≤ d)
    (m : Fin 2 →₀ ℕ) :
    (familyLift σ d F).coeff m = fun t => (F t.1).coeff m := by
  simp only [familyLift, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split
  · rfl
  · next hm =>
    funext t
    exact (MvPolynomial.notMem_support_iff.mp
      (fun ht => hm (support_subset_box (hd t.1) ht))).symm

theorem specialize_familyLift (hd : ∀ i, (F i).totalDegree ≤ d) (t : Index σ) :
    MvPolynomial.map (specialize t) (familyLift σ d F) = F t.1 := by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_map, familyLift_coeff σ hd]
  rfl

/-- The polynomial with the given family of coefficients in the ultrapower. -/
noncomputable def ultraPoly (d : ℕ) (F : ℕ → CPoly) (U : Ultrafilter (Index σ)) :
    MvPolynomial (Fin 2) (Ultra U) :=
  MvPolynomial.map (germHom U) (familyLift σ d F)

theorem ultraPoly_coeff (U : Ultrafilter (Index σ)) (hd : ∀ i, (F i).totalDegree ≤ d)
    (m : Fin 2 →₀ ℕ) :
    (ultraPoly d F U).coeff m = (Germ.ofFun (fun t => (F t.1).coeff m) : Ultra U) := by
  rw [ultraPoly, MvPolynomial.coeff_map, familyLift_coeff σ hd]
  rfl

theorem ultraPoly_eval (U : Ultrafilter (Index σ)) (hd : ∀ i, (F i).totalDegree ≤ d)
    (x y : Index σ → ℂ) :
    MvPolynomial.eval ![germHom U x, germHom U y] (ultraPoly d F U) =
      (Germ.ofFun (fun t => MvPolynomial.eval ![x t, y t] (F t.1)) : Ultra U) := by
  have hvec {R : Type} [CommRing R] (f : (Index σ → ℂ) →+* R) :
      f ∘ ![x, y] = ![f x, f y] := by funext i; fin_cases i <;> rfl
  rw [ultraPoly, ← hvec, ← MvPolynomial.map_eval]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro t
  change specialize t (MvPolynomial.eval ![x, y] (familyLift σ d F)) = _
  rw [MvPolynomial.map_eval, hvec, specialize_familyLift hd]
  rfl

theorem ultraPoly_totalDegree (U : Ultrafilter (Index σ)) (hd : ∀ i, (F i).totalDegree ≤ d) :
    (ultraPoly d F U).totalDegree ≤ d := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨i, hi⟩ : ∃ i, (F i).coeff m ≠ 0 := by
    by_contra! h
    apply MvPolynomial.mem_support_iff.mp hm
    rw [ultraPoly_coeff U hd]
    simp only [h]
    rfl
  exact (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    (MvPolynomial.mem_support_iff.mpr hi)).trans (hd i)

theorem ultraPoly_coeff_mem (U : Ultrafilter (Index σ)) {G : ℕ → Poly}
    (hd : ∀ i, (complexify (G i)).totalDegree ≤ d) (m : Fin 2 →₀ ℕ) :
    (ultraPoly d (complexify ∘ G) U).coeff m ∈ coefficientField (coefficients d ∘ G) U := by
  rw [ultraPoly_coeff U (F := complexify ∘ G) hd]
  by_cases hm : m ∈ supportBox d
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
    apply IntermediateField.subset_adjoin
    refine ⟨a, ?_⟩
    simp only [params, Function.comp_apply, coefficients, exponent, complexify,
      MvPolynomial.coeff_map]
    rfl
  · have hz (t : Index σ) : (complexify (G t.1)).coeff m = 0 :=
      MvPolynomial.notMem_support_iff.mp (fun ht => hm (support_subset_box (hd t.1) ht))
    simp only [Function.comp_apply, hz]
    exact zero_mem _

end JointlyGeneric

/-- A polynomial expression for either exceptional form. -/
noncomputable def specialForm {R : Type} [CommRing R] (mul : Bool) (P U V : Polynomial R) :
    MvPolynomial (Fin 2) R :=
  let x : MvPolynomial (Fin 2) R := Polynomial.aeval (MvPolynomial.X 0) U
  let y : MvPolynomial (Fin 2) R := Polynomial.aeval (MvPolynomial.X 1) V
  Polynomial.aeval (if mul then x * y else x + y) P

private theorem eval_outer_over {K : Type} [Field K]
    (G : MvPolynomial (Fin 2) K) (P : Polynomial K) (v : Fin 2 → K) :
    MvPolynomial.eval v (Polynomial.aeval G P) = P.eval (MvPolynomial.eval v G) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

private theorem map_outer_over {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) (P : Polynomial R) :
    MvPolynomial.map f (Polynomial.aeval G P) =
      Polynomial.aeval (MvPolynomial.map f G) (P.map f) := by
  apply Polynomial.map_aeval_eq_aeval_map
  ext x
  simp

theorem map_specialForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (mul : Bool) (P U V : Polynomial R) :
    MvPolynomial.map f (specialForm mul P U V) =
      specialForm mul (P.map f) (U.map f) (V.map f) := by
  cases mul <;> simp [specialForm, map_outer_over]

theorem specialOver_iff_form {K : Type} [Field K] [Infinite K] (H : MvPolynomial (Fin 2) K) :
    SpecialOver H ↔ ∃ (mul : Bool) (P U V : Polynomial K), H = specialForm mul P U V := by
  constructor
  · intro hs
    rcases hs with ⟨P, U, V, h⟩ | ⟨P, U, V, h⟩
    · refine ⟨false, P, U, V, MvPolynomial.funext ?_⟩
      intro v
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv, h]
      simp [specialForm, eval_outer_over]
    · refine ⟨true, P, U, V, MvPolynomial.funext ?_⟩
      intro v
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv, h]
      simp [specialForm, eval_outer_over]
  · rintro ⟨(_ | _), P, U, V, rfl⟩
    · exact Or.inl ⟨P, U, V, fun x y => by simp [specialForm, eval_outer_over]⟩
    · exact Or.inr ⟨P, U, V, fun x y => by simp [specialForm, eval_outer_over]⟩

namespace JointlyGeneric

variable {σ : Type} {d : ℕ} {F : ℕ → CPoly}

/-- Every putative exceptional presentation specializes on a large set.
No prior degree bounds on the three witnesses are needed. -/
theorem eventually_special (U : Ultrafilter (Index σ)) (hd : ∀ i, (F i).totalDegree ≤ d)
    (h : SpecialOver (ultraPoly d F U)) :
    ∀ᶠ t in (U : Filter (Index σ)), ComplexSpecial (F t.1) := by
  obtain ⟨b, P, Q, R, he⟩ := (specialOver_iff_form _).mp h
  obtain ⟨P', rfl⟩ := lift_polynomial U P
  obtain ⟨Q', rfl⟩ := lift_polynomial U Q
  obtain ⟨R', rfl⟩ := lift_polynomial U R
  change MvPolynomial.map (germHom U) (familyLift σ d F) =
    specialForm b (P'.map (germHom U)) (Q'.map (germHom U)) (R'.map (germHom U)) at he
  rw [← map_specialForm] at he
  filter_upwards [eventually_map_eq U he] with t ht
  rw [specialize_familyLift hd, map_specialForm] at ht
  exact (specialOver_iff_form _).mpr ⟨b, _, _, _, ht⟩

/-- A nontrivial outer factor in the ultrapower would survive specialization
with at least its original degree on a large set. -/
theorem eventually_decomposable (U : Ultrafilter (Index σ)) (hd : ∀ i, (F i).totalDegree ≤ d)
    (h : ¬ IndecompOver (ultraPoly d F U)) :
    ∀ᶠ t in (U : Filter (Index σ)), ¬ ComplexIndecomp (F t.1) := by
  obtain ⟨G, P, hP, he⟩ := not_not.mp h
  obtain ⟨G', rfl⟩ := lift_mvPolynomial U G
  obtain ⟨P', rfl⟩ := lift_polynomial U P
  change MvPolynomial.map (germHom U) (familyLift σ d F) =
    Polynomial.aeval (MvPolynomial.map (germHom U) G') (P'.map (germHom U)) at he
  rw [← map_outer_over] at he
  filter_upwards [eventually_map_eq U he, eventually_natDegree_le U P'] with t ht hdeg
  rw [specialize_familyLift hd, map_outer_over] at ht
  exact fun hi => hi ⟨_, _, hP.trans_le hdeg, ht⟩

/-- Bounded degree, absence of exceptional forms and indecomposability are
preserved by passing to the field of germs. -/
theorem ultraPoly_generic (U : Ultrafilter (Index σ))
    (hf : ∀ i, (F i).totalDegree ≤ d ∧ ¬ ComplexSpecial (F i) ∧ ComplexIndecomp (F i)) :
    (ultraPoly d F U).totalDegree ≤ d ∧ ¬ SpecialOver (ultraPoly d F U) ∧
      IndecompOver (ultraPoly d F U) := by
  have hd : ∀ i, (F i).totalDegree ≤ d := fun i => (hf i).1
  refine ⟨ultraPoly_totalDegree U hd, ?_, ?_⟩
  · intro hs
    obtain ⟨t, ht⟩ := (eventually_special U hd hs).exists
    exact (hf t.1).2.1 ht
  · by_contra hi
    obtain ⟨t, ht⟩ := (eventually_decomposable U hd hi).exists
    exact ht (hf t.1).2.2

end JointlyGeneric

end ER
