import ER.SeriesLift

/-!
# Giving generic values to the free coordinates of a smooth solution

At a solution with an invertible minor, move the complementary coordinates
on straight lines towards an algebraically independent tuple. Formal
implicit lifting moves the remaining coordinates. Reduction at zero keeps
all required nonvanishing conditions. The linear coordinates are already
independent because their values at one are independent.
-/

noncomputable section
namespace ER.SeriesLift

open MvPolynomial
open IntermediateField

variable {ι σ k S : Type} [Field k] [Field S] [Algebra k S]

open Classical in
private def shift (f : σ ↪ ι) (x y : ι → S) {R : Type} [CommRing R] [Algebra S R]
    (t : R) (v : σ → R) (i : ι) : R :=
  algebraMap S R (x i) + t * algebraMap S R (y i - x i) +
    (if h : i ∈ Set.range f then v h.choose else 0)

private def moving (f : σ ↪ ι) (x y : ι → S) :
    MvPolynomial ι k →+* MvPolynomial (Option σ) S :=
  eval₂Hom (C.comp (algebraMap k S)) (shift f x y (X none) (X ∘ some))

open Classical in
private theorem shift_deriv (f : σ ↪ ι) (x y : ι → S) (i : ι) (j : σ) :
    pderiv (some j) (shift f x y (X none) (X ∘ some) i : MvPolynomial (Option σ) S) =
      if i = f j then 1 else 0 := by
  classical
  by_cases h : i ∈ Set.range f
  · have he : h.choose = j ↔ i = f j := by rw [← f.injective.eq_iff,h.choose_spec]
    simp only [shift,dite_eq_left h,Function.comp_apply,algebraMap_eq,map_add,pderiv_mul,
      pderiv_C,mul_zero,add_zero]
    by_cases hi : i = f j
    · simp [hi]
    · have hn : some h.choose ≠ some j := fun heq => hi (he.mp (Option.some.inj heq))
      simp [hi,pderiv_X_of_ne hn]
  · have hn : i ≠ f j := fun e => h ⟨j,e.symm⟩
    simp [shift,h,hn,algebraMap_eq]

private theorem moving_deriv (f : σ ↪ ι) (x y : ι → S) (P : MvPolynomial ι k) (j : σ) :
    pderiv (some j) (moving f x y P) = moving f x y (pderiv (f j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [moving]
  | add P Q hP hQ => rw [map_add,map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,pderiv_mul,pderiv_mul,hP,map_add,map_mul,map_mul]
    have he : moving (k := k) f x y (X i) = shift f x y (X none) (X ∘ some) i :=
      eval₂Hom_X' _ _ _
    rw [he,shift_deriv]
    by_cases h : i = f j
    · simp [h]
    · simp [h,pderiv_X_of_ne h]

private theorem moving_eval {R : Type} [CommRing R] [Algebra S R] [Algebra k R]
    [IsScalarTower k S R] (f : σ ↪ ι) (x y : ι → S) (t : R) (v : σ → R)
    (P : MvPolynomial ι k) :
    aeval (fun j => Option.elim j t v) (moving f x y P) = aeval (shift f x y t v) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [moving,eval₂Hom_C,RingHom.comp_apply,aeval_C,aeval_C]
    exact (IsScalarTower.algebraMap_apply k S R a).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,map_mul,hP,aeval_X,moving,eval₂Hom_X']
    by_cases h : i ∈ Set.range f <;> simp [shift,h,algebraMap_eq]

private theorem moving_zero (f : σ ↪ ι) (x y : ι → S) (P : MvPolynomial ι k) :
    aeval (fun j => Option.elim j 0 (0 : σ → S)) (moving f x y P) = aeval x P := by
  rw [moving_eval]
  congr 2
  funext i
  by_cases h : i ∈ Set.range f <;> simp [shift,h]

private theorem line_independent (x y : ι → S) (hy : AlgebraicIndependent k y) :
    AlgebraicIndependent k (fun i => PowerSeries.C (x i) +
      PowerSeries.X * PowerSeries.C (y i - x i)) := by
  let p : ι → Polynomial S := fun i => Polynomial.C (x i) +
    Polynomial.X * Polynomial.C (y i - x i)
  have hp : AlgebraicIndependent k p := by
    apply AlgebraicIndependent.of_comp ((Polynomial.aeval (1 : S)).restrictScalars k)
    convert hy using 1
    funext i
    simp [p]
  let g : Polynomial S →ₐ[k] PowerSeries S :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := by
        intro a
        simp [Polynomial.algebraMap_apply,PowerSeries.algebraMap_apply] }
  have hg : Function.Injective g := Polynomial.coe_injective S
  have hi := hp.map (f := g) hg.injOn
  convert hi using 1
  funext i
  change _ = ((p i : Polynomial S) : PowerSeries S)
  simp [p]

variable [Fintype σ] [DecidableEq σ]

/-- The complementary coordinates of a smooth lift may be taken algebraically independent. -/
theorem perturb_series (P : σ → MvPolynomial ι k) (f : σ ↪ ι) (x y : ι → S)
    (hx : ∀ i, aeval x (P i) = 0) (hy : AlgebraicIndependent k y)
    (hdet : (Matrix.of fun i j => aeval x (pderiv (f j) (P i))).det ≠ 0) :
    ∃ w : ι → PowerSeries S, (∀ i, aeval w (P i) = 0) ∧
      (∀ i, PowerSeries.constantCoeff (w i) = x i) ∧
      AlgebraicIndependent k (w ∘ (Subtype.val : {i // i ∉ Set.range f} → ι)) := by
  let Q := fun i => moving f x y (P i)
  have hQ : ∀ i, aeval (fun j => Option.elim j 0 (0 : σ → S)) (Q i) = 0 := by
    intro i
    exact (moving_zero f x y (P i)).trans (hx i)
  have hm : (jacobian Q (0 : σ → S)).submatrix id id =
      Matrix.of fun i j => aeval x (pderiv (f j) (P i)) := by
    ext i j
    simp only [Matrix.submatrix_apply,id_eq,jacobian_apply,Q,moving_deriv,moving_zero,
      Matrix.of_apply]
  obtain ⟨v,hv,he⟩ := lift_of_minor Q (0 : σ → S) hQ id (hm.symm ▸ hdet)
  refine ⟨shift f x y PowerSeries.X v,?_,?_,?_⟩
  · intro i
    rw [← moving_eval]
    exact he i
  · intro i
    by_cases h : i ∈ Set.range f <;>
      simp [shift,h,hv]
  · have h := (line_independent x y hy).comp
      (Subtype.val : {i // i ∉ Set.range f} → ι) Subtype.val_injective
    convert h using 1
    ext i
    simp [shift,i.property]


/-- A field with a prescribed supply of independent elements. -/
theorem independent_field (k ι : Type) [Field k] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (u : ι → L), AlgebraicIndependent k u := by
  let R := MvPolynomial ι k
  let L := FractionRing R
  let j := IsScalarTower.toAlgHom k R L
  have hj : Function.Injective j := IsFractionRing.injective R L
  exact ⟨L,inferInstance,inferInstance,_,(algebraicIndependent_X ι k).map (f := j) hj.injOn⟩

/-- The field generated by the perturbed solution retains its open conditions. -/
theorem perturb_field (P : σ → MvPolynomial ι k) (f : σ ↪ ι) (x y : ι → S)
    (hx : ∀ i, aeval x (P i) = 0) (hy : AlgebraicIndependent k y)
    (hdet : (Matrix.of fun i j => aeval x (pderiv (f j) (P i))).det ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (w : ι → E),
      (∀ i, aeval w (P i) = 0) ∧
      (∀ Q : MvPolynomial ι k, aeval x Q ≠ 0 → aeval w Q ≠ 0) ∧
      AlgebraicIndependent k (w ∘ (Subtype.val : {i // i ∉ Set.range f} → ι)) ∧
      adjoin k (Set.range w) = ⊤ := by
  obtain ⟨v,hv,hc,hi⟩ := perturb_series P f x y hx hy hdet
  let R := PowerSeries S
  let L := FractionRing R
  let j := IsScalarTower.toAlgHom k R L
  have hj : Function.Injective j := IsFractionRing.injective R L
  let F := adjoin k (Set.range (j ∘ v))
  let w : ι → F := fun i => ⟨j (v i),subset_adjoin k _ (Set.mem_range_self i)⟩
  have hw (Q : MvPolynomial ι k) : F.val (aeval w Q) = j (aeval v Q) := by
    rw [comp_aeval_apply,comp_aeval_apply]
    rfl
  refine ⟨F,inferInstance,inferInstance,w,?_,?_,?_,?_⟩
  · intro i
    apply (show Function.Injective F.val from F.val.injective)
    rw [hw,hv,map_zero,map_zero]
  · intro Q hQ he
    have ht := hw Q
    rw [he,map_zero,← map_zero j] at ht
    have hzero := hj ht
    apply hQ
    rw [← constantCoeff_aeval hc,← hzero,map_zero]
  · apply AlgebraicIndependent.of_comp F.val
    exact hi.map (f := j) hj.injOn
  · apply lift_injective F
    rw [lift_adjoin,lift_top,← Set.range_comp]
    rfl

end ER.SeriesLift
