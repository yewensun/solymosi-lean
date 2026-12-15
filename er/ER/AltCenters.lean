import ER.SeparatedCritical

/-!
# Alternating critical centers over the original constant field

Starting over an extension gives a generic point on every critical curve.
For a fixed finite chain, all vanishing conditions and a product of finitely
many open conditions descend by the Nullstellensatz. An auxiliary value in
each vertical slice records that the slice remains nonconstant.
-/

namespace ER.Separated

open MvPolynomial

variable {k : Type} [Field k]

private theorem specialize_open [IsAlgClosed k] {E : Type} [Field E] [Algebra k E]
    {σ ι : Type} [Finite σ] [Fintype ι] (x : σ → E) (P : ι → MvPolynomial σ k)
    (hp : ∀ i, aeval x (P i) ≠ 0) :
    ∃ y : σ → k, (∀ Q : MvPolynomial σ k, aeval x Q = 0 → eval y Q = 0) ∧
      ∀ i, eval y (P i) ≠ 0 := by
  classical
  let I := RingHom.ker (aeval (R := k) x)
  have : I.IsPrime := RingHom.ker_isPrime _
  have hne : (∏ i, P i) ∉ I := by
    rw [RingHom.mem_ker, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) I,
    mem_vanishingIdeal_iff] at hne
  obtain ⟨y,hy,hp'⟩ := not_forall.mp hne |>.imp fun _ h => not_imp.mp h
  rw [aeval_eq_eval, map_prod] at hp'
  refine ⟨y, ?_, fun i => Finset.prod_ne_zero_iff.mp hp' i (Finset.mem_univ i)⟩
  intro Q hQ
  rw [← aeval_eq_eval]
  exact hy Q (RingHom.mem_ker.mpr hQ)

private theorem eval_rename_pair {E σ : Type} [Field E] [Algebra k E]
    (x : σ → E) (u v : σ) (Q : Biv k) :
    aeval x (rename ![u,v] Q) = aeval ![x u,x v] Q := by
  rw [aeval_rename]
  have he : x ∘ ![u,v] = ![x u,x v] := by funext j; fin_cases j <;> rfl
  rw [he]

variable [CharZero k] {F : Biv k}

private theorem slice_witness {E : Type} [Field E] [Algebra k E] [Infinite E]
    {x : E} (hx : Transcendental k x) (h : MovingFactor (flip F)) :
    ∃ y : E, aeval ![x,y] (pderiv 1 F) ≠ 0 := by
  obtain ⟨P,_,_,_,hn⟩ := h
  by_contra! he
  have hz : pderiv 1 F = 0 := by
    apply specializeY_injective hx
    apply Polynomial.funext
    intro y
    rw [eval_specializeY, eval_specializeY, he, map_zero]
  exact hn (by rw [flip_Xderiv,hz,map_zero]; exact dvd_zero _)

/-- The centers, together with witnesses that the vertical slices are
nonconstant, can be taken in the algebraically closed field itself. -/
theorem alternating_centers_base [IsAlgClosed k]
    (h : MovingFactor F) (h' : MovingFactor (flip F)) (L : ℕ) :
    ∃ c : ℕ → k, ∀ i < L,
      let H := if i % 2 = 0 then F else flip F
      eval ![c i,c (i+1)] (pderiv 1 H) = 0 ∧
      eval ![c i,c (i+1)] (pderiv 0 H) ≠ 0 ∧
      ∃ v : k, eval ![c i,v] (pderiv 1 H) ≠ 0 := by
  classical
  let E := AlgebraicClosure (RatFunc k)
  let x := algebraMap (RatFunc k) E RatFunc.X
  have hx : Transcendental k x := fun he => RatFunc.transcendental_X
    ((isAlgebraic_algebraMap_iff (algebraMap (RatFunc k) E).injective).mp he)
  obtain ⟨a,_,ha,hc⟩ := alternating_centers h h' hx
  let H (i : ℕ) := if i % 2 = 0 then F else flip F
  have hw (i : Fin L) : ∃ y : E, aeval ![a i,y] (pderiv 1 (H i)) ≠ 0 := by
    apply slice_witness (ha i)
    unfold H
    split
    · exact h'
    · rw [flip_flip]
      exact h
  choose v hv using hw
  let S := Fin (L+1) ⊕ Fin L
  let u (i : Fin L) : S := .inl i.castSucc
  let w (i : Fin L) : S := .inl i.succ
  let b (i : Fin L) : S := .inr i
  let z : S → E := Sum.elim (fun i => a i) v
  let Q (i : Fin L) := rename ![u i,w i] (pderiv 0 (H i)) *
    rename ![u i,b i] (pderiv 1 (H i))
  have hQ (i : Fin L) : aeval z (Q i) ≠ 0 := by
    rw [show Q i = _ * _ from rfl, map_mul, eval_rename_pair, eval_rename_pair]
    exact mul_ne_zero (hc i).2.2.1 (hv i)
  obtain ⟨y,hy,hn⟩ := specialize_open z Q hQ
  let c (j : ℕ) := if hj : j ≤ L then y (.inl ⟨j,Nat.lt_succ_of_le hj⟩) else 0
  refine ⟨c,?_⟩
  intro j hj
  let i : Fin L := ⟨j,hj⟩
  have e₀ : c j = y (u i) := dite_eq_left hj.le
  have e₁ : c (j+1) = y (w i) := dite_eq_left hj
  dsimp only
  rw [e₀,e₁]
  have he := hy (rename ![u i,w i] (pderiv 1 (H i)))
    (by rw [eval_rename_pair]; exact (hc i).2.1)
  have hh := hn i
  rw [← aeval_eq_eval, eval_rename_pair, aeval_eq_eval] at he
  unfold Q at hh
  rw [← aeval_eq_eval, map_mul, eval_rename_pair, eval_rename_pair,
    aeval_eq_eval, aeval_eq_eval] at hh
  exact ⟨he, left_ne_zero_of_mul hh, y (b i), right_ne_zero_of_mul hh⟩

open Polynomial (taylor)

omit [CharZero k] in
private theorem first_vertical_term {x y : k}
    (hz : eval ![x,y] (pderiv 1 F) = 0)
    (hv : ∃ v : k, eval ![x,v] (pderiv 1 F) ≠ 0) :
    ∃ r : ℕ, 2 ≤ r ∧ (taylor y (specializeY F x)).coeff r ≠ 0 ∧
      ∀ j, 0 < j → j < r → (taylor y (specializeY F x)).coeff j = 0 := by
  classical
  let p := specializeY F x
  have hd : p.natDegree ≠ 0 := by
    obtain ⟨v,hv⟩ := hv
    intro hc
    apply hv
    rw [← aeval_eq_eval, ← eval_specializeY, ← derivative_specializeY]
    change (Polynomial.derivative p).eval v = 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc, Polynomial.derivative_C, Polynomial.eval_zero]
  have he : ∃ j, 0 < j ∧ (taylor y p).coeff j ≠ 0 :=
    ⟨p.natDegree, Nat.pos_of_ne_zero hd, by
      rw [Polynomial.coeff_taylor_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr
        (fun h => hd (h ▸ Polynomial.natDegree_zero))⟩
  have hz' : (taylor y p).coeff 1 = 0 := by
    unfold p
    rw [Polynomial.taylor_coeff_one, derivative_specializeY, eval_specializeY, aeval_eq_eval, hz]
  obtain ⟨hpos,hne⟩ := Nat.find_spec he
  refine ⟨Nat.find he, ?_, hne, ?_⟩
  · have h1 : Nat.find he ≠ 1 := fun h => hne (h.symm ▸ hz')
    omega
  · intro j hj hlt
    exact by_contra fun hn => Nat.find_min he hlt ⟨hj,hn⟩

private theorem backward_sequence {A : Type} (L : ℕ) (a : A)
    (step : ∀ i, i < L → A → A) :
    ∃ z : ℕ → A, ∀ i (hi : i < L), z i = step i hi (z (i+1)) := by
  let z (i : ℕ) := if hi : i ≤ L then
    Nat.decreasingInduction (motive := fun _ _ => A) step a hi else a
  refine ⟨z,?_⟩
  intro i hi
  unfold z
  rw [dite_eq_left hi.le,dite_eq_left (show i+1 ≤ L from hi)]
  exact Nat.decreasingInduction_succ_left (motive := fun _ _ => A) step a hi hi.le

/-- The two positive weights and nonzero scales on neighboring vertices
normalize the lowest nonconstant part of the gate polynomial. Both are
chosen backwards, starting with weight and scale one at the last vertex. -/
theorem alternating_scales [IsAlgClosed k]
    (h : MovingFactor F) (h' : MovingFactor (flip F)) (L : ℕ) :
    ∃ (c s : ℕ → k) (w r : ℕ → ℕ), (∀ i, s i ≠ 0) ∧ (∀ i, 0 < w i) ∧
      ∀ i < L,
        let H := if i % 2 = 0 then F else flip F
        let p := taylor (c (i+1)) (specializeY H (c i))
        2 ≤ r i ∧ w i = r i * w (i+1) ∧
        eval ![c i,c (i+1)] (pderiv 0 H) ≠ 0 ∧
        (∀ j, 0 < j → j < r i → p.coeff j = 0) ∧
        p.coeff (r i) * s (i+1) ^ r i = eval ![c i,c (i+1)] (pderiv 0 H) * s i := by
  classical
  obtain ⟨c,hc⟩ := alternating_centers_base h h' L
  let H (i : ℕ) := if i % 2 = 0 then F else flip F
  let p (i : ℕ) := taylor (c (i+1)) (specializeY (H i) (c i))
  let d (i : ℕ) := eval ![c i,c (i+1)] (pderiv 0 (H i))
  have hr (i : ℕ) (hi : i < L) : ∃ r, 2 ≤ r ∧ (p i).coeff r ≠ 0 ∧
      ∀ j, 0 < j → j < r → (p i).coeff j = 0 :=
    first_vertical_term (hc i hi).1 (hc i hi).2.2
  choose! r hr using hr
  let A := {x : k // x ≠ 0} × {v : ℕ // 0 < v}
  let step (i : ℕ) (hi : i < L) (q : A) : A :=
    (⟨(p i).coeff (r i) * q.1.val ^ r i / d i,
        div_ne_zero (mul_ne_zero (hr i hi).2.1 (pow_ne_zero _ q.1.property)) (hc i hi).2.1⟩,
      ⟨r i * q.2.val,Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) (hr i hi).1)
        q.2.property⟩)
  obtain ⟨z,hz⟩ := backward_sequence L (⟨1,one_ne_zero⟩,⟨1,one_pos⟩) step
  refine ⟨c,fun i => (z i).1.val,fun i => (z i).2.val,r,
    fun i => (z i).1.property,fun i => (z i).2.property,?_⟩
  intro i hi
  refine ⟨(hr i hi).1,?_,(hc i hi).2.1,(hr i hi).2.2,?_⟩
  · exact congrArg (fun q : A => q.2.val) (hz i hi)
  · dsimp only
    rw [hz i hi]
    change _ = d i * ((p i).coeff (r i) * (z (i+1)).1.val ^ r i / d i)
    exact (mul_div_cancel₀ _ (show d i ≠ 0 from (hc i hi).2.1)).symm

end ER.Separated
