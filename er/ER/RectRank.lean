import ER.RectHistory
import ER.Separated
import ER.SeparatedCritical

/-!
# Full row rank at a stationary rectangle

At a stationary history the two partial derivatives at a gate are the
same on both sides. A dependence of the gate differentials consequently
gives a quantity constant along each row and another constant down each
column. If nonzero, these constants factor the matrix of derivative
ratios into a row factor and a column factor.
-/

namespace ER.Rect

open Matrix

abbrev Gate (n : ℕ) := Fin n × Fin n
abbrev Interior (n : ℕ) := (Fin n × Fin (n-1)) ⊕ (Fin (n-1) × Fin n)

variable {n : ℕ} {K : Type} [Field K]

def beforeEdge (i : Fin (n-1)) : Fin n := ⟨i.val,by omega⟩
def afterEdge (i : Fin (n-1)) : Fin n := ⟨i.val+1,by omega⟩

/-- The internal edge at a fixed position is an output of the preceding
gate and an input of the following one. -/
def jac (A B : Fin n → Fin n → K) : Matrix (Gate n) (Interior n) K :=
  Matrix.of fun p q => Sum.elim
    (fun x =>
      (if p = (x.1,afterEdge x.2) then A p.1 p.2 else 0) -
      (if p = (x.1,beforeEdge x.2) then A p.1 p.2 else 0))
    (fun y =>
      (if p = (afterEdge y.1,y.2) then B p.1 p.2 else 0) -
      (if p = (beforeEdge y.1,y.2) then B p.1 p.2 else 0)) q

def NonseparableRatio (A B : Fin n → Fin n → K) : Prop :=
  ∃ i i' j j', A i j / B i j * (A i' j' / B i' j') ≠
    A i j' / B i j' * (A i' j / B i' j)

variable {A B : Fin n → Fin n → K}

theorem jac_injective (hA : ∀ i j, A i j ≠ 0) (hB : ∀ i j, B i j ≠ 0)
    (hm : NonseparableRatio A B) : Function.Injective (fun t => t ᵥ* jac A B) := by
  rw [vecMul_injective_iff]
  cases n with
  | zero => obtain ⟨i,_⟩ := hm; exact Fin.elim0 i
  | succ n =>
    let a : RectangleRank.Cell n n → K := fun p => A p.1 p.2
    let b : RectangleRank.Cell n n → K := fun p => B p.1 p.2
    have he : jac A B = RectangleRank.pinned a b := by
      ext p (⟨i,j⟩ | ⟨i,j⟩) <;> rfl
    rw [he]
    exact RectangleRank.pinned_independent (fun _ => hA _ _) (fun _ => hB _ _) hm

theorem rank_jac (hA : ∀ i j, A i j ≠ 0) (hB : ∀ i j, B i j ≠ 0)
    (hm : NonseparableRatio A B) : (jac A B).rank = n^2 := by
  rw [rank_eq_finrank_span_row, finrank_span_eq_card (vecMul_injective_iff.mp
    (jac_injective hA hB hm))]
  simp [Gate,sq]

/-- Choose a nonsingular set of columns from a full-row-rank matrix. -/
theorem minor_of_rank {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ K) (hM : M.rank = Fintype.card ι) :
    ∃ f : ι ↪ κ, (M.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨s,hs,hsp,hlin⟩ := exists_linearIndependent K (Set.range M.col)
  let _ := ((Set.finite_range M.col).subset hs).fintype
  have hcard : Fintype.card ι = Fintype.card s := by
    rw [← hM,rank_eq_finrank_span_cols,← hsp,← finrank_span_eq_card hlin,Subtype.range_coe]
  let e := Fintype.equivOfCardEq hcard
  choose r hr using fun x : s => show ∃ j, M.col j = x.val from hs x.property
  let f : ι ↪ κ := ⟨fun i => r (e i),fun i j h => e.injective
    (Subtype.ext ((hr (e i)).symm.trans ((congrArg M.col h).trans (hr (e j)))))⟩
  have he : (M.submatrix id f).col = Subtype.val ∘ e := by
    funext i
    exact hr (e i)
  refine ⟨f,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_cols_iff_isUnit,he]
  exact hlin.comp _ e.injective

theorem jac_minor (hA : ∀ i j, A i j ≠ 0) (hB : ∀ i j, B i j ≠ 0)
    (hm : NonseparableRatio A B) :
    ∃ f : Gate n ↪ Interior n, ((jac A B).submatrix id f).det ≠ 0 :=
  minor_of_rank _ (by rw [rank_jac hA hB hm]; simp [Gate,sq])

noncomputable section

open MvPolynomial Separated

variable {E : Type} [Field E] [Algebra K E] {H P : Biv K} {x y : Fin n → E}

def atPair (P : Biv K) (x y : Fin n → E) (i j : Fin n) : E :=
  aeval ![x i,y j] P

private def corner (P : Biv K) (i j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) K :=
  rename ![Sum.inl i, Sum.inr j] P

omit [Field E] in
private theorem pair_map (x y : Fin n → E) (i j : Fin n) :
    (Sum.elim x y) ∘ ![Sum.inl i,Sum.inr j] = ![x i,y j] := by
  funext r
  fin_cases r <;> rfl

private theorem aeval_corner (P : Biv K) (x y : Fin n → E) (i j : Fin n) :
    aeval (Sum.elim x y) (corner P i j) = atPair P x y i j := by
  rw [corner,aeval_rename,pair_map,atPair]

theorem pair_independent (hi : AlgebraicIndependent K (Sum.elim x y)) (i j : Fin n) :
    AlgebraicIndependent K ![x i,y j] := by
  rw [← pair_map]
  apply hi.comp
  intro p q h
  fin_cases p <;> fin_cases q
  · rfl
  · change Sum.inl i = Sum.inr j at h
    contradiction
  · change Sum.inr j = Sum.inl i at h
    contradiction
  · rfl

theorem atPair_ne_zero (hi : AlgebraicIndependent K (Sum.elim x y)) (hp : P ≠ 0)
    (i j : Fin n) : atPair P x y i j ≠ 0 :=
  mt (algebraicIndependent_iff.mp (pair_independent hi i j) P) hp

variable [CharZero K]

/-- A vanishing generic minor specializes to a vanishing minor at all
constant quadruples. Specializing one corner away from both partials
then separates the derivative quotient. -/
private theorem separated_of_cross
    (hn : ¬ SpecialOver H)
    (hc : ∀ x a y b : K,
      eval ![x,y] (pderiv 0 H) * eval ![a,b] (pderiv 0 H) *
        (eval ![x,b] (pderiv 1 H) * eval ![a,y] (pderiv 1 H)) =
      eval ![x,b] (pderiv 0 H) * eval ![a,y] (pderiv 0 H) *
        (eval ![x,y] (pderiv 1 H) * eval ![a,b] (pderiv 1 H))) :
    Separates H := by
  let P := pderiv 0 H
  let Q := pderiv 1 H
  have hex : ∃ z : Fin 2 → K, eval z (P*Q) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (partial_ne hn 0) (partial_ne hn 1)
      (MvPolynomial.funext fun z => by rw [h,map_zero])
  obtain ⟨z,hz⟩ := hex
  let a := z 0
  let b := z 1
  rw [show z = ![a,b] by funext i; fin_cases i <;> rfl,map_mul] at hz
  have hnP := left_ne_zero_of_mul hz
  have hnQ := right_ne_zero_of_mul hz
  have hx (R : Biv K) (u : K) :
      (specializeY (flip R) b).eval u = eval ![u,b] R := by
    rw [eval_specializeY,aeval_flip_ext,aeval_eq_eval]
  have hy (R : Biv K) (v : K) :
      (specializeY R a).eval v = eval ![a,v] R := by
    rw [eval_specializeY,aeval_eq_eval]
  refine ⟨specializeY (flip P) b * Polynomial.C (eval ![a,b] Q),specializeY P a,
    specializeY (flip Q) b * Polynomial.C (eval ![a,b] P),specializeY Q a,?_,?_,?_⟩
  · apply mul_ne_zero _ (Polynomial.C_ne_zero.mpr hnP)
    intro h
    exact hnQ (by rw [← hx Q a,h,Polynomial.eval_zero])
  · intro h
    exact hnQ (by rw [← hy Q b,h,Polynomial.eval_zero])
  · intro u v
    simp only [Polynomial.eval_mul,Polynomial.eval_C,hx,hy]
    unfold P Q
    convert hc u a v b using 1 <;> ring

theorem generic_minor (hn : ¬ SpecialOver H) (hn' : 2 ≤ n)
    (hi : AlgebraicIndependent K (Sum.elim x y)) :
    NonseparableRatio (atPair (pderiv 0 H) x y) (atPair (pderiv 1 H) x y) := by
  let r : Fin n := ⟨0,by omega⟩
  let s : Fin n := ⟨1,by omega⟩
  have hsr : s ≠ r := by intro he; exact one_ne_zero (congrArg Fin.val he)
  refine ⟨r,s,r,s,?_⟩
  intro he
  let P := pderiv 0 H
  let Q := pderiv 1 H
  have hq := atPair_ne_zero hi (partial_ne hn 1)
  rw [div_mul_div_comm,div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (hq r r) (hq s s)) (mul_ne_zero (hq r s) (hq s r))] at he
  have h : corner P r r * corner P s s * (corner Q r s * corner Q s r) =
      corner P r s * corner P s r * (corner Q r r * corner Q s s) := by
    apply hi
    simp only [map_mul,aeval_corner]
    exact he
  apply nonseparated hn
  apply separated_of_cross hn
  intro u a v b
  let X' : Fin n → K := fun i => if i = r then u else a
  let Y' : Fin n → K := fun j => if j = r then v else b
  have h' := congrArg (aeval (Sum.elim X' Y')) h
  simp only [map_mul,aeval_corner,atPair,aeval_eq_eval,X',Y',hsr,↓reduceIte] at h'
  exact h'

def stationaryJac (H : Biv K) (x y : Fin n → E) :=
  jac (atPair (pderiv 0 H) x y) (atPair (pderiv 1 H) x y)

theorem stationary_rank (hn : ¬ SpecialOver H) (hn' : 2 ≤ n)
    (hi : AlgebraicIndependent K (Sum.elim x y)) : (stationaryJac H x y).rank = n^2 :=
  rank_jac (atPair_ne_zero hi (partial_ne hn 0)) (atPair_ne_zero hi (partial_ne hn 1))
    (generic_minor hn hn' hi)

theorem stationary_minor (hn : ¬ SpecialOver H) (hn' : 2 ≤ n)
    (hi : AlgebraicIndependent K (Sum.elim x y)) :
    ∃ f : Gate n ↪ Interior n, ((stationaryJac H x y).submatrix id f).det ≠ 0 :=
  minor_of_rank _ (by rw [stationary_rank hn hn' hi]; simp [Gate,sq])

end
end ER.Rect
