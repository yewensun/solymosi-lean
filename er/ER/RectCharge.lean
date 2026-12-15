import ER.PartialCharge
import ER.RectPole

/-!
# A charge test using one family of rectangular edges

Either edge direction generates the history field up to algebraic extension
over the pins. The sign of the slope chooses the direction in which strict
vanishing must be proved.
-/

namespace ER.Rect

open Program DiscreteOrder
open IntermediateField (adjoin subset_adjoin adjoin_le_iff)
open MvPolynomial (aeval)

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {n : ℕ} [NeZero n] {z : Fin (Size n) → E}
variable {H M : MvPolynomial (Fin 2) k} {s : ℤ} {r : ℕ}

private theorem level_mem (H : MvPolynomial (Fin 2) k) (L : IntermediateField k E)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) : aeval ![x,y] H ∈ L := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    apply L.mul_mem hp
    fin_cases j
    · exact hx
    · exact hy

theorem algebraic_of_level_left (hH : H.degreeOf 0 ≠ 0)
    {x y : E} (hy : Transcendental k y) (L : IntermediateField k E)
    (hyl : y ∈ L) (hl : aeval ![x,y] H ∈ L) : IsAlgebraic L x := by
  let t := Equiv.swap (0 : Fin 2) 1
  have hd : (MvPolynomial.rename t H).degreeOf 1 ≠ 0 := by
    have h := MvPolynomial.degreeOf_rename_of_injective (p := H) t.injective 0
    rw [show t 0 = 1 from Equiv.swap_apply_left _ _] at h
    exact h.symm ▸ hH
  apply algebraic_of_level hd hy L hyl
  have he : ![y,x] ∘ t = ![x,y] := by
    funext i
    fin_cases i <;> simp [t]
  rw [MvPolynomial.aeval_rename,he]
  exact hl

/-- If all edges of either direction are known, the gate equations recover
the opposite direction successively, starting at the corresponding pins. -/
theorem algebraic_over_edges {ι : Type} (y : ι → E)
    (hH : ∀ i, H.degreeOf i ≠ 0) (hc : (program n).CutCompatible H z)
    (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (ht : adjoin k (Set.range z) = ⊤)
    (h : (∀ i j, X z i j ∈ Set.range y) ∨ (∀ i j, Y z i j ∈ Set.range y)) :
    Algebra.IsAlgebraic (adjoin (boundaryField k z) (Set.range y)) E := by
  let L := adjoin (boundaryField k z) (Set.range y)
  let T := ((algebraicClosure L E).restrictScalars (boundaryField k z)).restrictScalars k
  have base (x : E) (hx : x ∈ L) : x ∈ T :=
    (algebraicClosure L E).algebraMap_mem (⟨x,hx⟩ : L)
  have pins (x : E) (hx : x ∈ boundaryField k z) : x ∈ T :=
    base x (L.algebraMap_mem (⟨x,hx⟩ : boundaryField k z))
  have known (x : E) (hx : x ∈ Set.range y) : x ∈ T := base x (subset_adjoin _ _ hx)
  have closed {x : E} (ha : IsAlgebraic T x) : x ∈ T := by
    change IsAlgebraic (algebraicClosure L E) x at ha
    exact mem_algebraicClosure_iff.mpr (ha.restrictScalars L)
  have all : (∀ i j, X z i j ∈ T) ∧ (∀ i j, Y z i j ∈ T) := by
    rcases h with h | h
    · have hx (i j) := known _ (h i j)
      refine ⟨hx,?_⟩
      intro i j
      induction i using Fin.induction with
      | zero => exact pins _ (y_top_mem z j)
      | succ i ih =>
        apply closed
        apply algebraic_of_level (hH 1) (x_transcendental hp i j.succ) T (hx i j.succ)
        rw [← equation hc i j]
        exact level_mem H T (hx i j.castSucc) ih
    · have hy (i j) := known _ (h i j)
      refine ⟨?_,hy⟩
      intro i j
      induction j using Fin.induction with
      | zero => exact pins _ (x_left_mem z i)
      | succ j ih =>
        apply closed
        apply algebraic_of_level_left (hH 0) (y_transcendental hc (hH 1) hp i.succ j) T
          (hy i.succ j)
        rw [← equation hc i j]
        exact level_mem H T ih (hy i.castSucc j)
  have hs : adjoin k (Set.range z) ≤ T := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨q,rfl⟩
    rcases coordinate hc q with ⟨i,j,hij⟩ | ⟨i,j,hij⟩
    · exact hij ▸ all.1 i j
    · exact hij ▸ all.2 i j
  rw [ht] at hs
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hs (IntermediateField.mem_top (x := x)))⟩

/-- The rectangular analogue of Program.Charged, with the selected poles. -/
def Charged (H M : MvPolynomial (Fin 2) k) (r n : ℕ) [NeZero n] (s : ℤ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (z : Fin (Size n) → K),
    (program n).CutCompatible H z → AlgebraicIndependent k ((program n).cutProjection z) →
    ∀ (O : ValuationSubring K) [IsDiscreteValuationRing O], OverPins k z O →
      ∀ u : Fin (n^2) → Bool → Rate,
        (∀ i t, FullRate O H ((program n).pairAt z i t) (u i t)) →
        (program n).PartialSufficient O M r z u (HasPole O s z)

theorem Charged.partial (h : Charged H M r n s) (hH : ∀ i, H.degreeOf i ≠ 0) :
    (program n).PartialCharged H M r (Fin n × Fin (n+1)) := by
  intro K _ _ x hc hp ht
  let y : Fin n × Fin (n+1) → K :=
    if s < 0 then fun p => X x p.1 p.2 else fun p => Y x p.2 p.1
  refine ⟨y,algebraic_over_edges y hH hc hp ht ?_,?_⟩
  · by_cases hs : s < 0
    · exact .inl (fun i j => ⟨(i,j),by simp [y,hs]⟩)
    · exact .inr (fun i j => ⟨(j,i),by simp [y,hs]⟩)
  intro O hO hb u hu
  apply (h K x hc hp O hb u hu).generators
  · rintro ⟨⟨i,j⟩,hpole⟩
    by_cases hs : s < 0
    · simp only [HasPole,hs,↓reduceIte]
      exact ⟨i,j,by simpa only [y,hs,↓reduceIte] using hpole⟩
    · simp only [HasPole,hs,↓reduceIte]
      exact ⟨j,i,by simpa only [y,hs,↓reduceIte] using hpole⟩
  · rintro hz ⟨i,j⟩
    cases j using Fin.cases with
    | zero =>
      by_cases hs : s < 0
      · rw [show y (i,0) = X x i 0 from by simp [y,hs],x_left]
        exact hz _
      · rw [show y (i,0) = Y x 0 i from by simp [y,hs],y_top]
        exact hz _
    | succ j =>
      by_cases hs : s < 0
      · rw [show y (i,j.succ) = X x i j.succ from by simp [y,hs],x_out]
        exact hz _
      · rw [show y (i,j.succ) = Y x j.succ i from by simp [y,hs],y_out]
        exact hz _

theorem Charged.boundary [CharZero k] (h : Charged H M r n s) (strict : StrictAbsoluteGT)
    (hH : ∀ i, H.degreeOf i ≠ 0) (hM : M ≠ 0) (hr : 0 < r) :
    (program n).BoundaryGT H :=
  (h.partial hH).boundary strict (ordered n) hH hM hr

end ER.Rect
