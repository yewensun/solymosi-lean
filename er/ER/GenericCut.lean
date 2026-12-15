import ER.Program
import ER.LevelAlgebraic
import ER.CutExchange
import ER.CutDerivative

/-!
Algebraic independence along a schedule. At a cut keep the whole tuple of
active coordinates together with past X inputs and future X outputs. At each
gate, first exchange the active Y using the level equation. Then swap the active
X and the fresh X, keeping the old X in the vacated auxiliary position.
-/

namespace ER.Program

open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {a b m : ℕ} {H : MvPolynomial (Fin 2) k}
variable {z : Fin (size a b m) → K}

/-- A cut of a history over an arbitrary extension field. -/
def cut (z : Fin (size a b m) → K) (t : Fin (m + 1)) : Fin (width a b) → K :=
  fun j => z (cell t j)

/-- The free coordinates used to project a history. -/
def cutProjection (g : Program a b m) (z : Fin (size a b m) → K) :
    Fin (width a b) ⊕ Fin m → K :=
  Sum.elim (cut z 0) (fun i => cut z i.succ (g.xSlot i))

/-- The unchanged positions and collision equation at each step. -/
def CutCompatible (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → K) : Prop :=
  ∀ i : Fin m,
    (∀ j, j ≠ g.xSlot i → j ≠ g.ySlot i → cut z i.castSucc j = cut z i.succ j) ∧
    aeval ![cut z i.castSucc (g.xSlot i), cut z i.castSucc (g.ySlot i)] H =
      aeval ![cut z i.succ (g.xSlot i), cut z i.succ (g.ySlot i)] H

theorem slots_ne (g : Program a b m) (i : Fin m) : g.xSlot i ≠ g.ySlot i := by
  intro h
  have he := congrArg Fin.val h
  change (g.row i).val = a + 1 + (g.col i).val at he
  omega

private theorem level_mem (H : MvPolynomial (Fin 2) k) (L : IntermediateField k K)
    {x y : K} (hx : x ∈ L) (hy : y ∈ L) : aeval ![x, y] H ∈ L := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact L.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    apply L.mul_mem hp
    fin_cases j
    · exact hx
    · exact hy

/-- The active coordinates and all as yet unused X outputs occupy distinct
positions in a single algebraically independent family. -/
private theorem cut_basis (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (t : Fin (m + 1)) :
    ∃ w : Fin (width a b) ⊕ Fin m → K, AlgebraicIndependent k w ∧
      (∀ j, w (.inl j) = cut z t j) ∧
      ∀ j : Fin m, t.val ≤ j.val → w (.inr j) = cut z j.succ (g.xSlot j) := by
  induction t using Fin.induction with
  | zero => exact ⟨g.cutProjection z, hp, fun _ => rfl, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨w, hw, hold, hfresh⟩ := ih
    let X : Fin (width a b) ⊕ Fin m := .inl (g.xSlot i)
    let Y : Fin (width a b) ⊕ Fin m := .inl (g.ySlot i)
    let R : Fin (width a b) ⊕ Fin m := .inr i
    let v := Function.update w Y (cut z i.succ (g.ySlot i))
    have hxy : X ≠ Y := fun he => g.slots_ne i (Sum.inl.inj he)
    have hx : v X = cut z i.castSucc (g.xSlot i) :=
      (Function.update_of_ne hxy _ _).trans (hold _)
    have hy : v Y = cut z i.succ (g.ySlot i) := Function.update_self _ _ _
    have hr : v R = cut z i.succ (g.xSlot i) :=
      (Function.update_of_ne (show R ≠ Y by simp [R, Y]) _ _).trans (hfresh i le_rfl)
    have hv : AlgebraicIndependent k v := by
      apply independent_of_algebraic_update hw
      let L := IntermediateField.adjoin k (Set.range v)
      have hvL (j) : v j ∈ L := IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
      have htrans : Transcendental k (cut z i.castSucc (g.xSlot i)) :=
        (hold (g.xSlot i)) ▸ hw.transcendental X
      change IsAlgebraic L (w (.inl (g.ySlot i)))
      rw [hold]
      refine algebraic_of_level hH htrans L (hx ▸ hvL X) ?_
      rw [(hc i).2]
      exact level_mem H L (hr ▸ hvL R) (hy ▸ hvL Y)
    refine ⟨v ∘ Equiv.swap X R, hv.comp _ (Equiv.swap X R).injective, ?_, ?_⟩
    · intro j
      rw [Function.comp_apply]
      by_cases hj : j = g.xSlot i
      · subst j
        change v (Equiv.swap X R X) = _
        rw [Equiv.swap_apply_left, hr]
      have hne : Sum.inl j ≠ X := fun he => hj (Sum.inl.inj he)
      rw [Equiv.swap_apply_of_ne_of_ne hne (by simp [R])]
      by_cases hj' : j = g.ySlot i
      · subst j
        exact hy
      have hne' : Sum.inl j ≠ Y := fun he => hj' (Sum.inl.inj he)
      exact (Function.update_of_ne hne' _ _).trans ((hold j).trans ((hc i).1 j hj hj'))
    · intro j hj
      have hji : j ≠ i := by simp only [Fin.val_succ] at hj; omega
      have hne : Sum.inr j ≠ R := fun he => hji (Sum.inr.inj he)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp [X]) hne]
      exact (Function.update_of_ne (show Sum.inr j ≠ Y by simp [Y]) _ _).trans
        (hfresh j (Nat.le_of_succ_le hj))

/-- Every live cut is algebraically independent over the coefficient field. -/
theorem cut_independent (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (t : Fin (m + 1)) : AlgebraicIndependent k (cut z t) := by
  obtain ⟨w, hw, he, _⟩ := g.cut_basis hH hc hp t
  have heq : w ∘ Sum.inl = cut z t := funext he
  rw [← heq]
  exact hw.comp _ Sum.inl_injective

/-- In particular, both the input and output slots of every gate are generic. -/
theorem slot_independent (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (t : Fin (m + 1)) (i : Fin m) :
    AlgebraicIndependent k ![cut z t (g.xSlot i), cut z t (g.ySlot i)] := by
  let e := ![g.xSlot i, g.ySlot i]
  have he : Function.Injective e := by
    intro p q h
    fin_cases p <;> fin_cases q
    · rfl
    · exact (g.slots_ne i h).elim
    · exact (g.slots_ne i h.symm).elim
    · rfl
  have heq : cut z t ∘ e = ![cut z t (g.xSlot i), cut z t (g.ySlot i)] := by
    funext j
    fin_cases j <;> rfl
  rw [← heq]
  exact (g.cut_independent hH hc hp t).comp e he

theorem slot_nonvanishing (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (t : Fin (m + 1)) (i : Fin m) {P : MvPolynomial (Fin 2) k} (hP : P ≠ 0) :
    aeval ![cut z t (g.xSlot i), cut z t (g.ySlot i)] P ≠ 0 :=
  fun he => hP (algebraicIndependent_iff.mp (g.slot_independent hH hc hp t i) P he)

/-- Both partials are nonzero on every slot of a generic history when the
polynomial depends on both variables and the characteristic is zero. -/
theorem slot_derivative_ne_zero [CharZero k] (g : Program a b m)
    (hH : ∀ j : Fin 2, H.degreeOf j ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (t : Fin (m + 1)) (i : Fin m) (j : Fin 2) :
    aeval ![cut z t (g.xSlot i), cut z t (g.ySlot i)] (pderiv j H) ≠ 0 :=
  g.slot_nonvanishing (hH 1) hc hp t i (pderiv_ne_zero_of_degreeOf (hH j))

/-- The whole history is algebraic over the initial cut and the successive
X outputs. Here we only need the transcendence of each fresh X. -/
theorem coordinate_algebraic (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (j : Fin (size a b m)) :
    IsAlgebraic (IntermediateField.adjoin k (Set.range (g.cutProjection z))) (z j) := by
  let L := IntermediateField.adjoin k (Set.range (g.cutProjection z))
  let M := (algebraicClosure L K).restrictScalars k
  have hbase (p : Fin (width a b) ⊕ Fin m) : g.cutProjection z p ∈ M := by
    have hpL : g.cutProjection z p ∈ L :=
      IntermediateField.subset_adjoin k _ (Set.mem_range_self p)
    exact (algebraicClosure L K).algebraMap_mem (⟨_, hpL⟩ : L)
  have hcut (t : Fin (m + 1)) : ∀ r, cut z t r ∈ M := by
    induction t using Fin.induction with
    | zero => exact fun r => hbase (.inl r)
    | succ i ih =>
      intro r
      have hx : cut z i.succ (g.xSlot i) ∈ M := hbase (.inr i)
      by_cases hr : r = g.xSlot i
      · exact hr.symm ▸ hx
      by_cases hs : r = g.ySlot i
      · subst r
        have hlevel : aeval ![cut z i.succ (g.xSlot i), cut z i.succ (g.ySlot i)] H ∈ M := by
          rw [← (hc i).2]
          exact level_mem H M (ih _) (ih _)
        have hy : IsAlgebraic (algebraicClosure L K) (cut z i.succ (g.ySlot i)) :=
          algebraic_of_level hH (hp.transcendental (.inr i)) M hx hlevel
        exact mem_algebraicClosure_iff.mpr (hy.restrictScalars L)
      · rw [← (hc i).1 r hr hs]
        exact ih _
  obtain ⟨⟨t, r⟩, rfl⟩ := (finProdFinEquiv (m := m + 1) (n := width a b)).surjective j
  exact mem_algebraicClosure_iff.mp (hcut t r)

/-- Adjoining all coordinates of the history to the field of the projection
gives a finite field extension. -/
theorem history_finite (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z)) :
    let L := IntermediateField.adjoin k (Set.range (g.cutProjection z))
    FiniteDimensional L (IntermediateField.adjoin L (Set.range z)) := by
  dsimp only
  have : Finite (Set.range z) := Set.finite_range z
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨j, rfl⟩
  exact (g.coordinate_algebraic hH hc hp j).isIntegral

theorem cut_eq_atTime (w : Fin (size a b m) → ℂ) (t : Fin (m + 1)) :
    cut w t = atTime w t := rfl

theorem cutProjection_eq_project (g : Program a b m) (w : Fin (size a b m) → ℂ) :
    g.cutProjection w = g.project w := rfl

theorem cutCompatible_iff (g : Program a b m) (F : Poly) (w : Fin (size a b m) → ℂ) :
    g.CutCompatible F w ↔
      ∀ i : Fin m, g.Compatible F i (atTime w i.castSucc) (atTime w i.succ) := Iff.rfl

end ER.Program
