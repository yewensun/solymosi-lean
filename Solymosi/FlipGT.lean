import Solymosi.FlipSpec

/-! Cut independence and transfer to a generated vertex field for local gate equations. -/
namespace ER.Program

open MvPolynomial IntermediateField UniformBombieriLang.BirationalTypes

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {a b m : ℕ} {H : Fin m → MvPolynomial (Fin 2) k}
variable {z : Fin (size a b m) → K}

/-- The unchanged positions and collision equation at each step. -/
def LocalEq (g : Program a b m) (H : Fin m → MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → K) : Prop :=
  ∀ i : Fin m,
    (∀ j, j ≠ g.xSlot i → j ≠ g.ySlot i → cut z i.castSucc j = cut z i.succ j) ∧
    aeval ![cut z i.castSucc (g.xSlot i), cut z i.castSucc (g.ySlot i)] (H i) =
      aeval ![cut z i.succ (g.xSlot i), cut z i.succ (g.ySlot i)] (H i)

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
private theorem local_basis (g : Program a b m) (hH : ∀ i, (H i).degreeOf 1 ≠ 0)
    (hc : g.LocalEq H z) (hp : AlgebraicIndependent k (g.cutProjection z))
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
      refine algebraic_of_level (hH i) htrans L (hx ▸ hvL X) ?_
      rw [(hc i).2]
      exact level_mem (H i) L (hr ▸ hvL R) (hy ▸ hvL Y)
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
theorem local_independent (g : Program a b m) (hH : ∀ i, (H i).degreeOf 1 ≠ 0)
    (hc : g.LocalEq H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (t : Fin (m + 1)) : AlgebraicIndependent k (cut z t) := by
  obtain ⟨w, hw, he, _⟩ := g.local_basis hH hc hp t
  have heq : w ∘ Sum.inl = cut z t := funext he
  rw [← heq]
  exact hw.comp _ Sum.inl_injective

theorem LocalEq.frame {g : Program a b m}
    (hc : g.LocalEq H z) : g.trajectory (g.value z) = z ∧
      ∀ i, aeval (g.value z) (g.vertexPoly H i) = 0 := by
  have h0 : g.CutCompatible (0 : MvPolynomial (Fin 2) k) z :=
    fun i => ⟨(hc i).1, by rw [map_zero, map_zero]⟩
  constructor
  · funext j
    obtain ⟨⟨t, r⟩, rfl⟩ := (finProdFinEquiv (m := m + 1) (n := width a b)).surjective j
    change cut (g.trajectory (g.value z)) t r = cut z t r
    rw [cut_trajectory, g.value_live h0]
  · intro i
    rw [aeval_vertexPoly, g.value_inX h0, g.value_inY h0, value_outX, value_outY,
      sub_eq_zero]
    exact (hc i).2

theorem LocalEq.transcendental {g : Program a b m} (hc : g.LocalEq H z)
    (hH : ∀ i, (H i).degreeOf 1 ≠ 0)
    (hp : AlgebraicIndependent k (g.cutProjection z))
    (j : Vertex a b m) : Transcendental k (g.value z j) := by
  have ht := g.local_independent hH hc hp
  rcases vertex_cases j with ⟨r,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [value_start]; exact (ht 0).transcendental _
  · rw [value_outX]; exact (ht i.succ).transcendental _
  · rw [value_outY]; exact (ht i.succ).transcendental _

def LocalGT (g : Program a b m) (F : Fin m → MvPolynomial (Fin 2) k) : Prop :=
  ∀ (M : Type) [Field M] [Algebra k M] (x : Vertex a b m → M),
    (∀ i, aeval x (g.vertexPoly F i) = 0) → adjoin k (Set.range x) = ⊤ →
    AlgebraicIndependent k (g.cutProjection (g.trajectory x)) →
    (∀ j, Transcendental k (x j)) →
    GeneralType (boundaryField k (g.trajectory x)) M

variable [CharZero k]

/-- Restrict to the extension containing the prescribed boundary values. -/
theorem pinned_of_local (restrict : RestrictGT) (g : Program a b m)
    (hH : ∀ i, (H i).degreeOf 1 ≠ 0) (gt : g.LocalGT H)
    (L : Type) [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K]
    (gen : adjoin L (Set.range z) = ⊤) (hc : g.LocalEq H z)
    (hp : AlgebraicIndependent k (g.cutProjection z))
    (hl : ∀ j, cut z 0 j ∈ Set.range (algebraMap L K))
    (hr : ∀ j, cut z (Fin.last m) j ∈ Set.range (algebraMap L K)) :
    GeneralType L K := by
  let M := adjoin k (Set.range z)
  let w : Fin (size a b m) → M := fun i => ⟨z i, subset_adjoin k _ (Set.mem_range_self i)⟩
  let f : M →ₐ[k] K := M.val
  have he (x y : M) (H : MvPolynomial (Fin 2) k) : f (aeval ![x,y] H) = aeval ![f x,f y] H := by
    have he' : f.comp (aeval ![x,y]) = aeval ![f x,f y] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      fin_cases i <;> rfl
    exact DFunLike.congr_fun he' H
  have hcomp : g.LocalEq H w := by
    intro i
    refine ⟨fun j h₁ h₂ => Subtype.ext ((hc i).1 j h₁ h₂), ?_⟩
    apply (show Function.Injective f from f.injective)
    rw [he, he]
    exact (hc i).2
  have hind : AlgebraicIndependent k (g.cutProjection w) := by
    apply AlgebraicIndependent.of_comp f
    have hw : f ∘ g.cutProjection w = g.cutProjection z := by
      funext i
      cases i <;> rfl
    rwa [hw]
  have ht : adjoin k (Set.range w) = ⊤ := by
    apply lift_injective M
    erw [lift_adjoin k M, lift_top, ← Set.range_comp]
    rfl
  obtain ⟨hw,hx⟩ := hcomp.frame
  have hgen : adjoin k (Set.range (g.value w)) = ⊤ := by
    rw [← g.range_trajectory_eq, hw, ht]
  have hgt := gt M (g.value w) hx hgen (by rw [hw]; exact hind)
    (hcomp.transcendental hH hind)
  rw [hw] at hgt
  let T := boundaryField k w
  let e := IsScalarTower.toAlgHom k L K
  have hle : T ≤ e.fieldRange.comap M.val := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact hl j
    · exact hr j
  let u : T →ₐ[k] e.fieldRange :=
    (M.val.comp T.val).codRestrict e.fieldRange.toSubalgebra (fun t => hle t.property)
  let ι := (AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp u
  have hi (a : T) : algebraMap L K (ι a) = M.val a :=
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply (u a))
  let : Algebra T L := ι.toRingHom.toAlgebra
  let : Algebra T K := (M.val.comp T.val).toRingHom.toAlgebra
  let htower : IsScalarTower T L K := IsScalarTower.of_algebraMap_eq (fun a => (hi a).symm)
  let j : M →ₐ[T] K := { M.val.toRingHom with commutes' := fun _ => rfl }
  have hj : adjoin L (Set.range j) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨w i,rfl⟩
  refine @restrict T L K M _ _ _ _ _ _ _ _ htower _ j hgt ?_ ?_
  · rw [← gen]; exact fg_adjoin_of_finite (Set.finite_range _)
  · rw [hj]
    constructor
    intro x
    exact isAlgebraic_algebraMap (⟨x,mem_top⟩ : (⊤ : IntermediateField L K))

end ER.Program
