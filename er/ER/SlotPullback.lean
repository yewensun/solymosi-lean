import ER.FixedGeometry
import ER.PinnedAdjoin
import ER.SeparatedDegree

/-!
# Pullback by separate polynomial substitutions

Substituting a nonconstant polynomial on each wire preserves independence of the
sampled entries of a history. Each original coordinate is algebraic over its
image, so the history field is algebraic over the transformed history field.
-/

namespace ER

noncomputable section

open MvPolynomial IntermediateField Separated UniformBombieriLang.BirationalTypes

variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k E]
variable {P Q : Polynomial k} {G H : Biv k}

/-- Substituting separately on the two wires commutes with evaluation over any
extension of the coefficient field. -/
theorem aeval_slot_subst (P Q : Polynomial k) (G : Biv k) (x y : E) :
    aeval ![x, y] (aeval ![xp P, yp Q] G) =
      aeval ![Polynomial.aeval x P, Polynomial.aeval y Q] G := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp [xp, yp, ← Polynomial.aeval_algHom_apply]

theorem eval_slot_subst (P Q : Polynomial k) (G : Biv k) (x y : k) :
    eval ![x, y] (aeval ![xp P, yp Q] G) =
      eval ![P.eval x, Q.eval y] G := by
  simpa only [aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using aeval_slot_subst P Q G x y

theorem eq_slot_subst_of_eval [Infinite k]
    (h : ∀ x y, eval ![x, y] H = eval ![P.eval x, Q.eval y] G) :
    H = aeval ![xp P, yp Q] G := by
  apply MvPolynomial.funext
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, eval_slot_subst, h]

theorem SpecialOver.slot_subst (h : SpecialOver G) (P Q : Polynomial k) :
    SpecialOver (aeval ![xp P, yp Q] G) := by
  rcases h with ⟨T, U, V, he⟩ | ⟨T, U, V, he⟩
  · exact Or.inl ⟨T, U.comp P, V.comp Q, fun x y => by
      rw [eval_slot_subst, he, Polynomial.eval_comp, Polynomial.eval_comp]⟩
  · exact Or.inr ⟨T, U.comp P, V.comp Q, fun x y => by
      rw [eval_slot_subst, he, Polynomial.eval_comp, Polynomial.eval_comp]⟩

theorem IndecompOver.of_slot_subst (h : IndecompOver H) (he : H = aeval ![xp P, yp Q] G) :
    IndecompOver G := by
  rintro ⟨F, T, ht, rfl⟩
  exact h ⟨aeval ![xp P, yp Q] F, T, ht, by rw [he, Polynomial.aeval_algHom_apply]⟩

/-- In the first separated family the second wire can be replaced by a single
variable, without changing the exponent or the three first-wire coefficients. -/
theorem slot_subst_formI (c : k) (A U Q V : Polynomial k) (n : ℕ) :
    C c + xp A * (xp U * yp Q + xp V) ^ n =
      aeval ![xp Polynomial.X, yp Q] (C c + xp A * (xp U * X 1 + xp V) ^ n) := by
  have hx (R : Polynomial k) : aeval ![xp Polynomial.X, yp Q] (xp R) = xp R := by
    rw [xp, ← Polynomial.aeval_algHom_apply, aeval_X]
    simp
  rw [map_add, aeval_C, map_mul, map_pow, map_add, map_mul, hx, hx, hx, aeval_X]
  rfl

/-- Reversing the orientation interchanges the two substitutions. -/
theorem flip_slot_subst (P Q : Polynomial k) (G : Biv k) :
    flipOver (aeval ![xp P, yp Q] G) =
      aeval ![xp Q, yp P] (flipOver G) := by
  change flip (aeval ![xp P, yp Q] G) = aeval ![xp Q, yp P] (flip G)
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp only [map_mul, hp] <;> simp

namespace Program

variable {a b m : ℕ} {g : Program a b m}

/-- The same substitution is applied to a given wire at every cut. -/
def slotPoly (a b : ℕ) (P Q : Polynomial k) (j : Fin (width a b)) : Polynomial k :=
  if j.val < a + 1 then P else Q

@[simp] theorem slotPoly_xSlot (g : Program a b m) (P Q : Polynomial k) (i : Fin m) :
    slotPoly a b P Q (g.xSlot i) = P :=
  ite_eq_left (g.row i).isLt

@[simp] theorem slotPoly_ySlot (g : Program a b m) (P Q : Polynomial k) (i : Fin m) :
    slotPoly a b P Q (g.ySlot i) = Q :=
  ite_eq_right (not_lt.mpr (Nat.le_add_right _ (g.col i).val))

theorem slotPoly_nonconstant (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0)
    (j : Fin (width a b)) : (slotPoly a b P Q j).natDegree ≠ 0 := by
  unfold slotPoly
  split <;> assumption

def slotHistory (P Q : Polynomial k) (z : Fin (size a b m) → E)
    (c : Fin (size a b m)) : E :=
  Polynomial.aeval (z c) (slotPoly a b P Q (finProdFinEquiv.symm c).2)

theorem cut_slotHistory (P Q : Polynomial k) (z : Fin (size a b m) → E)
    (t : Fin (m+1)) (j : Fin (width a b)) :
    cut (slotHistory P Q z) t j = Polynomial.aeval (cut z t j) (slotPoly a b P Q j) := by
  simp only [cut, cell, slotHistory, Equiv.symm_apply_apply]

variable {z : Fin (size a b m) → E}

theorem CutCompatible.slotHistory (h : g.CutCompatible H z)
    (he : H = aeval ![xp P, yp Q] G) : g.CutCompatible G (slotHistory P Q z) := by
  intro i
  obtain ⟨hs, hg⟩ := h i
  constructor
  · intro j hx hy
    rw [cut_slotHistory, cut_slotHistory, hs j hx hy]
  · rw [he, aeval_slot_subst, aeval_slot_subst] at hg
    simpa only [cut_slotHistory, slotPoly_xSlot, slotPoly_ySlot] using hg

theorem slotHistory_independent (hp : AlgebraicIndependent k (g.cutProjection z))
    (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0) :
    AlgebraicIndependent k (g.cutProjection (slotHistory P Q z)) := by
  let f : Fin (width a b) ⊕ Fin m → Polynomial k := Sum.elim (slotPoly a b P Q) (fun _ => P)
  have hd (i) : (f i).natDegree ≠ 0 := by
    cases i with
    | inl j => exact slotPoly_nonconstant hP hQ j
    | inr _ => exact hP
  have he : g.cutProjection (slotHistory P Q z) =
      fun i => Polynomial.aeval (g.cutProjection z i) (f i) := by
    funext i
    cases i <;> simp [cutProjection, f, cut_slotHistory]
  rw [he]
  apply hp.polynomial_aeval_of_transcendental
  intro i
  apply Polynomial.transcendental _ (hd i)
  rw [mem_nonZeroDivisors_iff_ne_zero, Polynomial.leadingCoeff_ne_zero]
  exact fun h => hd i (by rw [h, Polynomial.natDegree_zero])

variable [Algebra k L] [Algebra L E] [IsScalarTower k L E]

theorem slotHistory_pin (P Q : Polynomial k) {t : Fin (m+1)}
    (ht : ∀ j, cut z t j ∈ Set.range (algebraMap L E)) :
    ∀ j, cut (slotHistory P Q z) t j ∈ Set.range (algebraMap L E) := by
  intro j
  obtain ⟨c, hc⟩ := ht j
  rw [cut_slotHistory, ← hc, Polynomial.aeval_algebraMap_apply]
  exact Set.mem_range_self _

/-- Nonconstant coordinate maps are algebraic on source fields, even when the
chosen point is not generic. -/
theorem algebraic_of_slot_mem {A : IntermediateField L E} {x : E}
    (hP : P.natDegree ≠ 0) (hx : Polynomial.aeval x P ∈ A) : IsAlgebraic A x := by
  let c : A := ⟨_, hx⟩
  have : IsScalarTower k A E := .of_algebraMap_eq (fun _ => rfl)
  refine ⟨P.map (algebraMap k A) - Polynomial.C c, ?_, ?_⟩
  · intro h
    apply hP
    rw [← Polynomial.natDegree_map (algebraMap k A), sub_eq_zero.mp h, Polynomial.natDegree_C]
  · rw [map_sub, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C]
    exact sub_self _

theorem slotHistory_algebraic (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0)
    (hz : adjoin L (Set.range z) = ⊤) :
    Algebra.IsAlgebraic (adjoin L (Set.range (adjoin L (Set.range (slotHistory P Q z))).val)) E := by
  let M := adjoin L (Set.range (slotHistory P Q z))
  let A := adjoin L (Set.range M.val)
  have hle : adjoin L (Set.range z) ≤ (algebraicClosure A E).restrictScalars L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨c, rfl⟩
    apply mem_algebraicClosure_iff.mpr
    apply algebraic_of_slot_mem (slotPoly_nonconstant (a := a) (b := b)
      hP hQ (finProdFinEquiv.symm c).2)
    exact subset_adjoin L _ ⟨⟨slotHistory P Q z c, subset_adjoin L _ (Set.mem_range_self c)⟩, rfl⟩
  rw [hz] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hle (mem_top (x := x)))⟩

/-- General type pulls back along a nonconstant substitution on each wire. -/
theorem PinnedGT.pullback [CharZero k] (hg : g.PinnedGT G) (restrict : RestrictGT)
    (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0) (h : H = aeval ![xp P, yp Q] G) :
    g.PinnedGT H := by
  intro L E _ _ _ _ _ _ _ _ z hz hc hp hl hr
  let M := adjoin L (Set.range (slotHistory P Q z))
  have hm : GeneralType L M :=
    hg.adjoin_gt _ (hc.slotHistory h) (slotHistory_independent hp hP hQ)
      (slotHistory_pin P Q hl) (slotHistory_pin P Q hr)
  refine restrict L L E M M.val hm ?_ (slotHistory_algebraic hP hQ hz)
  rw [← hz]
  exact fg_adjoin_of_finite (Set.finite_range z)

theorem BoundaryGT.pullback [CharZero k] (hg : g.BoundaryGT G) (restrict : RestrictGT)
    (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0) (h : H = aeval ![xp P, yp Q] G) :
    g.BoundaryGT H :=
  boundary_of_pinned g ((pinned_of_boundary restrict g hg).pullback restrict hP hQ h)

end Program

/-- The same grid works after substitution. For the opposite orientation the
roles of the two univariate polynomials are exchanged. -/
theorem FixedGrid.pullback [CharZero k] {p m : ℕ} (hg : FixedGrid G p m) (restrict : RestrictGT)
    (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0) (h : H = aeval ![xp P, yp Q] G) :
    FixedGrid H p m := by
  obtain ⟨a, b, hw, g, t, hb⟩ := hg
  refine ⟨a, b, hw, g, t, ?_⟩
  cases t with
  | false => exact hb.pullback restrict hP hQ h
  | true =>
    apply hb.pullback restrict hQ hP
    rw [h]
    exact flip_slot_subst P Q G

end
end ER
