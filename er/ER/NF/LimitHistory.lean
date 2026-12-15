import ER.NF.Spread
import ER.LimitHistory

/-!
# Histories of complex collision polynomials at the generic point

The boundary coordinates and the marked projection are independent of
the choice of polynomial. For the gate equations we evaluate the complex
coefficient family directly in the field of germs.
-/

namespace ER.NF.Program

open Filter MvPolynomial JointlyGeneric

variable {a b m d : ℕ}

variable {U : Ultrafilter (Index (Base a b m))}
variable {Z : Index (Base a b m) → Set (Fin (size a b m) → ℂ)}
variable {E : Type} [Field E] [Algebra (Ultra U) E] {ξ : Fin (size a b m) → E}
variable {F : ℕ → Poly} {l r : Index (Base a b m) → Fin (width a b) → ℂ}

/-- The left and right endpoints are the images of the germs of their pins. -/
theorem limit_boundary (g : Program a b m) (hξ : LimitGeneric U Z ξ)
    (hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      Z t ⊆ g.fiber (F t.1) (l t) (r t)) :
    (∀ j, cut ξ 0 j = algebraMap (Ultra U) E (germHom U (fun t => l t j))) ∧
    (∀ j, cut ξ (Fin.last m) j = algebraMap (Ultra U) E (germHom U (fun t => r t j))) := by
  constructor
  · intro j
    apply hξ.pinned (cell 0 j) (fun t => l t j)
    filter_upwards [hZ] with t ht
    exact fun x hx => congrFun (ht hx).1 j
  · intro j
    apply hξ.pinned (cell (Fin.last m) j) (fun t => r t j)
    filter_upwards [hZ] with t ht
    exact fun x hx => congrFun (ht hx).2.1 j

theorem limit_boundary_range (g : Program a b m) (hξ : LimitGeneric U Z ξ)
    (hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      Z t ⊆ g.fiber (F t.1) (l t) (r t)) :
    (∀ j, cut ξ 0 j ∈ Set.range (algebraMap (Ultra U) E)) ∧
    (∀ j, cut ξ (Fin.last m) j ∈ Set.range (algebraMap (Ultra U) E)) := by
  obtain ⟨hl, hr⟩ := g.limit_boundary hξ hZ
  exact ⟨fun j => ⟨_, (hl j).symm⟩, fun j => ⟨_, (hr j).symm⟩⟩

private theorem eval_slot_germ (hd : ∀ n, (F n).totalDegree ≤ d)
    (U : Ultrafilter (Index (Base a b m)))
    (x : Index (Base a b m) → Fin (size a b m) → ℂ) (p q : Fin (size a b m)) :
    eval (fun j => germHom U (fun t => x t j))
      (rename ![p, q] (ultraPoly d F U)) =
      germHom U (fun t => aeval ![x t p, x t q] (F t.1)) := by
  let w := fun j => germHom U (fun t => x t j)
  have he : w ∘ ![p, q] = ![w p, w q] := by funext j; fin_cases j <;> rfl
  rw [eval_rename, he]
  simp only [aeval_eq_eval]
  exact ultraPoly_eval U hd (fun t => x t p) (fun t => x t q)

/-- Transfer all equalities of an unpinned history to the generic tuple. -/
theorem limit_compatible (g : Program a b m) (hξ : LimitGeneric U Z ξ)
    (hd : ∀ n, (F n).totalDegree ≤ d)
    (hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      Z t ⊆ g.fiber (F t.1) (l t) (r t)) :
    g.CutCompatible (ultraPoly d F U) ξ := by
  intro i
  constructor
  · intro j hj hk
    have h := hξ.equation (X (cell i.castSucc j)) (X (cell i.succ j))
    simp only [eval_X, aeval_X] at h
    apply h
    intro x hx
    apply Germ.coe_eq.mpr
    filter_upwards [hZ, hx] with t ht hxt
    exact ((ht hxt).2.2 i).1 j hj hk
  · let u (s : Fin (m + 1)) := cell s (g.xSlot i)
    let v (s : Fin (m + 1)) := cell s (g.ySlot i)
    let H := ultraPoly d F U
    let P (s : Fin (m + 1)) := rename ![u s, v s] H
    have he (s : Fin (m + 1)) :
        aeval ξ (P s) = aeval ![cut ξ s (g.xSlot i), cut ξ s (g.ySlot i)] H := by
      have hh : ξ ∘ ![u s, v s] = ![cut ξ s (g.xSlot i), cut ξ s (g.ySlot i)] := by
        funext j
        fin_cases j <;> rfl
      rw [show P s = rename ![u s, v s] H from rfl, aeval_rename, hh]
    refine (he i.castSucc).symm.trans (Eq.trans ?_ (he i.succ))
    apply hξ.equation
    intro x hx
    change eval (fun j => germHom U (fun t => x t j)) (P i.castSucc) =
      eval (fun j => germHom U (fun t => x t j)) (P i.succ)
    unfold P H
    rw [eval_slot_germ hd, eval_slot_germ hd]
    apply Germ.coe_eq.mpr
    filter_upwards [hZ, hx] with t ht hxt
    exact ((ht hxt).2.2 i).2

/-- Transfer the equations, pinning and independence of the marked projection
directly from an incidence family. The base field can be any field over
which the marked point in the ultrapower is algebraically independent. -/
theorem limit_incident {k : Type} [Field k] [Algebra k (Ultra U)]
    [Algebra k E] [IsScalarTower k (Ultra U) E] {B : ℕ}
    {w : Index (Base a b m) → Incidence a b m B}
    (g : Program a b m) (hξ : LimitGeneric U (fun t => (w t).locus) ξ)
    (hd : ∀ n, (F n).totalDegree ≤ d)
    (hind : AlgebraicIndependent k (point U))
    (hw : ∀ᶠ t in (U : Filter (Index (Base a b m))), g.Incident (F t.1) t.2 (w t)) :
    g.CutCompatible (ultraPoly d F U) ξ ∧
    (∀ j, cut ξ 0 j ∈ Set.range (algebraMap (Ultra U) E)) ∧
    (∀ j, cut ξ (Fin.last m) j ∈ Set.range (algebraMap (Ultra U) E)) ∧
    AlgebraicIndependent k (g.cutProjection ξ) := by
  have hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      (w t).locus ⊆ g.fiber (F t.1) (w t).left (w t).right := by
    filter_upwards [hw] with t ht
    obtain ⟨_, he⟩ := ht.1.1
    rw [he]
    exact fun _ hm => hm.1
  obtain ⟨hl, hr⟩ := g.limit_boundary_range hξ hZ
  exact ⟨g.limit_compatible hξ hd hZ, hl, hr,
    g.toER.limit_projection hξ hind (fun t => (w t).point) (hw.mono fun _ ht => ht.2.2)⟩

end ER.NF.Program
