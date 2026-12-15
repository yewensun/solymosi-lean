import ER.LimitGeneric
import ER.GenericCut
import ER.GenericPolynomial
import ER.Spread

/-!
The generic point of a family of marked subvarieties obeys all gate equations
and boundary pins. Any polynomial relation on its projection also holds at
the marked point, which is generic over the coefficient field.
-/

namespace ER

open Filter MvPolynomial

namespace LimitGeneric

variable {I : Type} {U : Ultrafilter I} {N : ℕ} {Z : I → Set (Fin N → ℂ)}
variable {E : Type} [Field E] [Algebra (Germ (U : Filter I) ℂ) E] {ξ : Fin N → E}

/-- An equation holding at every moving point holds at the generic tuple. -/
theorem equation (hξ : LimitGeneric U Z ξ)
    (P Q : MvPolynomial (Fin N) (Germ (U : Filter I) ℂ))
    (h : ∀ x : I → Fin N → ℂ, (∀ᶠ i in (U : Filter I), x i ∈ Z i) →
      let w := fun j => (Germ.ofFun (fun i => x i j) : Germ (U : Filter I) ℂ)
      eval w P = eval w Q) :
    aeval ξ P = aeval ξ Q := by
  rw [← sub_eq_zero, ← map_sub, hξ]
  intro x hx
  rw [map_sub, sub_eq_zero]
  exact h x hx

/-- A coordinate fixed in each fiber is a scalar from the field of germs. -/
theorem pinned (hξ : LimitGeneric U Z ξ) (j : Fin N) (v : I → ℂ)
    (h : ∀ᶠ t in (U : Filter I), ∀ x ∈ Z t, x j = v t) :
    ξ j = algebraMap (Germ (U : Filter I) ℂ) E (Germ.ofFun v) := by
  rw [← aeval_X (R := Germ (U : Filter I) ℂ) ξ, ← aeval_C]
  apply hξ.equation
  intro x hx
  dsimp only
  rw [eval_X, eval_C]
  apply Germ.coe_eq.mpr
  filter_upwards [h, hx] with t ht hxt
  exact ht _ hxt

end LimitGeneric

namespace Program

open JointlyGeneric

variable {a b m d : ℕ}

theorem cutCompatible_map_iff {k K E : Type} [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]
    (g : Program a b m) {H : MvPolynomial (Fin 2) k} {ξ : Fin (size a b m) → E} :
    g.CutCompatible (H.map (algebraMap k K)) ξ ↔ g.CutCompatible H ξ := by
  simp only [CutCompatible, aeval_map_algebraMap]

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

private theorem eval_complexify_at (G : Poly) (v : Fin 2 → ℂ) :
    eval v (complexify G) = aeval v G := by
  rw [complexify, eval_map, aeval_eq_eval₂Hom]
  rfl

private theorem eval_slot_germ (hd : ∀ n, (complexify (F n)).totalDegree ≤ d)
    (U : Ultrafilter (Index (Base a b m)))
    (x : Index (Base a b m) → Fin (size a b m) → ℂ) (p q : Fin (size a b m)) :
    eval (fun j => germHom U (fun t => x t j))
      (rename ![p, q] (ultraPoly d (complexify ∘ F) U)) =
      germHom U (fun t => aeval ![x t p, x t q] (F t.1)) := by
  let w := fun j => germHom U (fun t => x t j)
  have he : w ∘ ![p, q] = ![w p, w q] := by funext j; fin_cases j <;> rfl
  rw [eval_rename, he]
  have h := ultraPoly_eval U (F := complexify ∘ F) hd (fun t => x t p) (fun t => x t q)
  simp only [Function.comp_apply, eval_complexify_at] at h
  exact h

/-- Transfer all equalities of an unpinned history to the generic tuple. -/
theorem limit_compatible (g : Program a b m) (hξ : LimitGeneric U Z ξ)
    (hd : ∀ n, (complexify (F n)).totalDegree ≤ d)
    (hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      Z t ⊆ g.fiber (F t.1) (l t) (r t)) :
    g.CutCompatible (ultraPoly d (complexify ∘ F) U) ξ := by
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
    let H := ultraPoly d (complexify ∘ F) U
    let P (s : Fin (m + 1)) := rename ![u s, v s] H
    have he (s : Fin (m + 1)) :
        aeval ξ (P s) = aeval ![cut ξ s (g.xSlot i), cut ξ s (g.ySlot i)] H := by
      have hh : ξ ∘ ![u s, v s] = ![cut ξ s (g.xSlot i), cut ξ s (g.ySlot i)] := by
        funext j
        fin_cases j <;> rfl
      rw [show P s = rename ![u s, v s] H from rfl, aeval_rename, hh]
    rw [← he, ← he]
    apply hξ.equation
    intro x hx
    change eval (fun j => germHom U (fun t => x t j)) (P i.castSucc) =
      eval (fun j => germHom U (fun t => x t j)) (P i.succ)
    unfold P H
    rw [eval_slot_germ hd, eval_slot_germ hd]
    apply Germ.coe_eq.mpr
    filter_upwards [hZ, hx] with t ht hxt
    exact ((ht hxt).2.2 i).2

/-- Indices of the initial tuple and the fresh X outputs in the full history. -/
def projectedCell (g : Program a b m) : Base a b m → Fin (size a b m) :=
  Sum.elim (cell 0) (fun i => cell i.succ (g.xSlot i))

private theorem project_comp {V : Type} (g : Program a b m) (ξ : Fin (size a b m) → V) :
    ξ ∘ g.projectedCell = g.cutProjection ξ := by
  funext j
  cases j <;> rfl

/-- A relation on the generic projection restricts to the marked projection.
Independence of the latter rules it out, also over the algebraic closure of
the coefficient field. -/
theorem limit_projection {k : Type} [Field k] [Algebra k (Ultra U)]
    [Algebra k E] [IsScalarTower k (Ultra U) E]
    (g : Program a b m) (hξ : LimitGeneric U Z ξ)
    (hind : AlgebraicIndependent k (point U))
    (z : Index (Base a b m) → Fin (size a b m) → ℂ)
    (hz : ∀ᶠ t in (U : Filter (Index (Base a b m))), z t ∈ Z t ∧ g.project (z t) = t.2) :
    AlgebraicIndependent k (g.cutProjection ξ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let Q := rename g.projectedCell (P.map (algebraMap k (Ultra U)))
  have hQ : aeval ξ Q = 0 := by
    unfold Q
    rw [aeval_rename, project_comp, aeval_map_algebraMap]
    exact hP
  have hm := (hξ Q).mp hQ z (hz.mono fun _ ht => ht.1)
  let w := fun j => (Germ.ofFun (fun t => z t j) : Ultra U)
  have he : w ∘ g.projectedCell = point U := by
    funext j
    apply Germ.coe_eq.mpr
    filter_upwards [hz] with t ht
    have hv := congrFun ht.2 j
    cases j <;> exact hv
  change eval w (rename g.projectedCell (P.map (algebraMap k (Ultra U)))) = 0 at hm
  rw [eval_rename, he, ← aeval_eq_eval, aeval_map_algebraMap] at hm
  exact algebraicIndependent_iff.mp hind P hm

/-- Transfer the equations, pinning and independence of the marked projection
directly from an incidence family. The base field can be any field over
which the marked point in the ultrapower is algebraically independent. -/
theorem limit_incident {k : Type} [Field k] [Algebra k (Ultra U)]
    [Algebra k E] [IsScalarTower k (Ultra U) E] {B : ℕ}
    {w : Index (Base a b m) → Incidence a b m B}
    (g : Program a b m) (hξ : LimitGeneric U (fun t => (w t).locus) ξ)
    (hd : ∀ n, (complexify (F n)).totalDegree ≤ d)
    (hind : AlgebraicIndependent k (point U))
    (hw : ∀ᶠ t in (U : Filter (Index (Base a b m))), g.Incident (F t.1) t.2 (w t)) :
    g.CutCompatible (ultraPoly d (complexify ∘ F) U) ξ ∧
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
    g.limit_projection hξ hind (fun t => (w t).point) (hw.mono fun _ ht => ht.2.2)⟩

end Program
end ER
