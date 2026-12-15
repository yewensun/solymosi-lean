import Solymosi.FlipChart
import Solymosi.FlipGT

/-! Incidence with an arbitrary complex polynomial at each gate. -/
namespace ER.NF.Program.Flip

open Filter MvPolynomial JointlyGeneric
open UniformBombieriLang.DynamicalSetting UniformBombieriLang.UniformBounds.GeneralPosition

variable {a b m d B : ℕ}

def Incident (g : Program a b m) (G : Fin m → Poly) (v : Base a b m → ℂ)
    (w : Incidence a b m B) : Prop :=
  Irred (fiber g G w.left w.right) w.locus ∧ w.locus.Nontrivial ∧
  w.point ∈ w.locus ∧ g.project w.point = v

variable {U : Ultrafilter (Index (Base a b m))}
variable {Z : Index (Base a b m) → Set (Fin (size a b m) → ℂ)}
variable {E : Type} [Field E] [Algebra (Ultra U) E] {ξ : Fin (size a b m) → E}
variable {F : ℕ → Fin m → Poly} {l r : Index (Base a b m) → Fin (width a b) → ℂ}

/-- The left and right endpoints are the images of the germs of their pins. -/
theorem limit_boundary (g : Program a b m) (hξ : LimitGeneric U Z ξ)
    (hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      Z t ⊆ fiber g (F t.1) (l t) (r t)) :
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
      Z t ⊆ fiber g (F t.1) (l t) (r t)) :
    (∀ j, cut ξ 0 j ∈ Set.range (algebraMap (Ultra U) E)) ∧
    (∀ j, cut ξ (Fin.last m) j ∈ Set.range (algebraMap (Ultra U) E)) := by
  obtain ⟨hl, hr⟩ := limit_boundary g hξ hZ
  exact ⟨fun j => ⟨_, (hl j).symm⟩, fun j => ⟨_, (hr j).symm⟩⟩

private theorem eval_slot_germ {F : ℕ → Poly} (hd : ∀ n, (F n).totalDegree ≤ d)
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
    (hd : ∀ n, ∀ i, (F n i).totalDegree ≤ d)
    (hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      Z t ⊆ fiber g (F t.1) (l t) (r t)) :
    g.toER.LocalEq (fun i => ultraPoly d (fun n => F n i) U) ξ := by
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
    let H := ultraPoly d (fun n => F n i) U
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
    rw [eval_slot_germ (F := fun n => F n i) (fun n => hd n i),
      eval_slot_germ (F := fun n => F n i) (fun n => hd n i)]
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
    (hd : ∀ n, ∀ i, (F n i).totalDegree ≤ d)
    (hind : AlgebraicIndependent k (point U))
    (hw : ∀ᶠ t in (U : Filter (Index (Base a b m))), Incident g (F t.1) t.2 (w t)) :
    g.toER.LocalEq (fun i => ultraPoly d (fun n => F n i) U) ξ ∧
    (∀ j, cut ξ 0 j ∈ Set.range (algebraMap (Ultra U) E)) ∧
    (∀ j, cut ξ (Fin.last m) j ∈ Set.range (algebraMap (Ultra U) E)) ∧
    AlgebraicIndependent k (g.cutProjection ξ) := by
  have hZ : ∀ᶠ t in (U : Filter (Index (Base a b m))),
      (w t).locus ⊆ fiber g (F t.1) (w t).left (w t).right := by
    filter_upwards [hw] with t ht
    obtain ⟨_, he⟩ := ht.1.1
    rw [he]
    exact fun _ hm => hm.1
  obtain ⟨hl, hr⟩ := limit_boundary_range g hξ hZ
  exact ⟨limit_compatible g hξ hd hZ, hl, hr,
    g.toER.limit_projection hξ hind (fun t => (w t).point) (hw.mono fun _ ht => ht.2.2)⟩

variable {ι : Type} {c : ℕ → ι → ℂ}

/-- The generic coefficient field is allowed to depend on the marked incidence. -/
def GenericSystem (g : Program a b m) (c : ℕ → ι → ℂ) (d : ℕ) (F : ℕ → Fin m → Poly) : Prop :=
  ∀ U : Ultrafilter (Index (Base a b m)), JointlyGeneric c U →
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : Algebra k (Ultra U))
      (H : Fin m → MvPolynomial (Fin 2) k),
      AlgebraicIndependent k (point U) ∧
      (∀ i, (H i).map (algebraMap k (Ultra U)) = ultraPoly d (fun n => F n i) U) ∧
      (∀ i, (H i).degreeOf 1 ≠ 0) ∧ g.toER.LocalGT H

theorem exceptional (lim : LimitGT) (restrict : RestrictGT) (g : Program a b m)
    (hd : ∀ n i, (F n i).totalDegree ≤ d)
    (hg : ∀ P : MvPolynomial ι ℂ,
      (∀ i, eval (c i) P = 0) ∨ ∀ᶠ i in atTop, eval (c i) P ≠ 0)
    (hgt : GenericSystem g c d F) (σ : ℕ) :
    ∃ D, ∀ᶠ i in atTop, Exceptional g (F i) D σ := by
  let N := ack 23 (σ+1)
  let good (n : ℕ) (v : Base a b m → ℂ) :=
    ∀ w : Incidence a b m N, Incident g (F n) v w → HasCoordinateForms w.locus
  have hgerm (U : Ultrafilter (Index (Base a b m))) (hu : JointlyGeneric c U) :
      ∃ᶠ t in (U : Filter (Index (Base a b m))), good t.1 t.2 := by
    unfold good
    apply frequently_forall_witness.mpr
    intro w hw
    by_contra hf
    obtain ⟨E,_,_,ξ,ht,hξ,hn⟩ := lim U (B := N) (fun i => (w i).locus)
      ((hw.and (not_frequently.mp hf)).mono fun i hi => ⟨⟨_,hi.1.1⟩,
        cutOutInWeight_iff_equation_parameters.mpr ⟨(w i).coeffs,rfl⟩, hi.2⟩)
    obtain ⟨k,_,_,_,H,hi,hm,hv,hgeom⟩ := hgt U hu
    let : Algebra k E :=
      ((algebraMap (Ultra U) E).comp (algebraMap k (Ultra U))).toAlgebra
    let : IsScalarTower k (Ultra U) E := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨hc,hl,hr,hp⟩ := limit_incident g (w := w) hξ hd hi hw
    have hc' : g.toER.LocalEq H ξ := by
      intro i
      refine ⟨(hc i).1, ?_⟩
      have eq := (hc i).2
      dsimp only at eq
      rw [← hm i, aeval_map_algebraMap, aeval_map_algebraMap] at eq
      exact eq
    exact hn (g.toER.pinned_of_local restrict hv hgeom (Ultra U) ht hc' hp hl hr)
  obtain ⟨D,hD⟩ := uniform_avoid c hg (fun n => {v | ¬good n v}) hgerm
  refine ⟨D,hD.mono ?_⟩
  rintro i ⟨P,hp,hd',hv⟩
  refine ⟨P,hp,hd',?_⟩
  intro l r Z hi hweight hz hn z hmem
  apply hv
  intro hg'
  obtain ⟨u,rfl⟩ := exists_equation_parameters hweight
  exact hn _ ((hg' ⟨l,r,u,z⟩ ⟨hi,hz,hmem,rfl⟩).dominates hz)

end ER.NF.Program.Flip
