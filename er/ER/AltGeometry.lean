import ER.AltMinor
import ER.AltLayout
import ER.AltEstimate
import ER.AltValued
import ER.AltRescale
import ER.VertexGT
import ER.VertexSpecialization
import ER.VertexPerturb
import ER.ShapeGrid

/-!
# The alternating critical point construction

The powers vary with the position in a path. Two chronological
determinants give the valuation inequality on the special fiber.
Perturbation makes the exterior coordinates independent while keeping
the same minor. The resulting component suffices for specialization.
-/
namespace ER
open MvPolynomial Program Separated
open IntermediateField UniformBombieriLang.BirationalTypes DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero k]
variable {H : Biv k}

namespace Alternating.Grid.Layout
variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
    {r : ℕ → ℕ} {x : Vertex a b m → E}

theorem power_gt (strict : StrictAbsoluteGT) (hs : L < s) (hr : ∀ i < L, 2 ≤ r i)
    (hx : ∀ i, aeval x (D.g.vertexPoly (D.powers k r) i) = 0)
    (hn : ∀ v, x v ≠ 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (D.powers k r i)) ≠ 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (D.g.cutProjection (D.g.trajectory x))) :
    GeneralType (boundaryField k (D.g.trajectory x)) E := by
  apply D.g.vertex_gt strict hx hy gen hp (D.multiplier_ne_zero (r := r) hn)
  intro O _ hb
  have hk : ∀ t : k, algebraMap k E t ∈ O :=
    fun t => hb _ ((boundaryField k (D.g.trajectory x)).algebraMap_mem t)
  have hw (j) : w O (x (D.g.pin j)) = 0 := by
    have he : x (D.g.pin j) ∈ boundaryField k (D.g.trajectory x) := by
      rw [boundaryField_eq, D.g.boundary_trajectory]
      exact subset_adjoin k _ ⟨j,rfl⟩
    exact w_eq_zero_of_mem O (hb _ he) (hb _ (inv_mem he))
  by_cases hu : ∀ v, w O (x v) = 0
  · exact .inr ⟨hu,D.estimate_units hr hn hk hu⟩
  obtain ⟨C,hC,hm⟩ := D.estimate hr hn hk
  have hle := D.valued_le hs hr hx hn hw (not_forall.mp hu)
  left
  refine ⟨C,hC,?_,?_⟩
  · rw [hm]
    omega
  · intro h
    have hlt := D.valued_lt hs hr hx hn hw h
    rw [hm]
    omega

variable [IsAlgClosed k]

theorem boundaryGT (strict : StrictAbsoluteGT) (desc : DescendGT) (spec : SpecialGT)
    (hK : 3 ≤ K) (hL : 3 ≤ L) (hs : L < s)
    (hn : ¬ SpecialOver H) (hi : IndecompOver H)
    (h : MovingFactor H) (h' : MovingFactor (Separated.flip H)) :
    D.g.BoundaryGT H := by
  obtain ⟨r,P,α,c,v,hr,hP,hc,hcoll⟩ := D.rescale h h'
  obtain ⟨x,p,hx,he,hy,hsep,hm⟩ := D.regular_minor k hK hL hr
  obtain ⟨S,_,_,y,hw,hnz,hd,hdet,hb,hg,ht⟩ := D.g.perturb_vertex (D.powers k r)
    x p D.pin_injective hsep he hx hy hm
  have hp := D.g.vertex_projection_independent hw hd hg ht
  have hgt := D.power_gt strict hs hr hw hnz hd hg hp
  have hpoly := funext hP
  refine D.g.boundary_of_vertex_minor desc spec hi (not_special_degreeOf_ne_zero hn 1) P y
    ?_ D.pin_injective hb hp hg hgt p hsep ?_ α c v hc hcoll
  · rw [hpoly]
    exact hw
  · rw [hpoly]
    exact hdet

end Alternating.Grid.Layout

theorem fixedGeometry_of_critical_curves [IsAlgClosed k]
    (strict : StrictAbsoluteGT) (desc : DescendGT) (spec : SpecialGT)
    (hn : ¬ SpecialOver H) (hi : IndecompOver H)
    (h : MovingFactor H) (h' : MovingFactor (Separated.flip H)) : FixedGeometry H := by
  refine .inr (.inr (.inr ?_))
  intro n hsize
  obtain ⟨a,b,hw,⟨D⟩⟩ := Alternating.Grid.exists_layout
    (K := 2*n) (L := 2*n) (s := 2*n+1) (m := altM n) (by omega) (by omega) rfl
  exact ⟨a,b,hw,D.g,false,D.boundaryGT strict desc spec (by omega) (by omega) (by omega)
    hn hi h h'⟩

/-- All alternatives, with no conditions on critical curves, leading
coefficients or the number of roots of a general slice. -/
theorem fixedGeometry [IsAlgClosed k] (strict : StrictAbsoluteGT) (restrict : RestrictGT)
    (desc : DescendGT) (spec : SpecialGT) (hn : ¬ SpecialOver H) (hi : IndecompOver H) :
    FixedGeometry H :=
  fixedGeometry_of_mixed strict restrict desc spec
    (fun _ => fixedGeometry_of_critical_curves strict desc spec) hn hi

end ER
