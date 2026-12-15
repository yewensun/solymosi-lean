import ER.RowCollision
import ER.RowTransfer
import ER.SeparatedLoss
import ER.PlaneMatching
import ER.GeometryBranches
import ER.TwistedLeading

/-!
# Row collisions with strict ramification excess

The numerical calculation, polynomial interpolation, and the transfer
of a single component to the row field over the two independent parameters
fit together without assuming geometric irreducibility of the extracted curve.
-/
namespace ER
open Program Separated

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {H : MvPolynomial (Fin 2) k}

theorem Separated.LargeRow.witness (h : LargeRow H) (strict : StrictAbsoluteGT)
    (hi : IndecompOver H) : RowWitness H := by
  intro L _ _ _ x y hxy
  have : CharZero L := Algebra.charZero_of_charZero k L
  have hx : Transcendental k x := hxy.transcendental 0
  have hy : Transcendental k y := hxy.transcendental 1
  obtain ⟨e⟩ := (h.2 L x hx).1
  obtain ⟨g,hg⟩ := e.copy_exists hx hy
  have hh := h.deficit_lt hi hxy e hg
  obtain ⟨E,_,_,z,w,hz,gen,he,gt⟩ :=
    RowOrder.exists_component strict (e.copy_degree hx hy hg) hh
  let : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,z,w,
    e.copy_eval hg he,hz,gen,gt⟩

theorem Separated.LargeRow.rowGT (h : LargeRow H) (strict : StrictAbsoluteGT)
    (restrict : RestrictGT) (down : DescendGT) (hn : ¬ SpecialOver H)
    (hi : IndecompOver H) : RowGT H := by
  have hd := not_special_degreeOf_ne_zero hn
  exact rowGT_of_witness restrict down (hd 1) (plane_matching hi hd) (h.witness strict hi)

theorem fixedGeometry_of_remaining (strict : StrictAbsoluteGT)
    (restrict : RestrictGT) (down : DescendGT)
    (mixed : ∀ F U V : MvPolynomial (Fin 2) k,
      ¬ SpecialOver F → IndecompOver F → MixedPair F U V →
      ¬ (Leading U 1 ∧ Leading V 0) → FixedGeometry F)
    (shape : ∀ F : MvPolynomial (Fin 2) k,
      ¬ SpecialOver F → IndecompOver F → RowShape F → FixedGeometry F)
    (hn : ¬ SpecialOver H) (hi : IndecompOver H) : FixedGeometry H := by
  refine fixedGeometry_of_branches strict ?_ shape
    (fun _ hF hI hL => hL.rowGT strict restrict down hF hI) hn hi
  intro F U V hF hI hM _
  by_cases hm : Leading U 1 ∧ Leading V 0
  · exact FixedGeometry.of_leading strict hF hM hm.1 hm.2
  exact mixed F U V hF hI hM hm

end ER
