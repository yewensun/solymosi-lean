import ER.PlaneClosed
import ER.TensorIndependent
import ER.TensorSpecialize
import ER.RegularTensor

/-!
# Linear disjointness at an indecomposable plane level

The plane remains a domain over every extension of the level field.
For two subfields in the given ambient field the multiplication map is
injective once the first plane coordinate stays transcendental over the
second subfield.
-/

namespace ER

open IntermediateField MvPolynomial
open scoped TensorProduct

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E]
variable {x : Fin 2 → E} {H : MvPolynomial (Fin 2) k}

local notation "T" => (adjoin k {aeval x H})
local notation "P" => (adjoin T (Set.range x))

theorem plane_tensor_domain (hx : AlgebraicIndependent k x) (hH : IndecompOver H)
    (hd : H.degreeOf 1 ≠ 0) (L : Type*) [Field L] [Algebra T L] :
    IsDomain (P ⊗[T] L) := by
  have : CharZero T := Algebra.charZero_of_charZero k T
  exact TensorSpecialize.isDomain L
    (RegularTensor.isDomain (AlgebraicClosure T) (plane_fields hx hH hd).1)

theorem plane_independent (hx : AlgebraicIndependent k x) (hH : IndecompOver H)
    (hd : H.degreeOf 1 ≠ 0) (L : IntermediateField T E) (ht : Transcendental L (x 0)) :
    Function.Injective (Algebra.TensorProduct.lift (P).val L.val (fun _ _ => Commute.all _ _)) := by
  have : IsDomain (P ⊗[T] L) := plane_tensor_domain hx hH hd L
  exact TensorIndependent.lift_injective_of_tower (P).val (plane_fields hx hH hd).2 ht

/-- The same test for arbitrary embeddings into a common extension. -/
theorem plane_lift_injective (hx : AlgebraicIndependent k x) (hH : IndecompOver H)
    (hd : H.degreeOf 1 ≠ 0)
    {L K : Type*} [Field L] [Field K] [Algebra T L] [Algebra T K]
    (f : P →ₐ[T] K) (l : L →ₐ[T] K)
    (ht : Transcendental l.fieldRange (f ⟨x 0, subset_adjoin _ _ (Set.mem_range_self _)⟩)) :
    Function.Injective (Algebra.TensorProduct.lift f l (fun _ _ => Commute.all _ _)) := by
  have : IsDomain (P ⊗[T] L) := plane_tensor_domain hx hH hd L
  exact TensorIndependent.lift_injective f l (plane_fields hx hH hd).2 ht

end ER
