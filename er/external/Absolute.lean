import ER.AbsoluteGT
import Geometry

/-! Project 04 supplies the change of constant field for an arbitrary
absolute frame and the general-type criterion in the relative frame. -/

namespace ER.Project04
open IntermediateField w803620 AbsoluteFrame

theorem absoluteGT : AbsoluteGT := by
  classical
  intro k E _ _ _ _ A _ _ _ _ n l m z D f G fg hz hD alg hm hG hdiv
  let : CharZero A := Algebra.charZero_of_charZero k A
  let : CharZero E := Algebra.charZero_of_charZero k E
  let : Algebra.EssFiniteType k E := fg_top_iff.mp fg
  have fga : (⊤ : IntermediateField A E).FG :=
    fg_top_iff.mpr (.of_comp k A E)
  have fr : w387038 z D :=
    ⟨fg,hz,fun i j => (congrFun (congrFun hD i) j).trans Matrix.one_apply⟩
  obtain ⟨τ, _, y, hy⟩ := w695254.w163539 f alg
  obtain ⟨D', fr', _⟩ := (Top.w018664 A E fga τ y hy).1
  let j := AlgHom.id k E
  have hall : Algebra.IsAlgebraic (adjoin A (Set.range j)) E :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x,subset_adjoin A _ ⟨x,rfl⟩⟩ :
      adjoin A (Set.range j))⟩
  obtain ⟨φ,hφ,hchange⟩ := Top.w562918 k A E E j (Fin n) τ z D y D' fr fr' hall
  refine (Top.w050941 A E fga τ y D' fr' (Fin l) f).2 alg m hm (φ ^ m * G)
    (mul_ne_zero (pow_ne_zero _ hφ) hG) ?_
  intro O hO
  have ho : w927134 k O := ⟨hO.1,fun c => by
    rw [IsScalarTower.algebraMap_apply k A E]
    exact hO.2 _⟩
  have b : Bound O D m G f := by
    rcases Top.w482995 k E fg (Fin n) z D fr O ho with free | ⟨u,i,hu,hπ⟩
    · apply bound_of_unbounded O D m hm
      intro a
      obtain ⟨v,hv,h⟩ := free a
      rw [one_mul,pow_one] at h
      exact ⟨fun b => ⟨v b,hv b⟩,h⟩
    · exact hdiv O hO.1 hO.2 ⟨u,i,hu.1,hπ.1,hπ.2.1,hπ.2.2,hu.2.2⟩
  obtain ⟨u,hu⟩ := b
  let U := fun i => (u i : E)
  obtain ⟨v,hv,h⟩ := hchange O hO U (fun i => (u i).property)
  rw [one_mul,pow_one] at h
  change O.valuation (φ * w740347.w196953.J.w707046 D U) ≤ O.valuation (w740347.w196953.J.w707046 D' v) at h
  refine ⟨v,hv,?_⟩
  change O.valuation (φ ^ m * G) ≤ (height O f)⁻¹ * O.valuation (w740347.w196953.J.w707046 D' v) ^ m
  rw [le_inv_mul_iff₀ (one_pos.trans_le (one_le_height O f)), map_mul,
    mul_left_comm, mul_comm (height O f)]
  refine (mul_le_mul' le_rfl hu).trans ?_
  rw [map_pow, ← mul_pow, ← map_mul]
  exact pow_le_pow_left' h _

end ER.Project04
