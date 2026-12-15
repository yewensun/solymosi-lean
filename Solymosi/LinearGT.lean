import Solymosi.LinearGTGate
import Solymosi.LinearGTVertex
import Solymosi.FlipSpec

/-!
# Fixed geometry for a linear and a nonlinear summand

At poles the positive part of the path order gives strict loss. Without
poles a negative contact gives the required weak loss. In the remaining
case all coordinates are regular, and both the multiplier and the
normalizer have weight zero.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder MvPolynomial IntermediateField Solymosi Solymosi.AddWeights
open UniformBombieriLang.BirationalTypes (GeneralType)

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
  {q : Polynomial k} {x : Vertex a b m → E}
  {O : ValuationSubring E} [IsDiscreteValuationRing O]

theorem linRegular (hq : 2 ≤ q.natDegree) (ht : ∀ v, Transcendental k (x v))
    (hd : ∀ v, Data O q (x v)) (hu : ∀ v, W O q (x v) = 0) :
    D.g.VertexNonpos (D.linearEq q) x O (D.linTotal q x) := by
  right
  refine ⟨fun v => (hd v).nonpos.mp (hu v).le,?_,?_⟩
  · rw [D.linTotal_weight O hq ht]
    have hw (i : Fin m) (t : Bool) : w O (D.linMul q x i t) = 0 :=
      (D.linAt hd i t).2.L_zero (D.linAt (P := fun z => W O q z = 0) hu i t).2
    simp [hw]
  · intro i
    unfold linearEq
    split
    · rw [pairSum_pderiv_one]
      exact (hd _).zero (hu _)
    · rw [pairSum_pderiv_one,Polynomial.derivative_X,map_one,w_one]

variable [IsAlgClosed k]

theorem linLocal (hs : L < s) (hq : 2 ≤ q.natDegree)
    (hx : ∀ i, aeval x (D.g.vertexPoly (D.linearEq q) i) = 0)
    (ht : ∀ v, Transcendental k (x v)) (hb : OverPins k (D.g.trajectory x) O) :
    D.g.VertexNonpos (D.linearEq q) x O (D.linTotal q x) := by
  have hk : ∀ t : k, algebraMap k E t ∈ O :=
    fun t => hb _ ((boundaryField k (D.g.trajectory x)).algebraMap_mem t)
  have hd (v) : Data O q (x v) := data hk hq (ht v)
  have hw (j) : W O q (x (D.g.pin j)) = 0 := by
    apply (hd _).boundary
    intro c
    have he : x (D.g.pin j) ∈ boundaryField k (D.g.trajectory x) := by
      rw [boundaryField_eq, D.g.boundary_trajectory]
      exact subset_adjoin k _ ⟨j,rfl⟩
    have he' := sub_mem he ((boundaryField k (D.g.trajectory x)).algebraMap_mem c)
    exact w_eq_zero_of_mem O (hb _ he') (hb _ (inv_mem he'))
  by_cases hu : ∀ v, W O q (x v) = 0
  · exact D.linRegular hq ht hd hu
  left
  refine ⟨D.linC O q x,D.linChrono ht hd,?_⟩
  dsimp only
  by_cases hp : ∃ v, 0 < w O (x v)
  · obtain ⟨v,hv⟩ := hp
    have hn : true = false → ∀ v, W O q (x v) ≤ 0 := by simp
    have hg := D.linGate hk hq hx ht hd true hn
    have hpos : 0 < D.linWeight O q x true (D.v v) := by
      rw [linWeight_v]
      exact lt_of_lt_of_le ((hd v).pole.mpr hv) (le_max_left _ _)
    have hlt := D.loss_lt hs (fun i _ => linExp_ge hq true i) (D.linInterior hw true) hg
      ⟨(D.v v).1,(D.v v).2,hpos⟩
    have := D.linLossBound hq ht hd true hn
    exact ⟨by omega,fun _ => by omega⟩
  · obtain ⟨v,hv⟩ := not_forall.mp hu
    have hn : false = false → ∀ v, W O q (x v) ≤ 0 :=
      fun _ v => (hd v).nonpos.mpr (not_lt.mp fun h => hp ⟨v,h⟩)
    have hg := D.linGate hk hq hx ht hd false hn
    have hne : D.linWeight O q x false (D.v v) ≠ 0 := by
      rw [linWeight_v]
      exact hv
    have hle := D.loss_le hs (fun i _ => linExp_ge hq false i) (D.linInterior hw false) hg
      ⟨(D.v v).1,(D.v v).2,hne⟩
    have := D.linLossBound hq ht hd false hn
    exact ⟨by omega,fun h => (hp h).elim⟩

theorem linear_gt (strict : StrictAbsoluteGT) (hs : L < s) (hq : 2 ≤ q.natDegree)
    (hx : ∀ i, aeval x (D.g.vertexPoly (D.linearEq q) i) = 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (D.g.cutProjection (D.g.trajectory x)))
    (ht : ∀ v, Transcendental k (x v)) :
    GeneralType (boundaryField k (D.g.trajectory x)) E :=
  D.g.vertex_gt_nonpos strict hx (D.linDeriv_ne hq ht) gen hp (D.linTotal_ne hq ht)
    (fun _ _ hb => D.linLocal hs hq hx ht hb)

end ER.Alternating.Grid.Layout

namespace Solymosi

open MvPolynomial ER.Alternating.Grid.Layout

theorem flipGT (strict : ER.StrictAbsoluteGT) : FlipGT := by
  intro k _ _ _ K L s a b m _ D hs q hq E _ _ x hx gen hp ht
  refine D.linear_gt strict hs hq ?_ gen hp ht
  have he : D.linearEq q = (fun i =>
      if (D.e i).val.1.2 % 2 = 0 then X 0 + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) q
      else X 1 + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) q) := by
    funext i
    simp only [linearEq,pairSum,Polynomial.aeval_X,add_comm]
  rwa [he]

end Solymosi
