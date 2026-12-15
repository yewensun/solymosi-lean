import ER.VertexSystem
import ER.PivotOrder
import ER.RowPoint

/-!
# The free projection of a vertex system

A trajectory reads the live vertices at every cut. Conversely, the starting
cut and the two outputs of every gate recover all the vertices. If the
vertical derivative at each output is nonzero, the vertical output is
algebraic over the incoming level and the horizontal output. This argument
allows a different polynomial at every gate.
-/

namespace ER.Program

open MvPolynomial (aeval pderiv)
open Separated (specializeY derivative_specializeY aeval_specializeY)

variable {a b m : ℕ} (g : Program a b m)
variable {k E : Type}

@[simp] theorem value_trajectory (x : Vertex a b m → E) : g.value (g.trajectory x) = x := by
  funext v
  rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> simp

theorem cutProjection_trajectory (x : Vertex a b m → E) :
    g.cutProjection (g.trajectory x) = x ∘ Sum.elim start outX := by
  funext j
  cases j <;> simp [cutProjection]

theorem boundary_trajectory (x : Vertex a b m → E) :
    boundaryValues (g.trajectory x) = x ∘ g.pin := by
  funext j
  cases j <;> simp [boundaryValues, pin, finish]

theorem range_trajectory_eq (x : Vertex a b m → E) :
    Set.range (g.trajectory x) = Set.range x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    exact Set.mem_range_self _
  rintro _ ⟨v,rfl⟩
  rw [← congrFun (g.value_trajectory x) v]
  rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [value_start]; exact Set.mem_range_self _
  · rw [value_outX]; exact Set.mem_range_self _
  · rw [value_outY]; exact Set.mem_range_self _

theorem trajectory_hasPins {I : Type} {x : Vertex a b m → E ⊕ I}
    (hx : ∀ j, ∃ t, x (g.pin j) = Sum.inl t) :
    ∀ j, ∃ t, boundaryValues (g.trajectory x) j = Sum.inl t := by
  rw [g.boundary_trajectory]
  exact hx

variable [Field k] [Field E] [Algebra k E]
variable {H : MvPolynomial (Fin 2) k}
variable {F : Fin m → MvPolynomial (Fin 2) k} {x : Vertex a b m → E}

theorem trajectory_compatible (hc : ∀ i, aeval x (g.vertexPoly (fun _ => H) i) = 0) :
    g.CutCompatible H (g.trajectory x) := by
  intro i
  constructor
  · intro j hx hy
    rw [cut_trajectory, cut_trajectory, g.live_next i j hx hy]
  · have h := hc i
    rw [aeval_vertexPoly, sub_eq_zero] at h
    simp only [cut_trajectory, live_outX, live_outY]
    exact h

private theorem algebraic_of_vertical_derivative (L : IntermediateField k E)
    {x y : E} (hx : x ∈ L) (hl : aeval ![x,y] H ∈ L)
    (hy : aeval ![x,y] (pderiv 1 H) ≠ 0) : IsAlgebraic L y := by
  let a : L := ⟨x,hx⟩
  let c : L := ⟨aeval ![x,y] H,hl⟩
  refine ⟨specializeY H a - Polynomial.C c, ?_, ?_⟩
  · intro he
    have hd := congrArg Polynomial.derivative (sub_eq_zero.mp he)
    rw [derivative_specializeY, Polynomial.derivative_C] at hd
    apply hy
    change aeval ![algebraMap L E a,y] (pderiv 1 H) = 0
    rw [← aeval_specializeY, hd, map_zero]
  · rw [map_sub, Polynomial.aeval_C, aeval_specializeY, sub_eq_zero]
    rfl

private theorem level_mem_of_pair (L : IntermediateField k E) {x y : E}
    (hx : x ∈ L) (hy : y ∈ L) : aeval ![x,y] H ∈ L := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    apply L.mul_mem hp
    fin_cases j
    · exact hx
    · exact hy

/-- Every vertex is algebraic over the sampled projection. No dimension
bound is needed for this part. -/
theorem vertex_algebraic (hc : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (v : Vertex a b m) :
    IsAlgebraic (IntermediateField.adjoin k (Set.range (g.cutProjection (g.trajectory x))))
      (x v) := by
  rw [cutProjection_trajectory]
  let P : Fin (width a b) ⊕ Fin m → E := x ∘ Sum.elim start outX
  let L := IntermediateField.adjoin k (Set.range P)
  let T := (algebraicClosure L E).restrictScalars k
  have hf (p) : P p ∈ T :=
    (algebraicClosure L E).algebraMap_mem
      (⟨_,IntermediateField.subset_adjoin k _ (Set.mem_range_self p)⟩ : L)
  have hlive (t : Fin (m+1)) : ∀ j, x (g.live t j) ∈ T := by
    induction t using Fin.induction with
    | zero =>
      intro j
      rw [live_zero]
      exact hf (.inl j)
    | succ i ih =>
      intro j
      have hx : x (outX i) ∈ T := hf (.inr i)
      by_cases h₁ : j = g.xSlot i
      · rw [h₁, live_outX]
        exact hx
      by_cases h₂ : j = g.ySlot i
      · rw [h₂, live_outY]
        have h := hc i
        rw [aeval_vertexPoly, sub_eq_zero] at h
        have hl : aeval ![x (outX i),x (outY i)] (F i) ∈ T := by
          rw [← h]
          exact level_mem_of_pair T (ih _) (ih _)
        have ha : IsAlgebraic (algebraicClosure L E) (x (outY i)) :=
          algebraic_of_vertical_derivative T hx hl (hy i)
        exact mem_algebraicClosure_iff.mpr (ha.restrictScalars L)
      rw [← g.live_next i j h₁ h₂]
      exact ih _
  apply mem_algebraicClosure_iff.mp
  rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact hf (.inl j)
  · exact hf (.inr i)
  · rw [← g.live_outY i]
    exact hlive _ _

/-- A trajectory satisfying transverse vertex equations and generating a
field of dimension at least the projection size has independent projection. -/
theorem vertex_projection_independent (hc : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (hg : IntermediateField.adjoin k (Set.range x) = ⊤)
    (ht : ↑(dim a b m) ≤ Algebra.trdeg k E) :
    AlgebraicIndependent k (g.cutProjection (g.trajectory x)) := by
  let P := g.cutProjection (g.trajectory x)
  let L := IntermediateField.adjoin k (Set.range P)
  have hs : IntermediateField.adjoin k (Set.range x) ≤ (algebraicClosure L E).restrictScalars k := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    exact mem_algebraicClosure_iff.mpr (g.vertex_algebraic hc hy v)
  rw [hg] at hs
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range P)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp
      ⟨fun z => mem_algebraicClosure_iff.mp (hs (IntermediateField.mem_top (x := z)))⟩
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k P ?_).1
  simpa only [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, dim] using ht

end ER.Program
