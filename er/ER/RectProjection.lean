import ER.RectHistory
import ER.RowPoint

/-!
# Independence of the rectangular projection

At each gate a nonzero vertical derivative makes the outgoing vertical
coordinate algebraic over the incoming level and the horizontal output.
Starting at the top pins therefore recovers all columns up to algebraic
extension. A lower bound on the transcendence degree then proves that
the coordinates retained by the projection are independent.
-/

namespace ER.Rect

open Program
open MvPolynomial (aeval pderiv)
open Separated (specializeY derivative_specializeY aeval_specializeY)

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {H : MvPolynomial (Fin 2) k}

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

variable {n : ℕ} [NeZero n] {z : Fin (Size n) → E}

theorem projection_independent (hc : (program n).CutCompatible H z)
    (hy : ∀ i j : Fin n, aeval ![X z i j.succ,Y z i.succ j] (pderiv 1 H) ≠ 0)
    (hg : IntermediateField.adjoin k (Set.range z) = ⊤)
    (ht : ↑(Program.dim (n-1) (n-1) (n^2)) ≤ Algebra.trdeg k E) :
    AlgebraicIndependent k ((program n).cutProjection z) := by
  let L := IntermediateField.adjoin k (Set.range ((program n).cutProjection z))
  let T := (algebraicClosure L E).restrictScalars k
  have hf (p : Free n) : free z p ∈ T := by
    rw [free_eq_projection, Function.comp_apply]
    exact (algebraicClosure L E).algebraMap_mem
      (⟨_,IntermediateField.subset_adjoin k _ (Set.mem_range_self (freeEquiv n p))⟩ : L)
  have hx (i j) : X z i j ∈ T := hf (.inl (i,j))
  have hv (i j) : Y z i j ∈ T := by
    induction i using Fin.induction with
    | zero => exact hf (.inr j)
    | succ i ih =>
      have hl : aeval ![X z i j.succ,Y z i.succ j] H ∈ T := by
        rw [← equation hc i j]
        exact level_mem_of_pair T (hx _ _) ih
      have ha : IsAlgebraic (algebraicClosure L E) (Y z i.succ j) :=
        algebraic_of_vertical_derivative T (hx _ _) hl (hy i j)
      exact mem_algebraicClosure_iff.mpr (ha.restrictScalars L)
  have hs : IntermediateField.adjoin k (Set.range z) ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨q,rfl⟩
    rcases coordinate hc q with ⟨i,j,he⟩ | ⟨i,j,he⟩
    · exact he ▸ hx i j
    · exact he ▸ hv i j
  rw [hg] at hs
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((program n).cutProjection z))) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp
      ⟨fun x => mem_algebraicClosure_iff.mp (hs (IntermediateField.mem_top (x := x)))⟩
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k
    ((program n).cutProjection z) ?_).1
  simpa only [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, Program.dim] using ht

end ER.Rect
