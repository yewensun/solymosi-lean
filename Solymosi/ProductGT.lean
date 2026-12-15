import Solymosi.ProductGTFlow
import Solymosi.LinearGTVertex

/-!
# General type for products with two horizontal roots

At a nonzero flow the chronological tests give a gain at each of the
two occurrences of each horizontal pole. At zero flow all coordinates
are integral. The weights of the vertical derivatives then cancel
against the sampling normalizer, even if some derivatives vanish modulo
the valuation ideal.
-/

noncomputable section
namespace Solymosi

open ER ER.Program ER.DiscreteOrder MvPolynomial IntermediateField
open UniformBombieriLang.BirationalTypes (GeneralType)

variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero k]
    {a b m : ℕ} {g : Program a b m} {x : Vertex a b m → E}
    {u v : Polynomial k} {α β : k}

namespace ProductGeom

omit [CharZero k] in
theorem trans_pair (g : Program a b m) (ht : ∀ j, Transcendental k (x j))
    (i : Fin m) (t : Bool) (j : Fin 2) :
    Transcendental k (g.pairAt (g.trajectory x) i t j) := by
  cases t <;> fin_cases j <;>
    simp only [pairAt_trajectory_false, pairAt_trajectory_true] <;> exact ht _

def multiplier (g : Program a b m) (x : Vertex a b m → E)
    (u v : Polynomial k) (α β : k) : E :=
  ∏ i, (factor u v α β (g.pairAt (g.trajectory x) i true) *
    factor u v α β (g.pairAt (g.trajectory x) i false))

theorem vertical_ne (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ht : ∀ j, Transcendental k (x j)) (i : Fin m) :
    aeval ![x (outX i),x (outY i)] (pderiv 1 (mulPoly u v)) ≠ 0 := by
  rw [eval_vertical, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_ne_zero (eval_ne (ht _) hu) (deriv_ne (ht _) hv)

theorem slot_ne (g : Program a b m) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (ht : ∀ j, Transcendental k (x j))
    (i : Fin m) (t : Bool) :
    factor u v α β (g.pairAt (g.trajectory x) i t) ≠ 0 :=
  factor_ne ha hb (eval_ne (trans_pair g ht i t 0) hu) (deriv_ne (trans_pair g ht i t 1) hv)

theorem multiplier_ne (g : Program a b m) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (ht : ∀ j, Transcendental k (x j)) :
    multiplier g x u v α β ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (slot_ne g hu hv ha hb ht i true) (slot_ne g hu hv ha hb ht i false)

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

theorem multiplier_weight (g : Program a b m) (O : ValuationSubring E)
    [IsDiscreteValuationRing O] (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (ht : ∀ j, Transcendental k (x j)) :
    w O (multiplier g x u v α β) =
    ∑ i, (w O (factor u v α β (g.pairAt (g.trajectory x) i true)) +
          w O (factor u v α β (g.pairAt (g.trajectory x) i false))) := by
  have hn := slot_ne g hu hv ha hb ht
  rw [multiplier, w_prod O _ _ (fun i _ => mul_ne_zero (hn i true) (hn i false))]
  exact Finset.sum_congr rfl fun i _ => w_mul O (hn i true) (hn i false)

theorem regular_weight (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (ht : ∀ j, Transcendental k (x j))
    (hO : OverPins k (g.trajectory x) O)
    (hi : ∀ i, w O (Polynomial.aeval (x (g.inX i)) u) = 0)
    (ho : ∀ i, w O (Polynomial.aeval (x (outX i)) u) = 0) :
    w O (multiplier g x u v α β) =
      2 * w O (g.normalizerAt (fun _ => mulPoly u v) (g.trajectory x)) := by
  have hk : ∀ c : k, algebraMap k E c ∈ O :=
    fun c => hO _ ((boundaryField k (g.trajectory x)).algebraMap_mem c)
  let f := fun j => w O (Polynomial.aeval (x j) (Polynomial.derivative v))
  have hy := sum_y (g := g) f (pin_weight hO _)
  have hweight (i : Fin m) (t : Bool) :
      w O (factor u v α β (g.pairAt (g.trajectory x) i t)) =
      w O (Polynomial.aeval (g.pairAt (g.trajectory x) i t 1) (Polynomial.derivative v)) := by
    apply factor_regular hk ha hb hu (eval_ne (trans_pair g ht i t 0) hu)
      (deriv_ne (trans_pair g ht i t 1) hv)
    cases t
    · rw [pairAt_trajectory_false]; exact ho i
    · rw [pairAt_trajectory_true]; exact hi i
  have hN := congrArg (w O) (g.vertex_normalizer_sq (fun _ => mulPoly u v) x)
  rw [w_pow, w_pow, w_prod O _ _ (fun i _ => vertical_ne hu hv ht i)] at hN
  have he (i : Fin m) :
      w O (aeval ![x (outX i),x (outY i)] (pderiv 1 (mulPoly u v))) = f (outY i) := by
    rw [eval_vertical, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      w_mul O (eval_ne (ht _) hu) (deriv_ne (ht _) hv), ho, zero_add]
  simp only [he, Nat.cast_ofNat] at hN
  rw [multiplier_weight g O hu hv ha hb ht]
  simp only [hweight, Finset.sum_add_distrib]
  simp only [pairAt_trajectory_true, pairAt_trajectory_false]
  change ∑ i, f (g.inY i) + ∑ i, f (outY i) = _
  rw [hy, ← two_mul, ← hN]

theorem sufficient (flow : TwoPoles g) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (hne : α ≠ β)
    (hx : ∀ i, aeval x (g.vertexPoly (fun _ => mulPoly u v) i) = 0)
    (ht : ∀ j, Transcendental k (x j)) (hO : OverPins k (g.trajectory x) O) :
    g.VertexWeak (fun _ => mulPoly u v) x O (multiplier g x u v α β) := by
  rcases flow_cases flow hu hv hx ht hO with ⟨hr,hi,ho⟩ | hs
  · exact .inr ⟨hr,(regular_weight hu hv ha hb ht hO hi ho).le⟩
  have hk : ∀ c : k, algebraMap k E c ∈ O :=
    fun c => hO _ ((boundaryField k (g.trajectory x)).algebraMap_mem c)
  choose W hW hgain using fun i t => slot_gain g hk ha hb hne i t
    (eval_ne (trans_pair g ht i t 0) hu) (deriv_ne (trans_pair g ht i t 1) hv)
  have htotal : w O (multiplier g x u v α β) +
      ∑ i, (max (w O (x (g.inX i))) 0 + max (w O (x (outX i))) 0) ≤
      ∑ i, (W i true + W i false) := by
    rw [multiplier_weight g O hu hv ha hb ht, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := add_le_add (hgain i true) (hgain i false)
    rw [add_add_add_comm] at h
    rw [pairAt_trajectory_true, pairAt_trajectory_false] at h ⊢
    exact h
  left
  refine ⟨W,hW,?_,?_⟩
  · omega
  · intro _
    omega

end ProductGeom

open ProductGeom

/-- The geometric criterion for a product of two nonconstant univariates
over the actual boundary field. No coprimality of exponents is required. -/
theorem productGT (strict : StrictAbsoluteGT) (g : Program a b m)
    (flow : TwoPoles g) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (hne : α ≠ β)
    (hx : ∀ i, aeval x (g.vertexPoly (fun _ => mulPoly u v) i) = 0)
    (ht : ∀ j, Transcendental k (x j))
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x))) :
    GeneralType (boundaryField k (g.trajectory x)) E := by
  apply g.vertex_gt_weak strict hx (vertical_ne hu hv ht) gen hp
    (multiplier_ne g hu hv ha hb ht)
  intro O _ hO
  exact sufficient flow hu hv ha hb hne hx ht hO

end Solymosi
