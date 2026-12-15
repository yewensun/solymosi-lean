import Solymosi.Models
import ER.NF.GeometricModel

/-!
# Passing separated sums to the geometric generic polynomial

The slices F(X,0) and F(0,Y)−F(0,0) recover the summands with a fixed
choice of constant terms. This construction commutes with every change
of the coefficient ring. Finiteness of the support ensures that each
lower degree bound passes to the field of germs.
-/

namespace Solymosi
open Polynomial Filter ER.JointlyGeneric ER.NF

namespace SumModel

variable {R S : Type} [CommRing R] [CommRing S]

private noncomputable def left (F : MvPolynomial (Fin 2) R) : Polynomial R :=
  MvPolynomial.aeval ![X,0] F

private noncomputable def right (F : MvPolynomial (Fin 2) R) : Polynomial R :=
  MvPolynomial.aeval ![0,X] F - C ((left F).eval 0)

private noncomputable def join (u v : Polynomial R) : MvPolynomial (Fin 2) R :=
  aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) u +
  aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) v

private theorem map_left (i : R →+* S) (F : MvPolynomial (Fin 2) R) :
    (left F).map i = left (MvPolynomial.map i F) := by
  unfold left
  induction F using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => fin_cases j <;> simp [hp]

private theorem map_right (i : R →+* S) (F : MvPolynomial (Fin 2) R) :
    (right F).map i = right (MvPolynomial.map i F) := by
  have h : (MvPolynomial.aeval ![0,X] F).map i =
      MvPolynomial.aeval ![0,X] (MvPolynomial.map i F) := by
    induction F using MvPolynomial.induction_on with
    | C r => simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [hp,hq]
    | mul_X p j hp => fin_cases j <;> simp [hp]
  rw [right, right, Polynomial.map_sub, h, Polynomial.map_C,
    ← map_left, ← eval_map_apply, map_zero]

private theorem map_join (i : R →+* S) (u v : Polynomial R) :
    MvPolynomial.map i (join u v) = join (u.map i) (v.map i) := by
  have h (j : Fin 2) (p : Polynomial R) :
      MvPolynomial.map i (aeval (MvPolynomial.X j : MvPolynomial (Fin 2) R) p) =
        aeval (MvPolynomial.X j : MvPolynomial (Fin 2) S) (p.map i) := by
    induction p using Polynomial.induction_on with
    | C _ => simp
    | add _ _ hp hq => simp [hp,hq]
    | monomial _ _ _ => simp
  rw [join,join,map_add,h,h]

private theorem slices (u v : Polynomial ℂ) :
    left (addPoly u v) = u + C (v.eval 0) ∧
    right (addPoly u v) = v - C (v.eval 0) := by
  have h (j : Fin 2) (p : Polynomial ℂ) (z : Fin 2 → Polynomial ℂ) :
      MvPolynomial.aeval z (aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) p) =
      p.comp (z j) := by
    induction p using Polynomial.induction_on with
    | C _ => simp [Polynomial.algebraMap_eq]
    | add _ _ hp hq => simp [hp,hq]
    | monomial _ _ _ => simp [Polynomial.algebraMap_eq]
  have hl : left (addPoly u v) = u + C (v.eval 0) := by
    simp [left,addPoly,h]
  refine ⟨hl,?_⟩
  rw [right,hl]
  simp [addPoly,h]

private theorem recover (u v : Polynomial ℂ) :
    addPoly u v = join (left (addPoly u v)) (right (addPoly u v)) := by
  rw [(slices u v).1,(slices u v).2]
  unfold join addPoly
  rw [map_add, map_sub, aeval_C, aeval_C]
  ring

variable {σ : Type} {d : ℕ} {G : ℕ → ER.NF.Poly}

/-- A common finite support suffices even if the leading exponent varies. -/
theorem germ_degree (U : Ultrafilter (Index σ)) (p : Polynomial (Index σ → ℂ))
    {m : ℕ} (h : ∀ t : Index σ, m ≤ (p.map (specialize t)).natDegree) :
    m ≤ (p.map (germHom U)).natDegree := by
  let k := (p.map (germHom U)).natDegree
  have hev : ∀ᶠ t in (U : Filter (Index σ)),
      ∀ n ∈ p.support, k < n → p.coeff n t = 0 := by
    apply (eventually_all_finset _).mpr
    intro n _
    by_cases hn : k < n
    · have h₀ := coeff_eq_zero_of_natDegree_lt (p := p.map (germHom U)) hn
      rw [coeff_map] at h₀
      have hh : ∀ᶠ t in (U : Filter (Index σ)), p.coeff n t = 0 := Germ.coe_eq.mp h₀
      filter_upwards [hh] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ he => (hn he).elim
  obtain ⟨t,ht⟩ := hev.exists
  apply le_trans (h t)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_map]
  by_cases hi : n ∈ p.support
  · exact ht n hi hn
  · rw [notMem_support_iff.mp hi,map_zero]

private theorem transfer (U : Ultrafilter (Index σ)) {k : Type} [Field k]
    (f : k →+* Ultra U) (F : MvPolynomial (Fin 2) k)
    (he : MvPolynomial.map f F = ultraPoly d G U)
    (hd : ∀ i, (G i).totalDegree ≤ d)
    (h : ∀ i, ∃ u v : Polynomial ℂ, 2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ G i = addPoly u v) :
    ∃ u v : Polynomial k, 2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ F = addPoly u v := by
  let A := familyLift σ d G
  have ha (t : Index σ) : MvPolynomial.map (specialize t) A = G t.1 :=
    specialize_familyLift hd t
  have hrec : A = join (left A) (right A) := by
    apply MvPolynomial.ext
    intro m
    funext t
    have ht : MvPolynomial.map (specialize t) A =
        MvPolynomial.map (specialize t) (join (left A) (right A)) := by
      rw [map_join,map_left,map_right,ha]
      obtain ⟨u,v,_,_,hg⟩ := h t.1
      rw [hg]
      exact recover u v
    exact (MvPolynomial.coeff_map (specialize t) A m).symm.trans
      ((congrArg (fun P : MvPolynomial (Fin 2) ℂ => P.coeff m) ht).trans
        (MvPolynomial.coeff_map _ _ _))
  change MvPolynomial.map f F = MvPolynomial.map (germHom U) A at he
  refine ⟨left F,right F,?_,?_,?_⟩
  · rw [← natDegree_map f,map_left,he,← map_left]
    apply germ_degree
    intro t
    obtain ⟨u,v,hu,_,hg⟩ := h t.1
    rw [map_left,ha,hg,(slices u v).1,natDegree_add_C]
    exact hu
  · rw [← natDegree_map f,map_right,he,← map_right]
    apply germ_degree
    intro t
    obtain ⟨u,v,_,hv,hg⟩ := h t.1
    rw [map_right,ha,hg,(slices u v).2,natDegree_sub_C]
    exact hv
  · change F = join (left F) (right F)
    apply MvPolynomial.map_injective f f.injective
    rw [map_join,map_left,map_right,he,← map_left,← map_right,← map_join,← hrec]

end SumModel

/-- The same two lower degree bounds hold over the geometric coefficient field. -/
theorem geometricModel_add {d : ℕ} {G : ℕ → ER.NF.Poly}
    (hg : GenericFamily d G) (hd : ∀ i, (G i).totalDegree ≤ d)
    (h : ∀ i, ∃ u v : Polynomial ℂ, 2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ G i = addPoly u v) :
    ∃ u v : Polynomial (geometricCoefficientField hg),
      2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ geometricModel hg false = addPoly u v := by
  let U : Ultrafilter (Index Empty) :=
    Ultrafilter.map (fun n : ℕ => (n, 0)) (Ultrafilter.of atTop)
  have hU : Tendsto Prod.fst (U : Filter (Index Empty)) atTop := by
    unfold U
    rw [Ultrafilter.coe_map]
    exact tendsto_map' (tendsto_id'.mpr (Ultrafilter.of_le _))
  exact SumModel.transfer U (geometricEmbedding hg hU).toRingHom (geometricModel hg false)
    (map_geometricModel hg hU false hd) hd h

end Solymosi
