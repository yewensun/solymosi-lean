import Solymosi.FlipIncidence
import Solymosi.SumModel
import Solymosi.ModelBounds

/-!
# Alternating linear sums over the geometric coefficient field

The fixed slice at X = 0 recovers the nonlinear summand. We use the same
summand and the same coefficient embedding at every gate, including the
gates where the two operands of the table are interchanged.
-/
namespace Solymosi.Flip

open ER.NF ER.JointlyGeneric Filter

variable {d : ℕ} {G : ℕ → Poly}

section
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S]

private noncomputable def slice (F : MvPolynomial (Fin 2) R) : Polynomial R :=
  MvPolynomial.aeval ![0,X] F

private noncomputable def lin (q : Polynomial R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) q

private theorem map_slice (f : R →+* S) (F : MvPolynomial (Fin 2) R) :
    (slice F).map f = slice (MvPolynomial.map f F) := by
  unfold slice
  induction F using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => fin_cases j <;> simp [hp]

private theorem map_lin (f : R →+* S) (q : Polynomial R) :
    MvPolynomial.map f (lin q) = lin (q.map f) := by
  unfold lin
  rw [map_add,MvPolynomial.map_X]
  congr 1
  induction q using Polynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp,hq]
  | monomial _ _ _ => simp

private theorem slice_lin (q : Polynomial R) : slice (lin q) = q := by
  unfold slice lin
  rw [map_add,MvPolynomial.aeval_X,Matrix.cons_val_zero,zero_add]
  induction q using Polynomial.induction_on with
  | C _ => simp [Polynomial.algebraMap_eq]
  | add _ _ hp hq => simp [hp,hq]
  | monomial _ _ _ => simp [Polynomial.algebraMap_eq]

private theorem lin_eq {k : Type} [Field k] (q : Polynomial k) : addPoly X q = lin q := by
  simp only [addPoly,aeval_X,lin]

private theorem transfer {σ : Type} (U : Ultrafilter (Index σ)) {k : Type} [Field k]
    (f : k →+* Ultra U) (F : MvPolynomial (Fin 2) k)
    (he : MvPolynomial.map f F = ultraPoly d G U)
    (hd : ∀ i, (G i).totalDegree ≤ d)
    (h : ∀ i, ∃ q : Polynomial ℂ, 2 ≤ q.natDegree ∧ G i = addPoly X q) :
    ∃ q : Polynomial k, 2 ≤ q.natDegree ∧ F = lin q := by
  let A := familyLift σ d G
  have ha (t : Index σ) : MvPolynomial.map (specialize t) A = G t.1 :=
    specialize_familyLift hd t
  have hrec : A = lin (slice A) := by
    apply MvPolynomial.ext
    intro m
    funext t
    have ht : MvPolynomial.map (specialize t) A =
        MvPolynomial.map (specialize t) (lin (slice A)) := by
      obtain ⟨q,_,hg⟩ := h t.1
      rw [map_lin,map_slice,ha,hg,lin_eq,slice_lin]
    exact (MvPolynomial.coeff_map (specialize t) A m).symm.trans
      ((congrArg (fun P : MvPolynomial (Fin 2) ℂ => P.coeff m) ht).trans
        (MvPolynomial.coeff_map _ _ _))
  change MvPolynomial.map f F = MvPolynomial.map (germHom U) A at he
  refine ⟨slice F,?_,?_⟩
  · rw [← natDegree_map f,map_slice,he,← map_slice]
    apply SumModel.germ_degree
    intro t
    obtain ⟨q,hq,hg⟩ := h t.1
    rw [map_slice,ha,hg,lin_eq,slice_lin]
    exact hq
  · apply MvPolynomial.map_injective f f.injective
    rw [map_lin,map_slice,he,← map_slice,← map_lin,← hrec]

end

variable {K L s a b m : ℕ} [NeZero s]

def direction (D : ER.Alternating.Grid.Layout K L s a b m) (i : Fin m) : Bool :=
  if (D.e i).val.1.2 % 2 = 0 then false else true

open MvPolynomial

private theorem vertical {k : Type} [Field k] [Infinite k] (q : Polynomial k)
    (hq : 2 ≤ q.natDegree) (t : Bool) :
    (if t then ER.flipOver (lin q) else lin q).degreeOf 1 ≠ 0 := by
  let H := if t then ER.flipOver (lin q) else lin q
  intro hz
  have hi : 1 ∉ H.vars := fun hm => (mem_vars_iff_degreeOf_ne_zero.mp hm) hz
  have he (y : k) : eval ![0,y] H = eval ![0,0] H := by
    apply eval₂Hom_congr' rfl _ rfl
    intro j hj _
    fin_cases j
    · rfl
    · exact (hi hj).elim
  unfold H at he
  cases t
  · have hc : q = Polynomial.C (q.eval 0) := by
      apply Polynomial.funext
      intro y
      simpa [← lin_eq,eval_addPoly] using he y
    rw [hc,Polynomial.natDegree_C] at hq
    omega
  · simpa [ER.eval_flipOver,← lin_eq,eval_addPoly] using he 1

private theorem flip_lin {k : Type} [Field k] (q : Polynomial k) :
    ER.flipOver (lin q) = X 1 + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) q := by
  simp only [ER.flipOver,lin,map_add,rename_X,Equiv.swap_apply_left]
  congr 1
  induction q using Polynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp,hq]
  | monomial _ _ _ => simp

theorem genericSystem (hp : FlipGT) (D : ER.Alternating.Grid.Layout K L s a b m)
    (hs : L < s) (hg : GenericFamily d G) (hd : ∀ i, (G i).totalDegree ≤ d)
    (h : ∀ i, ∃ q : Polynomial ℂ, 2 ≤ q.natDegree ∧ G i = addPoly Polynomial.X q) :
    Program.Flip.GenericSystem (Program.ofER D.g) (coefficients d ∘ G) d
      (fun n i => orientation (direction D i) (G n)) := by
  intro U hu
  let := (geometricEmbedding hg hu.1).toRingHom.toAlgebra
  obtain ⟨q,hq,hgq⟩ := transfer U (geometricEmbedding hg hu.1).toRingHom
    (geometricModel hg false) (map_geometricModel hg hu.1 false hd) hd h
  let H := fun i => geometricModel hg (direction D i)
  refine ⟨geometricCoefficientField hg, inferInstance, inferInstance, inferInstance, H,
    geometricIndependent hg hu, fun i => map_geometricModel hg hu.1 (direction D i) hd, ?_, ?_⟩
  · intro i
    unfold H
    cases direction D i
    · rw [hgq]; exact vertical q hq false
    · rw [geometricModel_flip,hgq]; exact vertical q hq true
  · have hh : H = fun i => if (D.e i).val.1.2 % 2 = 0 then lin q
        else X 1 + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) (geometricCoefficientField hg)) q := by
      funext i
      unfold H direction
      split
      · exact hgq
      · rw [geometricModel_flip,hgq,flip_lin]
    rw [hh]
    exact hp D hs q hq

end Solymosi.Flip
