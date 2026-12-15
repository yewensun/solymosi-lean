import ER.LevelAlgebraic

/-!
# Three independent coordinates in a row collision

A fresh transcendental coordinate gives an independent triple. The level
equation forces the opposite second coordinate to remain transcendental
over the field containing both row parameters.
-/

namespace ER

open MvPolynomial

variable {k L E : Type} [Field k] [Field L] [Field E]
  [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
  {x y : L} {z w : E} {H : MvPolynomial (Fin 2) k}

private theorem pair_of_fresh (hxy : AlgebraicIndependent k ![x,y])
    (hz : Transcendental L z) (i : Fin 2) :
    AlgebraicIndependent k ![algebraMap L E (![x,y] i),z] := by
  let f := Sum.elim ![z] (algebraMap L E ∘ ![x,y])
  have hf : AlgebraicIndependent k f :=
    hxy.sumElim_comp (algebraicIndependent_iff_transcendental.mpr hz)
  let p : Fin 2 → Fin 1 ⊕ Fin 2 := ![Sum.inr i, Sum.inl 0]
  have hp : Function.Injective p := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [p]
  have he : f ∘ p = ![algebraMap L E (![x,y] i),z] := by
    funext r
    fin_cases r <;> rfl
  rw [← he]
  exact hf.comp p hp

private theorem level_mem_field (F : IntermediateField k E) (a b : E)
    (ha : a ∈ F) (hb : b ∈ F) (P : MvPolynomial (Fin 2) k) :
    aeval ![a,b] P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact F.algebraMap_mem c
  | add P Q hP hQ => rw [map_add]; exact F.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, aeval_X]
    apply F.mul_mem hP
    fin_cases i
    · exact ha
    · exact hb

theorem plane_triple (hd : H.degreeOf 1 ≠ 0) (hxy : AlgebraicIndependent k ![x,y])
    (he : aeval ![algebraMap L E x,z] H = aeval ![algebraMap L E y,w] H)
    (hz : Transcendental L z) :
    AlgebraicIndependent k ![algebraMap L E x,z] ∧
    AlgebraicIndependent k ![algebraMap L E y,w] ∧
    Transcendental (IntermediateField.adjoin k (Set.range ![algebraMap L E x,z]))
      (algebraMap L E y) := by
  have hxz : AlgebraicIndependent k ![algebraMap L E x,z] := pair_of_fresh hxy hz 0
  have hw : Transcendental L w := by
    intro hw
    let F := (algebraicClosure L E).restrictScalars k
    have hbase (t : L) : algebraMap L E t ∈ F := (algebraicClosure L E).algebraMap_mem t
    have hval : aeval ![algebraMap L E x,z] H ∈ F := by
      rw [he]
      exact level_mem_field F _ _ (hbase y) (mem_algebraicClosure_iff.mpr hw) _
    have hx : Transcendental k (algebraMap L E x) := hxz.transcendental 0
    have hz' : IsAlgebraic (algebraicClosure L E) z :=
      algebraic_of_level hd hx F (hbase x) hval
    exact hz (hz'.restrictScalars L)
  refine ⟨hxz, pair_of_fresh hxy hw 1, ?_⟩
  let f := Sum.elim ![z] (algebraMap L E ∘ ![x,y])
  have hf : AlgebraicIndependent k f :=
    hxy.sumElim_comp (algebraicIndependent_iff_transcendental.mpr hz)
  let p : Fin 2 → Fin 1 ⊕ Fin 2 := ![Sum.inr 0, Sum.inl 0]
  have hp : Sum.inr (1 : Fin 2) ∉ Set.range p := by
    rintro ⟨i,hi⟩
    fin_cases i <;> simp [p] at hi
  have eq : f ∘ p = ![algebraMap L E x,z] := by
    funext r
    fin_cases r <;> rfl
  have hy := hf.transcendental_adjoin hp
  rw [← Set.range_comp, eq] at hy
  exact IntermediateField.transcendental_adjoin_iff.mpr hy

end ER
