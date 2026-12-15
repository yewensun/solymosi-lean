import Absolute
import ER.StrictPower
import ER.MaximalFrame

/-!
The strict test at divisors gives regularity at every valuation by project
04. Equality at a pole would produce a maximal Jacobian, and hence a
divisorial valuation. Quasicompactness then makes the tensor power uniform.
-/

namespace ER.Project04
open IntermediateField w803620 AbsoluteFrame FormFrame
open UniformBombieriLang.BirationalTypes

variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {n l m : ℕ}

omit [CharZero k] in
private theorem uniform_power (D : Fin n → Derivation k E E) (G : E) (hG : G ≠ 0)
    (f : Fin l → E)
    (strict : ∀ O : ValuationSubring E, w955610.Over k O → StrictBound O D m G f) :
    ∃ M : ℕ, 0 < M ∧ ∀ O : ValuationSubring E, w955610.Over k O →
      Bound O D (m*M) (G^M) f := by
  let C (N : ℕ) (O : ValuationSubring E) := ∀ M ≥ N, Bound O D (m*M) (G^M) f
  have hc (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) :
      ∃ (N : ℕ) (T : Set E), T.Finite ∧ T ⊆ O ∧ ∀ W : ValuationSubring E, T ⊆ W → C N W := by
    obtain ⟨N,_,hN⟩ := local_power D m G hG f O fun V hV => strict V (fun c => hV (hk c))
    exact ⟨N,hN⟩
  obtain ⟨U,hU⟩ := w740347.Val.w115587 C hc
  refine ⟨U.sup id + 1, Nat.succ_pos _, ?_⟩
  intro O ho
  obtain ⟨N,hN,h⟩ := hU O ho
  apply h
  exact (Finset.le_sup (f := id) hN).trans (Nat.le_succ _)

omit [CharZero k] in
private theorem strict_of_bound (O : ValuationSubring E) (D : Fin n → Derivation k E E)
    (G : E) (hG : G ≠ 0) (f : Fin l → E) (hb : Bound O D m G f) :
    StrictBound O D m G f := by
  obtain ⟨u,hu⟩ := hb
  exact ⟨u,(le_mul_of_one_le_right' (one_le_height O f)).trans hu,
    fun h => (lt_mul_of_one_lt_right (O.valuation.pos_iff.mpr hG) h).trans_le hu⟩

private theorem relative_strict (z : Fin n → E) (D : Fin n → Derivation k E E)
    (fr : w387038 z D) (f : Fin l → E)
    (alg : Algebra.IsAlgebraic (adjoin k (Set.range f)) E)
    (G : E) (hm : 0 < m) (hG : G ≠ 0)
    (dvr : ∀ O : ValuationSubring E, w927134 k O → StrictBound O D m G f) :
    GeneralType k E := by
  have reg : w161820 D m (fun _ => 1) G := by
    intro O ho
    obtain ⟨u,h,_⟩ := dvr O ho
    refine ⟨fun i => u i,fun i => (u i).property,?_⟩
    rw [one_mul]
    exact h
  have strict (O : ValuationSubring E) (hk : w955610.Over k O) : StrictBound O D m G f := by
    obtain ⟨u,hu,h⟩ := Top.w422468 k E fr.fg (Fin n) z D fr m hm G reg O hk
    rw [one_mul] at h
    change O.valuation G ≤ O.valuation (jacobian D u).det ^ m at h
    by_cases hs : 1 < height O f
    · by_contra hn
      have upper (v : Fin n → E) (hv : ∀ i, v i ∈ O) :
          O.valuation (jacobian D v).det ^ m ≤ O.valuation G := by
        by_contra! hlt
        exact hn ⟨fun i => ⟨v i,hv i⟩,hlt.le,fun _ => hlt⟩
      have hmax (v : Fin n → E) (hv : ∀ i, v i ∈ O) :
          O.valuation (jacobian D v).det ≤ O.valuation (jacobian D u).det := by
        exact (pow_le_pow_iff_left₀ zero_le zero_le hm.ne').mp ((upper _ hv).trans h)
      have hnz : (jacobian D u).det ≠ 0 := by
        intro he
        rw [he,map_zero,zero_pow hm.ne'] at h
        exact (O.valuation.pos_iff.mpr hG).not_ge h
      have hne : O ≠ ⊤ := by
        intro ht
        apply hs.not_ge
        apply (height_le_iff _ _ _).mpr
        exact ⟨le_rfl,fun i => (O.valuation_le_one_iff _).mpr (ht.ge (ValuationSubring.mem_top _))⟩
      obtain ⟨v,i,hv,_,hi,_,hp⟩ :=
        divisorial_of_max O hne hk z D fr.tb (Matrix.ext fr.dual) u hu hnz hmax
      exact hn (dvr O (Top.w103569 k E fr.fg _ O v i ⟨hv,hi,hp⟩).1)
    · exact ⟨fun i => ⟨u i,hu i⟩,h,fun h' => (hs h').elim⟩
  obtain ⟨M,hM,power⟩ := uniform_power D G hG f strict
  refine (Top.w050941 k E fr.fg (Fin n) z D fr (Fin l) f).2 alg (m*M)
    (Nat.mul_pos hm hM) (G^M) (pow_ne_zero _ hG) ?_
  intro O ho
  obtain ⟨u,hu⟩ := power O ho.2
  refine ⟨fun i => u i,fun i => (u i).property,?_⟩
  rw [le_inv_mul_iff₀ (show 0 < ht f O from one_pos.trans_le (one_le_height O f)),mul_comm]
  exact hu

/-- The absolute-frame criterion only requires strict vanishing where a
generator has a pole. The generators may be any finite tuple over which
the extension becomes algebraic. -/
theorem strictAbsoluteGT : StrictAbsoluteGT := by
  classical
  intro k E _ _ _ _ A _ _ _ _ n l m z D f G fg hz hD alg hm hG hdiv
  let : CharZero A := Algebra.charZero_of_charZero k A
  let : CharZero E := Algebra.charZero_of_charZero k E
  let : Algebra.EssFiniteType k E := fg_top_iff.mp fg
  have fga : (⊤ : IntermediateField A E).FG :=
    fg_top_iff.mpr (.of_comp k A E)
  have fr : w387038 z D :=
    ⟨fg,hz,fun i j => (congrFun (congrFun hD i) j).trans Matrix.one_apply⟩
  obtain ⟨τ, _, y₀, hy₀⟩ := w695254.w163539 f alg
  let r := Fintype.card τ
  let y := y₀ ∘ (Fintype.equivFin τ).symm
  have hy : IsTranscendenceBasis A y := hy₀.comp_equiv _
  obtain ⟨D', fr', _⟩ := (Top.w018664 A E fga (Fin r) y hy).1
  let j := AlgHom.id k E
  have hall : Algebra.IsAlgebraic (adjoin A (Set.range j)) E :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x,subset_adjoin A _ ⟨x,rfl⟩⟩ :
      adjoin A (Set.range j))⟩
  obtain ⟨φ,hφ,hchange⟩ := Top.w562918 k A E E j (Fin n) (Fin r) z D y D' fr fr' hall
  apply relative_strict y D' fr' f alg (φ ^ m * G) hm (mul_ne_zero (pow_ne_zero _ hφ) hG)
  · intro O hO
    have ho : w927134 k O := ⟨hO.1,fun c => by
      rw [IsScalarTower.algebraMap_apply k A E]
      exact hO.2 _⟩
    have b : StrictBound O D m G f := by
      rcases Top.w482995 k E fg (Fin n) z D fr O ho with free | ⟨u,i,hu,hπ⟩
      · apply strict_of_bound O D G hG
        apply bound_of_unbounded O D m hm
        intro a
        obtain ⟨v,hv,h⟩ := free a
        rw [one_mul,pow_one] at h
        exact ⟨fun b => ⟨v b,hv b⟩,h⟩
      · exact hdiv O hO.1 hO.2 ⟨u,i,hu.1,hπ.1,hπ.2.1,hπ.2.2,hu.2.2⟩
    obtain ⟨u,hu,hs⟩ := b
    let U := fun i => (u i : E)
    obtain ⟨v,hv,h⟩ := hchange O hO U (fun i => (u i).property)
    rw [one_mul,pow_one] at h
    change O.valuation (φ * (jacobian D U).det) ≤ O.valuation (jacobian D' v).det at h
    have hp := pow_le_pow_left' h m
    rw [map_mul,mul_pow] at hp
    refine ⟨fun i => ⟨v i,hv i⟩,?_,?_⟩
    · rw [map_mul,map_pow]
      exact (mul_le_mul' le_rfl hu).trans hp
    · intro ht
      rw [map_mul,map_pow]
      exact (mul_lt_mul_of_pos_left (hs ht) (pow_pos (O.valuation.pos_iff.mpr hφ) m)).trans_le hp

end ER.Project04
