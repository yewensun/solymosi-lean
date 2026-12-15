import ER.StrictAbsoluteGT

/-!
# Uniform power of a strictly vanishing pluricanonical form

The coarsening below works for value groups of arbitrary rank. Applied at
the height of a nonintegral tuple it retains a pole of the tuple. Strict
vanishing there forces a finite power to control that height downstairs.
-/

namespace ER.AbsoluteFrame
open FormFrame

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n l : ℕ}

/-- A valuation overring retaining the given pole. -/
theorem overring (O : ValuationSubring E) (r : O.ValueGroup) (hr : 1 < r) :
    ∃ V : ValuationSubring E, O ≤ V ∧ ∀ x, x ∈ V ↔ ∀ N : ℕ, O.valuation x ^ N < r := by
  let S := {x : E | ∀ N : ℕ, O.valuation x ^ N < r}
  have hs : ∀ x ∈ O, x ∈ S := fun x hx _ =>
    lt_of_le_of_lt (pow_le_one₀ zero_le ((O.valuation_le_one_iff _).mpr hx)) hr
  let V : ValuationSubring E :=
    { carrier := S
      one_mem' := hs 1 O.one_mem
      zero_mem' := hs 0 O.zero_mem
      neg_mem' := fun {x} h N => by rw [O.valuation.map_neg]; exact h N
      add_mem' := fun {x y} hx hy N => by
        rcases le_total (O.valuation x) (O.valuation y) with h | h
        · exact lt_of_le_of_lt (pow_le_pow_left' (O.valuation.map_add_le h le_rfl) N) (hy N)
        · exact lt_of_le_of_lt (pow_le_pow_left' (O.valuation.map_add_le le_rfl h) N) (hx N)
      mul_mem' := fun {x y} hx hy N => by
        rw [map_mul]
        rcases le_total (O.valuation x) (O.valuation y) with h | h
        · have h' := hy (2 * N)
          rw [pow_mul, sq] at h'
          exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' h le_rfl) N) h'
        · have h' := hx (2 * N)
          rw [pow_mul, sq] at h'
          exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl h) N) h'
      mem_or_inv_mem' := fun x => (O.mem_or_inv_mem x).imp (hs _) (hs _) }
  exact ⟨V, fun x hx => hs x hx, fun _ => Iff.rfl⟩

/-- Inverting each coordinate not integral at O can only increase the
Jacobian value at any overring V where all coordinates were integral. -/
theorem integral_tuple {O V : ValuationSubring E} (hOV : O ≤ V)
    (D : Fin n → Derivation k E E) (u : Fin n → V) :
    ∃ v : Fin n → O, V.valuation (jacobian D (fun i => (u i : E))).det =
      V.valuation (jacobian D (fun i => (v i : E))).det := by
  classical
  let a (i : Fin n) := (u i : E)
  let b (i : Fin n) := if a i ∈ O then a i else (a i)⁻¹
  let c (i : Fin n) := if a i ∈ O then (1 : E) else -((a i)⁻¹ ^ 2)
  have hb (i) : b i ∈ O := by
    unfold b
    split_ifs with h
    · exact h
    · exact (O.mem_or_inv_mem _).resolve_left h
  have hc (i) : V.valuation (c i) = 1 := by
    unfold c
    split_ifs with h
    · exact map_one _
    · have hi := hOV ((O.mem_or_inv_mem _).resolve_left h)
      have ha : V.valuation (a i) ≤ 1 := (V.valuation_le_one_iff _).mpr (u i).property
      have han : a i ≠ 0 := fun e => h (e ▸ O.zero_mem)
      have hin := (V.valuation_le_one_iff _).mpr hi
      rw [map_inv₀] at hin
      have hone : V.valuation (a i) = 1 :=
        le_antisymm ha ((inv_le_one₀ ((V.valuation.pos_iff).mpr han)).mp hin)
      rw [V.valuation.map_neg, map_pow, map_inv₀, hone, inv_one, one_pow]
  have he : jacobian D b = Matrix.of fun i j => c j * jacobian D a i j := by
    ext i j
    simp only [jacobian, Matrix.of_apply, b, c]
    split_ifs <;> simp [Derivation.leibniz_inv]
  refine ⟨fun i => ⟨b i,hb i⟩, ?_⟩
  change V.valuation (jacobian D a).det = V.valuation (jacobian D b).det
  rw [he, Matrix.det_mul_row, map_mul, map_prod, Finset.prod_eq_one (fun i _ => hc i), one_mul]

/-- A power can be chosen locally in the topology of valuation subrings. -/
theorem local_power (D : Fin n → Derivation k E E) (m : ℕ) (G : E) (hG : G ≠ 0)
    (f : Fin l → E) (O : ValuationSubring E)
    (strict : ∀ V : ValuationSubring E, O ≤ V → StrictBound V D m G f) :
    ∃ N : ℕ, 0 < N ∧ ∃ T : Set E, T.Finite ∧ T ⊆ O ∧
      ∀ W : ValuationSubring E, T ⊆ W → ∀ M ≥ N, Bound W D (m*M) (G^M) f := by
  have hf : ∃ (u : Fin n → E) (a : E) (N : ℕ), 0 < N ∧ (∀ i, u i ∈ O) ∧
      G = a * (jacobian D u).det ^ m ∧ a ∈ O ∧ ∀ i, a ^ N * f i ∈ O := by
    rcases le_or_gt (height O f) 1 with h | h
    · obtain ⟨u,hu,_⟩ := strict O le_rfl
      rw [← map_pow, O.valuation_le_iff] at hu
      obtain ⟨a,ha⟩ := hu
      refine ⟨fun i => u i, a, 1, one_pos, fun i => (u i).property, ha.symm,
        a.property, fun i => ?_⟩
      rw [pow_one]
      exact O.mul_mem _ _ a.property ((O.valuation_le_one_iff _).mp ((le_height O f i).trans h))
    · obtain ⟨V,hOV,hV⟩ := overring O (height O f) h
      have hv : 1 < height V f := by
        obtain ⟨i,hi⟩ := (height_attained O f).resolve_left h.ne'
        by_contra! he
        have hm := (V.valuation_le_one_iff _).mp ((le_height V f i).trans he)
        exact (hV _ |>.mp hm 1).ne (by rw [pow_one, hi])
      obtain ⟨v,_,hle⟩ := strict V hOV
      obtain ⟨w,hw⟩ := integral_tuple hOV D v
      let u := fun i => (w i : E)
      let b := (jacobian D u).det ^ m
      have hb : V.valuation G < V.valuation b := by
        unfold b
        rw [map_pow, show V.valuation (jacobian D u).det = _ from hw.symm]
        exact hle hv
      let a := G / b
      have hn : b ≠ 0 := V.valuation.pos_iff.mp (zero_le.trans_lt hb)
      have hi : 1 < V.valuation (b/G) := by
        rw [map_div₀, one_lt_div₀ (V.valuation.pos_iff.mpr hG)]
        exact hb
      have hout : b/G ∉ V := fun hh => hi.not_ge ((V.valuation_le_one_iff _).mpr hh)
      rw [hV] at hout
      push Not at hout
      obtain ⟨N,hN⟩ := hout
      have hN0 : 0 < N := by
        by_contra! h'
        rw [Nat.eq_zero_of_le_zero h',pow_zero] at hN
        exact h.not_ge hN
      have ha : a ∈ O := by
        have hm : b/G ∉ O := fun hm => hi.not_ge ((V.valuation_le_one_iff _).mpr (hOV hm))
        rw [show a = (b/G)⁻¹ from (inv_div _ _).symm]
        exact ((O.mem_or_inv_mem _).resolve_left hm)
      refine ⟨u,a,N,hN0,fun i => (w i).property, (div_mul_cancel₀ G hn).symm,ha,fun i => ?_⟩
      have ha' : a = (b/G)⁻¹ := (inv_div _ _).symm
      rw [ha', ← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow]
      exact inv_mul_le_one_of_le₀ ((le_height O f i).trans hN) zero_le
  obtain ⟨u,a,N,hN,hu,he,ha,hf'⟩ := hf
  let T : Set E := Set.insert a (Set.range u ∪ Set.range (fun i => a^N * f i))
  have hT : T.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  have hsub : T ⊆ O := Set.insert_subset ha (Set.union_subset
    (Set.range_subset_iff.mpr hu) (Set.range_subset_iff.mpr hf'))
  refine ⟨N,hN,T,hT,hsub,?_⟩
  intro W hW M hM
  obtain ⟨haw,hun⟩ := Set.insert_subset_iff.mp hW
  obtain ⟨huw,hfw⟩ := Set.union_subset_iff.mp hun
  have hav : a^M ∈ W := W.pow_mem haw M
  have hfv (i : Fin l) : a^M * f i ∈ W := by
    have h0 := hfw (Set.mem_range_self i)
    rw [← Nat.sub_add_cancel hM, pow_add, mul_assoc]
    exact W.mul_mem _ _ (W.pow_mem haw _) h0
  rw [bound_iff]
  refine ⟨fun i => ⟨u i,huw (Set.mem_range_self i)⟩, ?_, ?_⟩
  · change W.valuation (G ^ M) ≤ W.valuation (jacobian D u).det ^ (m*M)
    rw [he, mul_pow, ← pow_mul, map_mul, map_pow _ (jacobian D u).det]
    exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr hav)
  · intro i
    change W.valuation (G ^ M * f i) ≤ W.valuation (jacobian D u).det ^ (m*M)
    rw [he, mul_pow, ← pow_mul, mul_right_comm, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr (hfv i))

end ER.AbsoluteFrame
