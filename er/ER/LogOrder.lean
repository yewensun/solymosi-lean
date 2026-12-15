import ER.DiscreteOrder
import ER.LogFrame
import ER.StrictAbsoluteGT

/-!
# Integral Jacobians and integer order tests

The weight of zero is assigned the value zero in ER.DiscreteOrder. To
keep this convention from affecting a maximum, only nonzero determinants
are included in the set of attainable weights. If those weights are
bounded above, discreteness gives an actual maximizing tuple.
-/

noncomputable section

namespace ER.LogOrder

open ER.DiscreteOrder ER.LogFrame ER.FormFrame ER.AbsoluteFrame

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n l : ℕ}

/-- The Jacobian determinant of a tuple integral at O. -/
abbrev J {O : ValuationSubring E} (D : Fin n → Derivation k E E) (u : Fin n → O) :=
  (Matrix.of fun i j => D i (u j : E)).det

variable (O : ValuationSubring E) (D : Fin n → Derivation k E E)

/-- Any nonsingular frame admits a nonsingular integral tuple. Replace
each coordinate outside the ring by its inverse. The change of Jacobian
is a product of nonzero column multipliers. -/
theorem exists_integral {z : Fin n → E} (hz : (jacobian D z).det ≠ 0) :
    ∃ u : Fin n → O, J D u ≠ 0 := by
  classical
  let b (i : Fin n) := if z i ∈ O then z i else (z i)⁻¹
  let c (i : Fin n) := if z i ∈ O then (1 : E) else -((z i)⁻¹ ^ 2)
  have hb (i : Fin n) : b i ∈ O := by
    by_cases hi : z i ∈ O
    · simp [b,hi]
    · simpa [b,hi] using (O.mem_or_inv_mem _).resolve_left hi
  have hc (i : Fin n) : c i ≠ 0 := by
    by_cases hi : z i ∈ O
    · simp [c,hi]
    · have hn : z i ≠ 0 := fun e => hi (e ▸ O.zero_mem)
      simp [c,hi,hn]
  have he : jacobian D b = Matrix.of fun i j => c j * jacobian D z i j := by
    ext i j
    by_cases hj : z j ∈ O <;> simp [jacobian,b,c,hj,Derivation.leibniz_inv]
  refine ⟨fun i => ⟨b i,hb i⟩,?_⟩
  change (jacobian D b).det ≠ 0
  rw [he,Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hc i) hz

variable [IsDiscreteValuationRing O]

def Unbounded : Prop :=
  ∀ c : ℤ, ∃ u : Fin n → O, J D u ≠ 0 ∧ c < w O (J D u)

structure Maximum (d : ℤ) : Prop where
  attained : ∃ u : Fin n → O, J D u ≠ 0 ∧ w O (J D u) = d
  dominates : ∀ u : Fin n → O, J D u ≠ 0 → w O (J D u) ≤ d

theorem dichotomy {z : Fin n → E} (hz : (jacobian D z).det ≠ 0) :
    Unbounded O D ∨ ∃ d : ℤ, Maximum O D d := by
  let S : Set ℤ := {a | ∃ u : Fin n → O, J D u ≠ 0 ∧ w O (J D u) = a}
  obtain ⟨u,hu⟩ := exists_integral O D hz
  have hne : S.Nonempty := ⟨_,u,hu,rfl⟩
  by_cases hs : BddAbove S
  · exact Or.inr ⟨sSup S, Int.csSup_mem hne hs,
      fun v hv => le_csSup hs (show w O (J D v) ∈ S from ⟨v,hv,rfl⟩)⟩
  · left
    intro c
    obtain ⟨d,⟨v,hv,eq⟩,hcd⟩ := not_bddAbove_iff.mp hs c
    exact ⟨v,hv,eq.symm ▸ hcd⟩

/-- The tuple may be empty. A zero coordinate never contributes a pole. -/
theorem height_gt_one_iff (f : Fin l → E) :
    1 < height O f ↔ ∃ i, 0 < w O (f i) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (height_attained O f).resolve_left h.ne'
    rw [hi] at h
    exact ⟨i,(w_pos_iff O _).mpr (fun hm => h.not_ge ((O.valuation_le_one_iff _).mpr hm))⟩
  · rintro ⟨i,hi⟩
    have h : 1 < O.valuation (f i) :=
      lt_of_not_ge (fun hm => (w_pos_iff O _).mp hi ((O.valuation_le_one_iff _).mp hm))
    exact h.trans_le (le_height O f i)

variable {m : ℕ} {G : E}

theorem w_le_pow_iff {a : E} (hG : G ≠ 0) (ha : a ≠ 0) (m : ℕ) :
    w O G ≤ (m:ℤ)*w O a ↔ O.valuation G ≤ O.valuation a ^ m := by
  rw [← w_pow, w_le_iff O hG (pow_ne_zero m ha), map_pow]

theorem w_lt_pow_iff {a : E} (hG : G ≠ 0) (ha : a ≠ 0) (m : ℕ) :
    w O G < (m:ℤ)*w O a ↔ O.valuation G < O.valuation a ^ m := by
  rw [← w_pow, w_lt_iff O hG (pow_ne_zero m ha), map_pow]

omit [IsDiscreteValuationRing O] in
private theorem nonzero_of_le {a : E} (hm : 0 < m) (hG : G ≠ 0)
    (h : O.valuation G ≤ O.valuation a ^ m) : a ≠ 0 := by
  intro ha
  rw [ha,map_zero,zero_pow hm.ne'] at h
  exact (O.valuation.pos_iff.mpr hG).not_ge h

theorem strictBound_iff_exists (hm : 0 < m) (hG : G ≠ 0) (f : Fin l → E) :
    StrictBound O D m G f ↔
      ∃ u : Fin n → O, J D u ≠ 0 ∧ w O G ≤ (m:ℤ)*w O (J D u) ∧
        ((∃ i, 0 < w O (f i)) → w O G < (m:ℤ)*w O (J D u)) := by
  constructor
  · rintro ⟨u,hu,hs⟩
    have hn : J D u ≠ 0 := nonzero_of_le O hm hG hu
    exact ⟨u,hn,(w_le_pow_iff O hG hn m).mpr hu,
      fun h => (w_lt_pow_iff O hG hn m).mpr (hs ((height_gt_one_iff O f).mpr h))⟩
  · rintro ⟨u,hn,hu,hs⟩
    exact ⟨u,(w_le_pow_iff O hG hn m).mp hu,
      fun h => (w_lt_pow_iff O hG hn m).mp (hs ((height_gt_one_iff O f).mp h))⟩

theorem localRegular_iff_exists (hm : 0 < m) (hG : G ≠ 0) :
    LocalRegular O D m G ↔
      ∃ u : Fin n → O, J D u ≠ 0 ∧ w O G ≤ (m:ℤ)*w O (J D u) := by
  constructor
  · rintro ⟨a,u,hu⟩
    have hv : O.valuation G ≤ O.valuation (J D u) ^ m := by
      rw [← map_pow, O.valuation_le_iff]
      exact ⟨a,hu.symm⟩
    have hn := nonzero_of_le O hm hG hv
    exact ⟨u,hn,(w_le_pow_iff O hG hn m).mpr hv⟩
  · rintro ⟨u,hn,hu⟩
    have hv := (w_le_pow_iff O hG hn m).mp hu
    rw [← map_pow,O.valuation_le_iff] at hv
    obtain ⟨a,ha⟩ := hv
    exact ⟨a,u,ha.symm⟩


section Criteria

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
  {D : Fin n → Derivation k E E} {d : ℤ}

theorem Unbounded.strictBound (hu : Unbounded O D) (hm : 0 < m) (G : E)
    (f : Fin l → E) : StrictBound O D m G f := by
  obtain ⟨u,hn,hw⟩ := hu (max 0 (w O G))
  by_cases hG : G = 0
  · have hpos := pow_pos (O.valuation.pos_iff.mpr hn) m
    rw [hG]
    exact ⟨u,by rw [map_zero]; exact hpos.le,fun _ => by rw [map_zero]; exact hpos⟩
  have hm' : (1:ℤ) ≤ m := by omega
  have hw' : 0 ≤ w O (J D u) := by omega
  have hlt : w O G < (m:ℤ)*w O (J D u) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hw)
      (by simpa using mul_le_mul_of_nonneg_right hm' hw')
  exact (strictBound_iff_exists O D hm hG f).mpr ⟨u,hn,hlt.le,fun _ => hlt⟩

theorem Unbounded.localRegular (hu : Unbounded O D) (hm : 0 < m) (G : E) :
    LocalRegular O D m G := by
  obtain ⟨u,h,_⟩ := hu.strictBound hm G (fun _ : Fin 0 => (0:E))
  rw [← map_pow,O.valuation_le_iff] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,u,ha.symm⟩

theorem Maximum.unique (hd : Maximum O D d) {d' : ℤ} (he : Maximum O D d') :
    d = d' := by
  obtain ⟨u,hu,rfl⟩ := hd.attained
  obtain ⟨v,hv,rfl⟩ := he.attained
  exact le_antisymm (he.dominates u hu) (hd.dominates v hv)

theorem Maximum.not_unbounded (hd : Maximum O D d) : ¬ Unbounded O D := by
  intro h
  obtain ⟨u,hu,hlt⟩ := h d
  exact hlt.not_ge (hd.dominates u hu)

/-- A nonzero coefficient is regular exactly when its weight does not
exceed the scaled optimum. -/
theorem Maximum.localRegular_iff (hd : Maximum O D d) (hm : 0 < m) (hG : G ≠ 0) :
    LocalRegular O D m G ↔ w O G ≤ (m:ℤ)*d := by
  rw [localRegular_iff_exists O D hm hG]
  constructor
  · rintro ⟨u,hu,hw⟩
    exact hw.trans (mul_le_mul_of_nonneg_left (hd.dominates u hu) (Int.natCast_nonneg _))
  · intro h
    obtain ⟨u,hu,he⟩ := hd.attained
    exact ⟨u,hu,by rw [he]; exact h⟩

/-- The same maximizing tuple simultaneously tests both regularity and
strict vanishing on the pole locus of any specified list of generators. -/
theorem Maximum.strictBound_iff (hd : Maximum O D d) (hm : 0 < m)
    (hG : G ≠ 0) (f : Fin l → E) :
    StrictBound O D m G f ↔
      w O G ≤ (m:ℤ)*d ∧ ((∃ i, 0 < w O (f i)) → w O G < (m:ℤ)*d) := by
  rw [strictBound_iff_exists O D hm hG]
  constructor
  · rintro ⟨u,hu,hw,hs⟩
    have hle := mul_le_mul_of_nonneg_left (hd.dominates u hu) (Int.natCast_nonneg m)
    exact ⟨hw.trans hle,fun h => (hs h).trans_le hle⟩
  · rintro ⟨hw,hs⟩
    obtain ⟨u,hu,he⟩ := hd.attained
    exact ⟨u,hu,by rw [he]; exact hw,by rw [he]; exact hs⟩

/-- A general simple-pole estimate, useful for any of the swept slot
determinants of ER.LogSlot. -/
theorem Maximum.simple_pole_le (hd : Maximum O D d) {π : O} (hπ : Irreducible π)
    (hG : G ≠ 0) (hr : LocalRegular O D 1 ((π:E) * G)) :
    w O G ≤ d + 1 := by
  have hp : (π:E) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hw := (hd.localRegular_iff one_pos (mul_ne_zero hp hG)).mp hr
  rw [w_mul O hp hG,w_uniformizer O hπ, Nat.cast_one,one_mul] at hw
  omega

theorem Maximum.mixed_le (hd : Maximum O D d) (s : Finset (Fin n)) (x : Fin n → E)
    (hx : ∀ j ∈ s, x j ≠ 0) (hi : ∀ j ∉ s, x j ∈ O)
    (hne : mixedDet D s x ≠ 0) : w O (mixedDet D s x) ≤ d + 1 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact hd.simple_pole_le hπ hne (mixed_simple_pole O D s x hx hi hπ)

theorem Maximum.log_le (hd : Maximum O D d) (x : Fin n → E)
    (hx : ∀ j, x j ≠ 0) (hne : logDet D x ≠ 0) :
    w O (logDet D x) ≤ d + 1 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact hd.simple_pole_le hπ hne (simple_pole O D x hx hπ)

/-- When all logarithmic arguments are units the extra 1 disappears. -/
theorem Maximum.mixed_units_le (hd : Maximum O D d) (s : Finset (Fin n)) (x : Fin n → E)
    (hx : ∀ j, x j ∈ O) (hi : ∀ j ∈ s, (x j)⁻¹ ∈ O)
    (hne : mixedDet D s x ≠ 0) : w O (mixedDet D s x) ≤ d := by
  simpa using (hd.localRegular_iff one_pos hne).mp (mixed_integral O D s x hx hi)

theorem Maximum.log_units_le (hd : Maximum O D d) (x : Fin n → E)
    (hx : ∀ j, x j ∈ O) (hi : ∀ j, (x j)⁻¹ ∈ O) (hne : logDet D x ≠ 0) :
    w O (logDet D x) ≤ d := by
  simpa using (hd.localRegular_iff one_pos hne).mp (all_units O D x hx hi)

end Criteria

/-- A convenient elimination rule for proving the strict bound from
the integer estimates at an arbitrary maximizing tuple. -/
theorem strictBound_of_maximum {z : Fin n → E} (hz : (jacobian D z).det ≠ 0)
    (hm : 0 < m) (hG : G ≠ 0) (f : Fin l → E)
    (test : ∀ d, Maximum O D d →
      w O G ≤ (m:ℤ)*d ∧ ((∃ i, 0 < w O (f i)) → w O G < (m:ℤ)*d)) :
    StrictBound O D m G f := by
  rcases dichotomy O D hz with hu | ⟨d,hd⟩
  · exact hu.strictBound hm G f
  · exact (hd.strictBound_iff hm hG f).mpr (test d hd)

end ER.LogOrder

