import ER.SeparatedSmallProfile

/-!
# Transporting the two exceptional profiles

An embedding of an algebraically closed coefficient field preserves the
entire fiber profile. A nonconstant polynomial has a critical point in a
fiber precisely when the profile has an entry greater than one. Hence the
marked critical values are preserved in both directions.
-/

namespace ER.Separated

open Polynomial

variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
  {G : M[X]} {H : L[X]} {σ : M →+* L} {p q : List ℕ}

theorem mem_fixedValues_iff_profile [CharZero L] {S : Set L} {v : L}
    (hd : H.natDegree ≠ 0) : v ∈ fixedValues H S ↔ v ∈ S ∧ ∃ a ∈ profile H v, 1 < a := by
  constructor
  · intro hv
    exact ⟨(mem_fixedValues.mp hv).2, profile_ramifies hd hv⟩
  · rintro ⟨hv,a,ha,ha'⟩
    obtain ⟨z,hz,rfl⟩ := mem_profile.mp ha
    have hc := ((one_lt_rootMultiplicity_iff_isRoot (sub_C_nonzero hd v)).mp ha').2
    rw [derivative_sub, derivative_C, sub_zero] at hc
    exact mem_fixedValues.mpr ⟨⟨z,(mem_criticalPoints hd).mpr hc,(mem_fiber hd).mp hz⟩,hv⟩

variable [IsAlgClosed M] [CharZero M] [CharZero L]

/-- Exact correspondence of fixed critical values inside the source field. -/
theorem fixedValues_transfer (hc : ∀ v : K, σ (algebraMap K M v) = algebraMap K L v)
    (he : G.map σ = H) (hd : G.natDegree ≠ 0) (z : M) :
    z ∈ fixedValues G (Set.range (algebraMap K M)) ↔
      σ z ∈ fixedValues H (Set.range (algebraMap K L)) := by
  have hd' : H.natDegree ≠ 0 := by rw [← he, natDegree_map]; exact hd
  have hr : z ∈ Set.range (algebraMap K M) ↔ σ z ∈ Set.range (algebraMap K L) := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,(hc v).symm⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,σ.injective ((hc v).trans hv)⟩
  rw [mem_fixedValues_iff_profile hd, mem_fixedValues_iff_profile hd', hr, ← he]
  simp only [(profile_map σ G z).mem_iff]

/-- Read the exceptional profiles over the source field, including the
ordering of the two values in degree five. -/
theorem small_transfer (hc : ∀ v : K, σ (algebraMap K M v) = algebraMap K L v)
    (he : G.map σ = H) (hp : profiles H (Set.range (algebraMap K L)) = [p,q])
    (hq : ER.Ramification.QuarticOrQuintic H.natDegree p q) :
    ∃ v w : K, v ≠ w ∧
      (∀ z : M, z ∈ fixedValues G (Set.range (algebraMap K M)) ↔
        z = algebraMap K M v ∨ z = algebraMap K M w) ∧
      ((G.natDegree = 4 ∧ ∃ a b : M, Profile211 G (algebraMap K M v) a ∧
        Profile211 G (algebraMap K M w) b) ∨
       (G.natDegree = 5 ∧ ∃ a b l c : M, Profile221 G (algebraMap K M v) a b l ∧
        Profile2111 G (algebraMap K M w) c)) := by
  obtain ⟨v,w,hne,hmem,hcase⟩ := small_profiles hp hq
  have hd : G.natDegree = H.natDegree := by rw [← he, natDegree_map]
  have hn : G.natDegree ≠ 0 := by
    rcases hcase with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hprof (u : K) : (profile G (algebraMap K M u)).Perm (profile H (algebraMap K L u)) := by
    rw [← he, ← hc u]
    exact (profile_map σ G _).symm
  refine ⟨v,w,hne,?_,?_⟩
  · intro z
    rw [fixedValues_transfer hc he hn, hmem, ← hc v, ← hc w,
      σ.injective.eq_iff, σ.injective.eq_iff]
  rcases hcase with ⟨h,_,_,hv,hw⟩ | ⟨h,_,_,_,_,hv,hw⟩
  · obtain ⟨a,ha⟩ := of_perm_211 hn ((hprof v).trans hv.perm)
    obtain ⟨b,hb⟩ := of_perm_211 hn ((hprof w).trans hw.perm)
    exact .inl ⟨hd.trans h,a,b,ha,hb⟩
  · obtain ⟨a,b,l,hab⟩ := of_perm_221 hn ((hprof v).trans hv.perm)
    obtain ⟨c,hc'⟩ := of_perm_2111 hn ((hprof w).trans hw.perm)
    exact .inr ⟨hd.trans h,a,b,l,c,hab,hc'⟩

end ER.Separated
