import ER.SeparatedReduction

/-!
# Root data in the exceptional quartic and quintic profiles

A profile records multiplicities up to permutation. We order the points
of each fiber according to those multiplicities and single out each root
which is uniquely determined by its multiplicity. In the quintic case
the two fixed values are ordered by their distinct profiles.
-/

namespace ER.Separated

open Polynomial

variable {L : Type} [Field L]

/-- A quartic fiber with one double root. -/
structure Profile211 (F : L[X]) (v a : L) : Prop where
  perm : (profile F v).Perm [2,1,1]
  critical : F.derivative.eval a = 0
  value : F.eval a = v
  mult : (F - C v).rootMultiplicity a = 2
  unique : ∀ z, (F - C v).rootMultiplicity z = 2 → z = a
  simple : ∃ b c : L, [a,b,c].Nodup ∧ (fiber F v).toList.Perm [a,b,c] ∧
    (F - C v).rootMultiplicity b = 1 ∧ (F - C v).rootMultiplicity c = 1

/-- A quintic fiber with one double root. -/
structure Profile2111 (F : L[X]) (v a : L) : Prop where
  perm : (profile F v).Perm [2,1,1,1]
  critical : F.derivative.eval a = 0
  value : F.eval a = v
  mult : (F - C v).rootMultiplicity a = 2
  unique : ∀ z, (F - C v).rootMultiplicity z = 2 → z = a
  simple : ∃ b c d : L, [a,b,c,d].Nodup ∧ (fiber F v).toList.Perm [a,b,c,d] ∧
    (F - C v).rootMultiplicity b = 1 ∧ (F - C v).rootMultiplicity c = 1 ∧
    (F - C v).rootMultiplicity d = 1

/-- A quintic fiber with a unique simple root and two double roots. -/
structure Profile221 (F : L[X]) (v a b l : L) : Prop where
  perm : (profile F v).Perm [2,2,1]
  nodup : [a,b,l].Nodup
  roots : (fiber F v).toList.Perm [a,b,l]
  neAB : a ≠ b
  neAL : a ≠ l
  neBL : b ≠ l
  criticalA : F.derivative.eval a = 0
  criticalB : F.derivative.eval b = 0
  valueA : F.eval a = v
  valueB : F.eval b = v
  valueL : F.eval l = v
  multA : (F - C v).rootMultiplicity a = 2
  multB : (F - C v).rootMultiplicity b = 2
  multL : (F - C v).rootMultiplicity l = 1
  unique : ∀ z, (F - C v).rootMultiplicity z = 1 → z = l

private theorem reorder_map {A B : Type} {f : A → B} {l : List A} {t : List B}
    (h : (l.map f).Perm t) : ∃ r, l.Perm r ∧ r.map f = t := by
  induction t generalizing l with
  | nil => exact ⟨l, List.Perm.refl _, h.eq_nil⟩
  | cons b t ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
    have hp : (a :: (p ++ q)).Perm (p ++ a :: q) :=
      List.perm_cons_append_cons a (List.Perm.refl _)
    have hq : (List.map f (p ++ q)).Perm t := ((hp.map f).trans h).cons_inv
    obtain ⟨r,hr,he⟩ := ih hq
    exact ⟨a :: r,hp.symm.trans (hr.cons a),by rw [List.map_cons,he]⟩

variable {F : L[X]} {v a : L}

private theorem value_of_mult_pos (hd : F.natDegree ≠ 0)
    (hm : 0 < (F - C v).rootMultiplicity a) : F.eval a = v := by
  have hr := (rootMultiplicity_pos (sub_C_nonzero hd v)).mp hm
  rwa [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hr

private theorem critical_of_double (hd : F.natDegree ≠ 0)
    (hm : (F - C v).rootMultiplicity a = 2) : F.derivative.eval a = 0 := by
  have hh := ((one_lt_rootMultiplicity_iff_isRoot (sub_C_nonzero hd v) (t := a)).mp
    (by rw [hm]; decide)).2
  rwa [derivative_sub, derivative_C, sub_zero, IsRoot.def] at hh

private theorem mem_roots_of_mult_pos (hd : F.natDegree ≠ 0) {r : List L}
    (hr : (fiber F v).toList.Perm r) (hm : 0 < (F - C v).rootMultiplicity a) :
    a ∈ r := by
  rw [← hr.mem_iff, Finset.mem_toList, mem_fiber hd]
  exact value_of_mult_pos hd hm

theorem of_perm_211 (hd : F.natDegree ≠ 0) (hp : (profile F v).Perm [2,1,1]) :
    ∃ a, Profile211 F v a := by
  obtain ⟨r,hr,hm⟩ := reorder_map (show ((fiber F v).toList.map
    (fun z => (F - C v).rootMultiplicity z)).Perm [2,1,1] from hp)
  obtain ⟨a,s,hs,ha,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨b,t,ht,hb,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨c,hc,hc'⟩ := List.map_eq_singleton_iff.mp hm
  rw [hs,ht,hc] at hr
  refine ⟨a,hp,critical_of_double hd ha,value_of_mult_pos hd (by rw [ha]; decide),ha,?_,
    b,c,hr.nodup (Finset.nodup_toList _),hr,hb,hc'⟩
  intro z hz
  have hz' := mem_roots_of_mult_pos (a := z) hd hr (by rw [hz]; decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with h | rfl | rfl
  · exact h
  · omega
  · omega

theorem of_perm_2111 (hd : F.natDegree ≠ 0) (hp : (profile F v).Perm [2,1,1,1]) :
    ∃ a, Profile2111 F v a := by
  obtain ⟨r,hr,hm⟩ := reorder_map (show ((fiber F v).toList.map
    (fun z => (F - C v).rootMultiplicity z)).Perm [2,1,1,1] from hp)
  obtain ⟨a,s,hs,ha,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨b,t,ht,hb,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨c,u,hu,hc,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨d,hd',hm'⟩ := List.map_eq_singleton_iff.mp hm
  rw [hs,ht,hu,hd'] at hr
  refine ⟨a,hp,critical_of_double hd ha,value_of_mult_pos hd (by rw [ha]; decide),ha,?_,
    b,c,d,hr.nodup (Finset.nodup_toList _),hr,hb,hc,hm'⟩
  intro z hz
  have hz' := mem_roots_of_mult_pos (a := z) hd hr (by rw [hz]; decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with h | rfl | rfl | rfl
  · exact h
  · omega
  · omega
  · omega

theorem of_perm_221 (hd : F.natDegree ≠ 0) (hp : (profile F v).Perm [2,2,1]) :
    ∃ a b l, Profile221 F v a b l := by
  obtain ⟨r,hr,hm⟩ := reorder_map (show ((fiber F v).toList.map
    (fun z => (F - C v).rootMultiplicity z)).Perm [2,2,1] from hp)
  obtain ⟨a,s,hs,ha,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨b,t,ht,hb,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨l,hl,hl'⟩ := List.map_eq_singleton_iff.mp hm
  rw [hs,ht,hl] at hr
  have hn := hr.nodup (Finset.nodup_toList _)
  have hne : (a ≠ b ∧ a ≠ l) ∧ b ≠ l := by simpa using hn
  refine ⟨a,b,l,hp,hn,hr,hne.1.1,hne.1.2,hne.2,critical_of_double hd ha,
    critical_of_double hd hb,value_of_mult_pos hd (by rw [ha]; decide),
    value_of_mult_pos hd (by rw [hb]; decide),value_of_mult_pos hd (by rw [hl']; decide),
    ha,hb,hl',?_⟩
  intro z hz
  have hz' := mem_roots_of_mult_pos (a := z) hd hr (by rw [hz]; decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with rfl | rfl | h
  · omega
  · omega
  · exact h

end ER.Separated

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {H : L[X]} {p q : List ℕ}

/-- Recover both marked values in the coefficient field, retaining the
order in which the profiles were given. -/
theorem two_fixed_values (hp : profiles H (Set.range (algebraMap K L)) = [p,q]) :
    ∃ v w : K, v ≠ w ∧
      (∀ z : L, z ∈ fixedValues H (Set.range (algebraMap K L)) ↔
        z = algebraMap K L v ∨ z = algebraMap K L w) ∧
      profile H (algebraMap K L v) = p ∧ profile H (algebraMap K L w) = q := by
  unfold profiles at hp
  obtain ⟨v,s,hs,hv,hm⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨w,hw,hw'⟩ := List.map_eq_singleton_iff.mp hm
  rw [hw] at hs
  have hn := Finset.nodup_toList (fixedValues H (Set.range (algebraMap K L)))
  rw [hs] at hn
  have hne : v ≠ w := by simpa using hn
  have hmem (z : L) : z ∈ fixedValues H (Set.range (algebraMap K L)) ↔ z = v ∨ z = w := by
    rw [← Finset.mem_toList, hs]
    simp
  obtain ⟨v₀,rfl⟩ := (mem_fixedValues.mp ((hmem v).mpr (.inl rfl))).2
  obtain ⟨w₀,rfl⟩ := (mem_fixedValues.mp ((hmem w).mpr (.inr rfl))).2
  exact ⟨v₀,w₀,fun h => hne (congrArg (algebraMap K L) h),hmem,hv,hw'⟩

/-- In degree five, the fiber with two double roots comes first. In
degree four, the two fibers have the same profile and retain their order. -/
theorem small_profiles (hp : profiles H (Set.range (algebraMap K L)) = [p,q])
    (hq : ER.Ramification.QuarticOrQuintic H.natDegree p q) :
    ∃ v w : K, v ≠ w ∧
      (∀ z : L, z ∈ fixedValues H (Set.range (algebraMap K L)) ↔
        z = algebraMap K L v ∨ z = algebraMap K L w) ∧
      ((H.natDegree = 4 ∧ ∃ a b : L, Profile211 H (algebraMap K L v) a ∧
        Profile211 H (algebraMap K L w) b) ∨
       (H.natDegree = 5 ∧ ∃ a b l c : L, Profile221 H (algebraMap K L v) a b l ∧
        Profile2111 H (algebraMap K L w) c)) := by
  obtain ⟨v,w,hne,hmem,rfl,rfl⟩ := two_fixed_values hp
  rcases hq with ⟨hd,hv,hw⟩ | ⟨hd,⟨hv,hw⟩ | ⟨hv,hw⟩⟩
  · obtain ⟨a,ha⟩ := of_perm_211 (by omega) hv
    obtain ⟨b,hb⟩ := of_perm_211 (by omega) hw
    exact ⟨v,w,hne,hmem,.inl ⟨hd,a,b,ha,hb⟩⟩
  · obtain ⟨a,b,l,hab⟩ := of_perm_221 (by omega) hv
    obtain ⟨c,hc⟩ := of_perm_2111 (by omega) hw
    exact ⟨v,w,hne,hmem,.inr ⟨hd,a,b,l,c,hab,hc⟩⟩
  · obtain ⟨a,b,l,hab⟩ := of_perm_221 (by omega) hw
    obtain ⟨c,hc⟩ := of_perm_2111 (by omega) hv
    exact ⟨w,v,hne.symm,fun z => (hmem z).trans or_comm,.inr ⟨hd,a,b,l,c,hab,hc⟩⟩

end ER.Separated
