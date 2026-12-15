import ER.SeparatedRoot
import ER.Ramification

/-!
# Ramification profiles of a polynomial

Every fiber includes the simple roots. The sum of the local multiplicities
is the degree. The ramification above a value v is therefore the degree
minus the number of points in that fiber. Separating the critical values
in any prescribed set from the others gives the finite derivative count
used by the numerical row classification.
-/

namespace ER.Separated

noncomputable section

open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K]

/-- The distinct points over one finite value. -/
def fiber (f : K[X]) (v : K) : Finset K :=
  (f - C v).roots.toFinset

/-- The local multiplicities, one entry for each point of the fiber. -/
def profile (f : K[X]) (v : K) : List ℕ :=
  (fiber f v).toList.map fun x => (f - C v).rootMultiplicity x

/-- The distinct finite critical points. -/
def criticalPoints (f : K[X]) : Finset K :=
  f.derivative.roots.toFinset

/-- The critical values in a prescribed set, each counted once. -/
def fixedValues (f : K[X]) (S : Set K) : Finset K :=
  ((criticalPoints f).image fun x => f.eval x).filter fun v => v ∈ S

/-- Total ramification at all critical points with values outside S. -/
def movingRam (f : K[X]) (S : Set K) : ℕ :=
  ∑ x ∈ criticalPoints f with f.eval x ∉ S, f.derivative.rootMultiplicity x

def profiles (f : K[X]) (S : Set K) : List (List ℕ) :=
  (fixedValues f S).toList.map (profile f)

variable {f : K[X]} {v x : K} {S : Set K}

theorem sub_C_nonzero (hf : f.natDegree ≠ 0) (v : K) : f - C v ≠ 0 := by
  intro he
  apply hf
  rw [sub_eq_zero.mp he, natDegree_C]

theorem mem_fiber (hf : f.natDegree ≠ 0) : x ∈ fiber f v ↔ f.eval x = v := by
  rw [fiber, Multiset.mem_toFinset, mem_roots (sub_C_nonzero hf _), IsRoot.def,
    eval_sub, eval_C, sub_eq_zero]

theorem mem_profile {a : ℕ} : a ∈ profile f v ↔
    ∃ x ∈ fiber f v, (f - C v).rootMultiplicity x = a := by
  simp only [profile, List.mem_map, mem_toList]

theorem profile_length (f : K[X]) (v : K) : (profile f v).length = (fiber f v).card := by
  simp [profile]

theorem profile_positive (hf : f.natDegree ≠ 0) (v : K) :
    ∀ a ∈ profile f v, 0 < a := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_profile.mp ha
  apply (rootMultiplicity_pos (sub_C_nonzero hf v)).mpr
  exact (mem_roots (sub_C_nonzero hf v)).mp (Multiset.mem_toFinset.mp hx)

theorem mem_fixedValues : v ∈ fixedValues f S ↔
    (∃ x ∈ criticalPoints f, f.eval x = v) ∧ v ∈ S := by
  simp only [fixedValues, mem_filter, mem_image]

theorem mem_profiles {p : List ℕ} : p ∈ profiles f S ↔
    ∃ v ∈ fixedValues f S, profile f v = p := by
  simp only [profiles, List.mem_map, mem_toList]

theorem profiles_length (f : K[X]) (S : Set K) :
    (profiles f S).length = (fixedValues f S).card := by
  simp [profiles]

theorem sum_multiplicities [IsAlgClosed K] (g : K[X]) :
    ∑ x ∈ g.roots.toFinset, g.rootMultiplicity x = g.natDegree := by
  have h := Multiset.sum_count_eq_card (s := g.roots.toFinset) (m := g.roots)
    (fun _ hx => Multiset.mem_toFinset.mpr hx)
  simp only [count_roots] at h
  exact h.trans (splits_iff_card_roots.mp (IsAlgClosed.splits g))

/-- Sum of the entries on every fiber, including noncritical values. -/
theorem profile_total [IsAlgClosed K] (hf : f.natDegree ≠ 0) (v : K) :
    (profile f v).sum = f.natDegree := by
  have _ := sub_C_nonzero hf v
  rw [profile, sum_map_toList, fiber, sum_multiplicities, natDegree_sub_C]

variable [CharZero K]

theorem mem_criticalPoints (hf : f.natDegree ≠ 0) :
    x ∈ criticalPoints f ↔ f.derivative.eval x = 0 := by
  rw [criticalPoints, Multiset.mem_toFinset, mem_roots (derivative_ne_zero.mpr hf), IsRoot.def]

theorem ramification_at (hf : f.natDegree ≠ 0) (hx : x ∈ fiber f v) :
    f.derivative.rootMultiplicity x + 1 = (f - C v).rootMultiplicity x := by
  have hr := (mem_roots (sub_C_nonzero hf v)).mp (Multiset.mem_toFinset.mp hx)
  have he := derivative_rootMultiplicity_of_root hr
  rw [derivative_sub, derivative_C, sub_zero] at he
  have hp := (rootMultiplicity_pos (sub_C_nonzero hf v)).mpr hr
  omega

/-- Every chosen critical value has an entry of multiplicity at least two. -/
theorem profile_ramifies (hf : f.natDegree ≠ 0) (hv : v ∈ fixedValues f S) :
    ∃ a ∈ profile f v, 1 < a := by
  obtain ⟨⟨x,hx,ex⟩,_⟩ := mem_fixedValues.mp hv
  have hx' := (mem_fiber hf).mpr ex
  have hp := (rootMultiplicity_pos (derivative_ne_zero.mpr hf)).mpr
    ((mem_criticalPoints hf).mp hx)
  exact ⟨_, mem_profile.mpr ⟨x,hx',rfl⟩, by rw [← ramification_at hf hx']; omega⟩

variable [IsAlgClosed K]

/-- At one value, the local derivative multiplicities sum to degree
minus the number of distinct points. -/
theorem fiber_ramification (hf : f.natDegree ≠ 0) (v : K) :
    (∑ x ∈ criticalPoints f with f.eval x = v, f.derivative.rootMultiplicity x) =
      f.natDegree - (fiber f v).card := by
  have hsub : {x ∈ criticalPoints f | f.eval x = v} ⊆ fiber f v :=
    fun x hx => (mem_fiber hf).mpr (mem_filter.mp hx).2
  have heq : (∑ x ∈ criticalPoints f with f.eval x = v, f.derivative.rootMultiplicity x) =
      ∑ x ∈ fiber f v, f.derivative.rootMultiplicity x := by
    apply sum_subset hsub
    intro x hx hn
    apply rootMultiplicity_eq_zero
    intro hr
    exact hn (mem_filter.mpr ⟨(mem_criticalPoints hf).mpr hr, (mem_fiber hf).mp hx⟩)
  rw [heq]
  have hh : (∑ x ∈ fiber f v, (f.derivative.rootMultiplicity x + 1)) = f.natDegree := by
    rw [sum_congr rfl (fun _ hx => ramification_at hf hx)]
    exact (sum_multiplicities (f-C v)).trans natDegree_sub_C
  rw [sum_add_distrib, ← card_eq_sum_ones] at hh
  omega

/-- The total moving contribution plus the fixed fiber defects accounts
for every finite root of the derivative with its full multiplicity. -/
theorem ramification_formula (hf : f.natDegree ≠ 0) (S : Set K) :
    movingRam f S + ∑ v ∈ fixedValues f S, (f.natDegree - (fiber f v).card) =
      f.natDegree - 1 := by
  have he : {x ∈ criticalPoints f | f.eval x ∈ fixedValues f S} =
      {x ∈ criticalPoints f | f.eval x ∈ S} := by
    ext x
    rw [mem_filter, mem_filter, mem_fixedValues]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,⟨x,h.1,rfl⟩,h.2⟩⟩
  simp_rw [← fiber_ramification hf]
  rw [sum_fiberwise_eq_sum_filter (criticalPoints f) (fixedValues f S)
      (fun x => f.eval x) (fun x => f.derivative.rootMultiplicity x), he, movingRam, add_comm,
    sum_filter_add_sum_filter_not, criticalPoints, sum_multiplicities, natDegree_derivative]

/-- List form of the derivative constraint used in ER.Ramification.Counts. -/
theorem profiles_derivative (hf : f.natDegree ≠ 0) (S : Set K) :
    movingRam f S + ER.Ramification.fixed f.natDegree (profiles f S) =
      f.natDegree - 1 := by
  simpa only [ER.Ramification.fixed, profiles, List.map_map, Function.comp_def,
    profile_length, sum_map_toList] using ramification_formula hf S

end
end ER.Separated

namespace ER.Separated

open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [IsAlgClosed K] {f : K[X]} {v x : K} {S : Set K}

/-- Uniform local multiplicities give an actual power over a closed field. -/
theorem power_of_uniform {k : ℕ} (hk : 0 < k)
    (hu : ∀ a ∈ profile f v, a = k) :
    ∃ Q : K[X], f - C v = Q ^ k := by
  let P := f - C v
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff hk
  refine ⟨C b * ∏ x ∈ P.roots.toFinset, (X - C x), ?_⟩
  rw [mul_pow, ← map_pow, hb, ← Finset.prod_pow]
  refine (IsAlgClosed.splits P).eq_prod_roots.trans ?_
  rw [Finset.prod_multiset_map_count]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  have he : P.rootMultiplicity x = k := hu _ (mem_profile.mpr ⟨x,hx,rfl⟩)
  rw [count_roots, he]

variable [CharZero K]

omit [IsAlgClosed K] in
/-- At a critical value one multiplicity exceeds one. If no integer greater
than one divides every entry, two entries must therefore differ. -/
theorem profile_distinct (hf : f.natDegree ≠ 0) (hv : v ∈ fixedValues f S)
    (hk : ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ profile f v, k ∣ a) :
    ∃ a ∈ profile f v, ∃ b ∈ profile f v, a ≠ b := by
  obtain ⟨k,hm,hpos⟩ := profile_ramifies hf hv
  by_contra! hu
  apply hk k hpos
  intro a ha
  rw [hu a ha k hm]

/-- The profile predicate used by the numerical classification. -/
theorem valid_profile (hf : f.natDegree ≠ 0) (hv : v ∈ fixedValues f S)
    (hk : ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ profile f v, k ∣ a) :
    ER.Ramification.Profile f.natDegree (profile f v) :=
  ⟨profile_total hf v, profile_positive hf v, profile_distinct hf hv hk⟩

/-- A critical fiber which is not a nontrivial power has a nonuniform
partition in the precise sense of the numerical classification. -/
theorem valid_profile_of_no_power (hf : f.natDegree ≠ 0) (hv : v ∈ fixedValues f S)
    (hpow : ∀ k : ℕ, 1 < k → ¬ ∃ Q : K[X], f - C v = Q ^ k) :
    ER.Ramification.Profile f.natDegree (profile f v) := by
  refine ⟨profile_total hf v, profile_positive hf v, ?_⟩
  obtain ⟨k,hk,hpos⟩ := profile_ramifies hf hv
  by_contra! hu
  exact hpow k hpos (power_of_uniform (by omega) (fun a ha => hu a ha k hk))

omit [IsAlgClosed K] in
/-- Any critical point outside the selected critical values contributes
at least one to the moving part of the ramification. -/
theorem moving_positive (hf : f.natDegree ≠ 0) (hx : f.derivative.eval x = 0)
    (hv : f.eval x ∉ S) : 1 ≤ movingRam f S := by
  have hm : x ∈ {t ∈ criticalPoints f | f.eval t ∉ S} :=
    mem_filter.mpr ⟨(mem_criticalPoints hf).mpr hx, hv⟩
  have hp := (rootMultiplicity_pos (derivative_ne_zero.mpr hf)).mpr hx
  exact hp.trans_le (single_le_sum (f := fun t => f.derivative.rootMultiplicity t)
    (fun _ _ => Nat.zero_le _) hm)

/-- The profile classification for the lists constructed from f. The two
geometric inputs are the exclusion of powers at fixed critical values and
the stated genus equation. -/
theorem classify_profiles {g : ℕ}
    (hf : f.natDegree ≠ 0) (hx : f.derivative.eval x = 0) (hv : f.eval x ∉ S)
    (hk : ∀ v ∈ fixedValues f S, ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ profile f v, k ∣ a)
    (hRH : f.natDegree * movingRam f S + ER.Ramification.defects (profiles f S) + 2 =
      2 * f.natDegree + 2 * g) (hg : g ≤ 1) :
    ER.Ramification.Alternatives f.natDegree (movingRam f S) (profiles f S) := by
  have hm := moving_positive hf hx hv
  have hd := profiles_derivative hf S
  apply ER.Ramification.classify_of_genus (by omega) hm _ hd hRH hg
  intro p hp
  obtain ⟨w,hw,rfl⟩ := mem_profiles.mp hp
  exact valid_profile hf hw (hk w hw)

end ER.Separated
