import ER.Generic

/-!
Uniform polynomial avoidance. If no uniform degree bound exists, one can find
points at arbitrarily large indices avoiding any given finite set of tests.
An ultrafilter then combines these choices into one jointly generic family.
-/

namespace ER

open Filter MvPolynomial

/-- The first coordinate escapes to infinity. Every polynomial test that
specializes nontrivially at some index is nonzero along the ultrafilter. -/
def JointlyGeneric {ι σ : Type} (c : ℕ → ι → ℂ)
    (U : Ultrafilter (ℕ × (σ → ℂ))) : Prop :=
  Tendsto Prod.fst (U : Filter (ℕ × (σ → ℂ))) atTop ∧
    ∀ Q : MvPolynomial σ (MvPolynomial ι ℂ), (∃ i, Q.map (eval (c i)) ≠ 0) →
      ∀ᶠ t in (U : Filter (ℕ × (σ → ℂ))), eval t.2 (Q.map (eval (c t.1))) ≠ 0

variable {ι σ : Type} {c : ℕ → ι → ℂ}

/-- One coefficient suffices to certify eventual nonvanishing. -/
theorem eventually_specializes_ne_zero
    (hc : ∀ P : MvPolynomial ι ℂ,
      (∀ i, eval (c i) P = 0) ∨ ∀ᶠ i in atTop, eval (c i) P ≠ 0)
    {Q : MvPolynomial σ (MvPolynomial ι ℂ)} (hQ : ∃ i, Q.map (eval (c i)) ≠ 0) :
    ∀ᶠ i in atTop, Q.map (eval (c i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hQ
  have hex : ∃ m, eval (c i) (Q.coeff m) ≠ 0 := by
    by_contra! h
    apply hi
    ext m
    simp [coeff_map, h m]
  obtain ⟨m, hm⟩ := hex
  rcases hc (Q.coeff m) with hall | hev
  · exact (hm (hall i)).elim
  · apply hev.mono
    intro j hj heq
    apply hj
    rw [← coeff_map, heq]
    simp

/-- Uniformity for arbitrary sets of points. The geometric input excludes
jointly generic points of the family without prescribing any degree bound. -/
theorem uniform_avoid {ι σ : Type} (c : ℕ → ι → ℂ)
    (hc : ∀ P : MvPolynomial ι ℂ,
      (∀ i, eval (c i) P = 0) ∨ ∀ᶠ i in atTop, eval (c i) P ≠ 0)
    (X : ℕ → Set (σ → ℂ))
    (h : ∀ U : Ultrafilter (ℕ × (σ → ℂ)), JointlyGeneric c U →
      ¬ (∀ᶠ t in (U : Filter (ℕ × (σ → ℂ))), t.2 ∈ X t.1)) :
    ∃ D : ℕ, ∀ᶠ i in atTop, ∃ P : MvPolynomial σ ℂ,
      P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ z ∈ X i, eval z P = 0 := by
  classical
  by_contra hfail
  -- Order requests by increasing lower bound and inclusion of finite test sets.
  let Test := {Q : MvPolynomial σ (MvPolynomial ι ℂ) // ∃ i, Q.map (eval (c i)) ≠ 0}
  let Index := ℕ × Finset Test
  have hex (k : Index) : ∃ t : ℕ × (σ → ℂ), k.1 ≤ t.1 ∧ t.2 ∈ X t.1 ∧
      ∀ Q ∈ k.2, eval t.2 (Q.val.map (eval (c t.1))) ≠ 0 := by
    -- The product has fixed degree and its specialization is eventually nonzero.
    let R : MvPolynomial σ (MvPolynomial ι ℂ) := ∏ Q ∈ k.2, Q.val
    have hbad := not_eventually.mp (not_exists.mp hfail R.totalDegree)
    have hprod : ∀ᶠ i in atTop, R.map (eval (c i)) ≠ 0 := by
      simp only [R, map_prod, Finset.prod_ne_zero_iff]
      exact (eventually_all_finset k.2).mpr fun Q _ =>
        eventually_specializes_ne_zero hc Q.property
    obtain ⟨i, hi, hki, hRi⟩ :=
      (hbad.and_eventually ((eventually_ge_atTop k.1).and hprod)).exists
    have hdeg : (R.map (eval (c i))).totalDegree ≤ R.totalDegree := by
      unfold totalDegree
      exact Finset.sup_mono (support_map_subset _ _)
    have hpoint : ∃ z ∈ X i, eval z (R.map (eval (c i))) ≠ 0 := by
      by_contra! hall
      exact hi ⟨_, hRi, hdeg, hall⟩
    obtain ⟨z, hz, hval⟩ := hpoint
    refine ⟨(i, z), hki, hz, ?_⟩
    simpa only [R, map_prod, Finset.prod_ne_zero_iff] using hval
  -- Every fixed test occurs in all sufficiently large requests.
  choose t ht using hex
  let F := Filter.map t (atTop : Filter Index)
  let U := Ultrafilter.of F
  have hU : (U : Filter (ℕ × (σ → ℂ))) ≤ F := Ultrafilter.of_le F
  apply h U
  · constructor
    · apply tendsto_atTop.mpr
      intro n
      apply Eventually.filter_mono hU
      apply eventually_map.mpr
      filter_upwards [eventually_ge_atTop ((n, ∅) : Index)] with k hk
      exact hk.1.trans (ht k).1
    · intro Q hQ
      let q : Test := ⟨Q, hQ⟩
      apply Eventually.filter_mono hU
      apply eventually_map.mpr
      filter_upwards [eventually_ge_atTop ((0, {q}) : Index)] with k hk
      exact (ht k).2.2 q (Finset.singleton_subset_iff.mp hk.2)
  · exact Eventually.filter_mono hU (eventually_map.mpr
      (Eventually.of_forall fun k => (ht k).2.1))

end ER
