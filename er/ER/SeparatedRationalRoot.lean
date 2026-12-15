import ER.SeparatedReduction

/-!
# A distinguished root is rational in the parameter

Every root of a given irreducible factor over a transcendental parameter
has the same multiplicity in the whole equation. If that multiplicity
occurs only once, the factor has just one root, which is simple. Its two
coefficients give the rational expression without extending the constants.
-/

namespace ER.Separated

open Polynomial

theorem unique_root_rational {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosed L] {x α : L} {G : Biv K} {m : ℕ} (hx : Transcendental K x)
    (hm : 0 < m) (hα : rootMultiplicity α (specializeY G x) = m)
    (huniq : ∀ z, rootMultiplicity z (specializeY G x) = m → z = α) :
    ∃ A B : K[X], aeval x B ≠ 0 ∧ α * aeval x B = aeval x A := by
  classical
  have hg : G ≠ 0 := by
    intro h
    rw [h, specializeY_zero, rootMultiplicity_zero] at hα
    exact hm.ne hα
  have hr := (rootMultiplicity_pos (specializeY_ne_zero hx hg)).mp (hα.symm ▸ hm)
  rw [IsRoot.def, eval_specializeY] at hr
  obtain ⟨P,hp,_,hz⟩ := irreducible_vanishing hg hr
  obtain ⟨n,Q,hq,he⟩ := WfDvdMonoid.max_power_factor hg hp
  have hpn := specializeY_ne_zero hx hp.ne_zero
  have hn : n = m := (generic_multiplicity hx hp hz hq he).symm.trans hα
  have hs : (specializeY P x).roots.toFinset = {α} := by
    ext z
    rw [Multiset.mem_toFinset, mem_roots hpn, IsRoot.def, eval_specializeY,
      Finset.mem_singleton]
    exact ⟨fun h => huniq z ((generic_multiplicity hx hp h hq he).trans hn),
      fun h => h.symm ▸ hz⟩
  let R := row (flip P)
  have hd : R.natDegree = 1 := by
    change dx (flip P) = 1
    rw [← specializeY_degree P hx, ← sum_multiplicities, hs, Finset.sum_singleton,
      generic_simple hx hp hz]
  have hnz : R ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; exact Nat.zero_ne_one hd
  have hlin := eq_X_add_C_of_degree_eq_one (p := R)
    (by rw [degree_eq_natDegree hnz, hd]; rfl)
  refine ⟨-R.coeff 0, R.leadingCoeff, ?_, ?_⟩
  · exact fun h => leadingCoeff_ne_zero.mpr hnz
      ((transcendental_iff_injective.mp hx) (h.trans (map_zero _).symm))
  · rw [← eval_specializeY] at hz
    change (R.map (aeval x).toRingHom).eval α = 0 at hz
    rw [hlin, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X,
      eval_add, eval_mul, eval_C, eval_C, eval_X] at hz
    rw [map_neg, mul_comm]
    exact eq_neg_of_add_eq_zero_left hz

end ER.Separated
