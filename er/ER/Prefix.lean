import Mathlib
import ER.Avoid

namespace ER

/-- Read a chronological prefix, using the current value for its last state. -/
private theorem read_prefix {S : Type} (x : ℕ → S) (i j : ℕ) (hj : j ≤ i) :
    (List.ofFn (fun k : Fin i => x k.val)).getD j (x i) = x j := by
  rw [List.getD_eq_getElem?_getD]
  rcases hj.eq_or_lt with he | hlt
  · subst j
    rw [List.getElem?_eq_none (by simp)]
    rfl
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt),
        List.getElem_ofFn]
    rfl

/-- The initial state and earlier observations can be computed from the
reverse history and the current state, uniformly in the time index. -/
theorem observed_prefix {S : Type} {m : ℕ} (obs : Fin m → S → ℂ) :
    ∃ f : List S → S → S × List ℂ, ∀ (x : ℕ → S) (i : Fin m),
      f ((List.ofFn fun j : Fin i.val => x j.val).reverse) (x i.val) =
        (x 0, (List.ofFn (fun j : Fin m => obs j (x (j.val + 1)))).take i.val) := by
  refine ⟨fun h s =>
    (h.reverse.getD 0 s,
      (List.ofFn fun j : Fin m => obs j (h.reverse.getD (j.val + 1) s)).take h.length), ?_⟩
  intro x i
  simp only [List.reverse_reverse, List.length_reverse, List.length_ofFn]
  refine Prod.ext (read_prefix x i.val 0 (Nat.zero_le _)) ?_
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
  intro j hj _
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  have hlt : j < i.val := by
    simp only [List.length_take, List.length_ofFn] at hj
    exact (lt_min_iff.mp hj).1
  exact congrArg (obs ⟨j, hlt.trans i.isLt⟩) (read_prefix x i.val (j+1) hlt)

/-- On the initial product grid, the fraction excluded by an exceptional
polynomial is at most its total degree divided by the common side length. -/
theorem sufficient_initial {S : Type} [Fintype S] [DecidableEq S] {p n D : ℕ}
    (hn : 0 < n) (grid : Fin p → Finset ℂ) (size : ∀ i, (grid i).card = n)
    (seed : S → Fin p → ℂ) (hinj : Function.Injective seed)
    (hmem : ∀ s i, seed s i ∈ grid i) (hcard : Fintype.card S = n^p)
    (Q : MvPolynomial (Fin p) ℂ) (hq : Q ≠ 0) (hd : Q.totalDegree ≤ D) :
    (Fintype.card S : ℝ) -
      ((Finset.univ.filter fun s => MvPolynomial.eval (seed s) Q ≠ 0).card : ℝ) ≤
        Fintype.card S * ((D : ℝ)/n) := by
  let bad := Finset.univ.filter fun s => MvPolynomial.eval (seed s) Q = 0
  have hbad : bad.card ≤
      ((Fintype.piFinset grid).filter fun x => MvPolynomial.eval x Q = 0).card := by
    apply Finset.card_le_card_of_injOn seed _ hinj.injOn
    intro s hs
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (hmem s), (Finset.mem_filter.mp hs).2⟩
  have hsize : (Fintype.piFinset grid).card = Fintype.card S := by
    simp [Fintype.card_piFinset, size, hcard]
  have hb : bad.card * n ≤ Fintype.card S * D := by
    have ht := (Nat.mul_le_mul_right n hbad).trans
      (exceptional_card_mul_le hq hd grid (fun i => (size i).ge))
    rwa [hsize, Nat.mul_comm D] at ht
  have he : (bad.card : ℝ) +
      ((Finset.univ.filter fun s => MvPolynomial.eval (seed s) Q ≠ 0).card : ℝ) =
      (Fintype.card S : ℝ) := by
    have he' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun s => MvPolynomial.eval (seed s) Q = 0)
    rw [Finset.card_univ] at he'
    exact_mod_cast he'
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)),
      ← eq_sub_iff_add_eq.mpr he]
  exact_mod_cast hb

end ER
