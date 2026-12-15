import ER.Kernel

/-!
Finite collision networks. The state contains all live coordinates; a step changes
the state within one color class. A banned set may depend on the whole past.
We count good histories by backwards induction, without asymptotic probability
notation. Row and column bounds both matter.
-/
namespace ER
open Finset

structure Gate (S T : Type) where
  key : S → T
  banned : List S → S → Finset S

variable {S T : Type} [Fintype S] [DecidableEq S] [DecidableEq T]

def Gate.allowed (g : Gate S T) (h : List S) (s : S) : Finset S :=
  univ.filter fun t => g.key s = g.key t ∧ t ∉ g.banned h s

def prepend (s : S) : List S ↪ List S := ⟨List.cons s, List.cons_injective⟩

def joinPaths (U : Finset S) (f : S → Finset (List S)) : Finset (List S) :=
  U.biUnion fun s => (f s).map (prepend s)

omit [Fintype S] in
lemma card_joinPaths (U : Finset S) (f : S → Finset (List S)) :
    (joinPaths U f).card = ∑ s ∈ U, (f s).card := by
  unfold joinPaths
  rw [card_biUnion]
  · simp only [card_map]
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro l ha hb
  obtain ⟨u, _, hu⟩ := mem_map.mp ha
  obtain ⟨v, _, hv⟩ := mem_map.mp hb
  exact hab (List.cons.inj (show a :: u = b :: v from hu.trans hv.symm)).1

/-- The past is stored in reverse order; a completion lists only the subsequent states. -/
def completions : List (Gate S T) → List S → S → Finset (List S)
  | [], _, _ => {[]}
  | g :: gs, h, s => joinPaths (g.allowed h s) (fun t => completions gs (s :: h) t)

def paths (gs : List (Gate S T)) (initial : Finset S) : Finset (List S) :=
  joinPaths initial (fun s => completions gs [] s)

private lemma throw_away (f : S → ℝ) (B : Finset S) (a : ℝ)
    (hf : ∀ t, f t ≤ a) :
    (∑ t, f t) - (B.card : ℝ) * a ≤ ∑ t ∈ univ \ B, f t := by
  have h := sum_le_card_nsmul B f a (fun t _ => hf t)
  rw [nsmul_eq_mul] at h
  have he := sum_sdiff (f := f) (subset_univ B)
  linarith

set_option maxHeartbeats 800000 in
private theorem backwards (gs : List (Gate S T)) (D : ℕ) (C α : ℝ)
    (ha : 0 < α)
    (hkey : ∀ g ∈ gs, ((univ.image g.key).card : ℝ) ≤ C)
    (hban : ∀ g ∈ gs, ∀ h s, (g.banned h s).card ≤ D) :
    ∃ q : S → ℝ, (∀ s, 0 ≤ q s) ∧ (∀ s, q s ≤ 1) ∧
      (∑ s, (1 - q s)) ≤ gs.length * (C / α + Fintype.card S * ((D : ℝ) * α)) ∧
      ∀ (h : List S) (s : S), q s ≤ (completions gs h s).card * α ^ gs.length := by
  induction gs with
  | nil =>
    exact ⟨fun _ => 1, by simp, by simp, by simp, by simp [completions]⟩
  | cons g gs ih =>
    obtain ⟨q, hq, hq1, hd, hc⟩ := ih
      (fun u hu => hkey u (List.mem_cons_of_mem _ hu))
      (fun u hu => hban u (List.mem_cons_of_mem _ hu))
    obtain ⟨K, hk, hcap, hz, hr, hcol, hloss⟩ := kernel_exists g.key α ha
    let v (s : S) := ∑ t, K s t * q t
    let w (s : S) := max 0 (v s - D * α)
    refine ⟨w, fun s => le_max_left _ _, ?_, ?_, ?_⟩
    · intro s
      apply max_le zero_le_one
      apply le_trans (sub_le_self _ (by positivity))
      exact (sum_le_sum (fun t _ => mul_le_of_le_one_right (hk s t) (hq1 t))).trans (hr s)
    · have hstep (s : S) :
          1 - w s ≤ (1 - ∑ t, K s t) + (∑ t, K s t * (1 - q t)) + D * α := by
        simp only [mul_sub, mul_one, sum_sub_distrib]
        have h : v s - D * α ≤ w s := le_max_right _ _
        unfold v at h
        linarith
      have hqcol : (∑ s, ∑ t, K s t * (1 - q t)) ≤ ∑ t, (1 - q t) := by
        rw [sum_comm]
        refine sum_le_sum fun t _ => ?_
        rw [← sum_mul]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (hq1 t)) (hcol t)
      have hw := sum_le_sum (s := univ) (fun s _ => hstep s)
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hw
      have hC := hloss.trans (div_le_div_of_nonneg_right
        (hkey g (by simp)) ha.le)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · intro h s
      rw [completions, card_joinPaths, List.length_cons, Nat.cast_sum, pow_succ, mul_comm (α ^ _),
        ← mul_assoc, sum_mul, sum_mul]
      apply max_le (by positivity)
      let f (t : S) := K s t * q t
      have hf (t : S) : f t ≤ α :=
        (mul_le_of_le_one_right (hk s t) (hq1 t)).trans (hcap s t)
      have hD : ((g.banned h s).card : ℝ) ≤ D := by
        exact_mod_cast hban g (by simp) h s
      calc
        v s - D * α ≤ (∑ t, f t) - (g.banned h s).card * α :=
          sub_le_sub_left (mul_le_mul_of_nonneg_right hD ha.le) _
        _ ≤ ∑ t ∈ univ \ g.banned h s, f t := throw_away f _ _ hf
        _ = ∑ t ∈ g.allowed h s, f t := by
          symm
          apply sum_subset
          · intro t ht
            exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp ht).2.2⟩
          · intro t ht hn
            have ne : g.key s ≠ g.key t := fun he =>
              hn (mem_filter.mpr ⟨mem_univ _, he, (mem_sdiff.mp ht).2⟩)
            simp [f, hz s t ne]
        _ ≤ _ := by
          refine sum_le_sum fun t _ => ?_
          dsimp only [f]
          have hh := mul_le_mul (hcap s t) (hc (s :: h) t) (hq t) ha.le
          exact hh.trans_eq (by ring)

theorem path_count (gs : List (Gate S T)) (D : ℕ) (C α : ℝ)
    (ha : 0 < α) (initial : Finset S)
    (hkey : ∀ g ∈ gs, ((univ.image g.key).card : ℝ) ≤ C)
    (hban : ∀ g ∈ gs, ∀ h s, (g.banned h s).card ≤ D) :
    (initial.card : ℝ) ≤
      gs.length * (C / α + Fintype.card S * ((D : ℝ) * α)) +
      (paths gs initial).card * α ^ gs.length := by
  obtain ⟨q, _, hq1, hd, hc⟩ := backwards gs D C α ha hkey hban
  have hd' : (∑ s ∈ initial, (1 - q s)) ≤ _ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ initial)
      (fun i _ _ => sub_nonneg.mpr (hq1 i))).trans hd
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hd'
  unfold paths
  rw [card_joinPaths, Nat.cast_sum, sum_mul]
  have hh := sum_le_sum (s := initial) (fun s _ => hc [] s)
  linarith
end ER
