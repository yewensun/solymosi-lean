import ER.Paths

/-!
Index the histories in `paths` by time. A gate reads only the current state
and the earlier states, which `completions` stores in reverse order.
-/

namespace ER

variable {S T : Type} [Fintype S] [DecidableEq S] [DecidableEq T]

private def initialStates (x : ℕ → S) (n : ℕ) : List S :=
  List.ofFn (fun i : Fin n => x i.val)

omit [Fintype S] [DecidableEq S] in
private lemma initialStates_succ (x : ℕ → S) (n : ℕ) :
    initialStates x (n + 1) = x 0 :: initialStates (fun i => x (i + 1)) n := by
  unfold initialStates
  rw [List.ofFn_succ]
  rfl

private def follows (gs : List (Gate S T)) (h : List S) (x : ℕ → S) : Prop :=
  ∀ i : Fin gs.length, x (i.val + 1) ∈ (gs.get i).allowed
    ((initialStates x i.val).reverse ++ h) (x i.val)

private lemma follows_cons (g : Gate S T) (gs : List (Gate S T)) (h : List S) (x : ℕ → S) :
    follows (g :: gs) h x ↔ x 1 ∈ g.allowed h (x 0) ∧
      follows gs (x 0 :: h) (fun i => x (i + 1)) := by
  unfold follows
  change (∀ i : Fin (gs.length + 1), x (i.val + 1) ∈ ((g :: gs).get i).allowed
    ((initialStates x i.val).reverse ++ h) (x i.val)) ↔ _
  rw [Fin.forall_fin_succ]
  have hz : initialStates x 0 = [] := List.ofFn_zero
  simp only [Fin.val_zero, hz, List.reverse_nil, List.nil_append,
    Fin.val_succ, initialStates_succ, List.reverse_cons, List.append_assoc,
    List.singleton_append, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]

omit [Fintype S] in
private lemma mem_joinPaths_iff {U : Finset S} {f : S → Finset (List S)} {l : List S} :
    l ∈ joinPaths U f ↔ ∃ s ∈ U, ∃ t ∈ f s, l = s :: t := by
  simp only [joinPaths, Finset.mem_biUnion, Finset.mem_map, prepend, Function.Embedding.coeFn_mk]
  simp only [eq_comm]

/-- Include an arbitrary prehistory so the tail of a route has the same description. -/
private theorem route_iff (gs : List (Gate S T)) (U : Finset S) (h l : List S) :
    l ∈ joinPaths U (fun s => completions gs h s) ↔
      ∃ x : ℕ → S, l = initialStates x (gs.length + 1) ∧ x 0 ∈ U ∧ follows gs h x := by
  induction gs generalizing U h l with
  | nil =>
    rw [mem_joinPaths_iff]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      have : t = [] := by simpa [completions] using ht
      subst t
      exact ⟨fun _ => s, by simp [initialStates], hs, by simp [follows]⟩
    · rintro ⟨x, rfl, hx, _⟩
      exact ⟨x 0, hx, [], by simp [completions], by simp [initialStates]⟩
  | cons g gs ih =>
    rw [mem_joinPaths_iff]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      rw [completions, ih] at ht
      obtain ⟨y, rfl, hy, hf⟩ := ht
      let x : ℕ → S := fun i => Nat.casesOn i s y
      refine ⟨x, ?_, hs, (follows_cons g gs h x).mpr ⟨hy, hf⟩⟩
      exact (initialStates_succ x (gs.length + 1)).symm
    · rintro ⟨x, rfl, hx, hf⟩
      obtain ⟨hy, ht⟩ := (follows_cons g gs h x).mp hf
      refine ⟨x 0, hx, initialStates (fun i => x (i + 1)) (gs.length + 1), ?_, ?_⟩
      · rw [completions, ih]
        exact ⟨fun i => x (i + 1), rfl, hy, ht⟩
      · exact initialStates_succ x _

/-- Chronological state sequences for a list of gates. -/
theorem paths_iff {gs : List (Gate S T)} {U : Finset S} {l : List S} :
    l ∈ paths gs U ↔ ∃ x : ℕ → S,
      l = List.ofFn (fun i : Fin (gs.length + 1) => x i.val) ∧ x 0 ∈ U ∧
      ∀ i : Fin gs.length, x (i.val + 1) ∈ (gs.get i).allowed
        ((List.ofFn (fun j : Fin i.val => x j.val)).reverse) (x i.val) := by
  rw [paths, route_iff]
  simp only [follows, initialStates, List.append_nil]

/-- The same characterization for gates indexed by `Fin m`. -/
theorem paths_ofFn {m : ℕ} (g : Fin m → Gate S T) (U : Finset S) (l : List S) :
    l ∈ paths (List.ofFn g) U ↔ ∃ x : ℕ → S,
      l = List.ofFn (fun i : Fin (m + 1) => x i.val) ∧ x 0 ∈ U ∧
      ∀ i : Fin m, x (i.val + 1) ∈ (g i).allowed
        ((List.ofFn (fun j : Fin i.val => x j.val)).reverse) (x i.val) := by
  rw [paths_iff]
  simp only [Fin.forall_iff, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn, Fin.val_cast]

end ER
