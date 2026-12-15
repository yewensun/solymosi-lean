import ER.Clean
import ER.Prefix
import ER.Routing

/-!
From a nonzero polynomial cutting out the exceptional histories to the bounded
loss estimate in ER.Network. The polynomial may depend on all the initial
coordinates and on every newly produced first coordinate.
-/
namespace ER
open Finset

variable {S W : Type} {A B : Finset ℤ} {m p : ℕ}

noncomputable def observed (e : Fin m → S ≃ W × (↥A × ↥B)) (i : Fin m) (s : S) : ℂ :=
  ((e i s).2.1.val : ℂ)

/-- All complete histories away from the algebraic exception. -/
def regularPaths (F : Poly) (e : Fin m → S ≃ W × (↥A × ↥B)) (seed : S → Fin p → ℂ)
    (P : MvPolynomial (Fin p ⊕ Fin m) ℂ) : Set (List S) :=
  {l | ∃ x : ℕ → S,
    l = List.ofFn (fun i : Fin (m+1) => x i.val) ∧
    (∀ i : Fin m, gateKey (e i) (table F) (x i.val) =
      gateKey (e i) (table F) (x (i.val+1))) ∧
    MvPolynomial.eval (Sum.elim (seed (x 0))
      (fun i : Fin m => observed e i (x (i.val+1)))) P ≠ 0}

/-- The geometric data needed by the finite proof. No condition on the number
of rational points is present. -/
structure Chart (F : Poly) (A B : Finset ℤ) (p m D σ : ℕ) where
  S : Type
  W : Type
  [fS : Fintype S]
  [dS : DecidableEq S]
  [fW : Fintype W]
  [dW : DecidableEq W]
  states : Fintype.card S = A.card ^ p
  grid : Fin p → Finset ℂ
  size : ∀ i, (grid i).card = A.card
  seed : S → Fin p → ℂ
  inject : Function.Injective seed
  mem : ∀ s i, seed s i ∈ grid i
  pairs : Fin m → S ≃ W × (↥A × ↥B)
  P : MvPolynomial (Fin p ⊕ Fin m) ℂ
  nonzero : P ≠ 0
  degree : P.totalDegree ≤ D
  geometry : FiberData (regularPaths F pairs seed P) A.card p σ

private noncomputable def intBan (A : Finset ℤ) (b : Finset ℂ) : Finset ℤ :=
  A.filter fun x => (x : ℂ) ∈ b

private lemma intBan_card (A : Finset ℤ) (b : Finset ℂ) : (intBan A b).card ≤ b.card :=
  card_le_card_of_injOn (fun x : ℤ => (x : ℂ)) (fun _ hx => (mem_filter.mp hx).2)
    (Int.cast_injective (α := ℂ)).injOn

private theorem strategies {D : ℕ} {P : MvPolynomial (Fin p ⊕ Fin m) ℂ}
    (seed : S → Fin p → ℂ) (hP : P ≠ 0) (hD : P.totalDegree ≤ D) :
    ∃ Q : MvPolynomial (Fin p) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      ∃ bad : S → List ℂ → Finset ℂ, (∀ s l, (bad s l).card ≤ D) ∧
        ∀ s, MvPolynomial.eval (seed s) Q ≠ 0 → ∀ y : Fin m → ℂ,
          (∀ i : Fin m, y i ∉ bad s ((List.ofFn y).take i.val)) →
            MvPolynomial.eval (Sum.elim (seed s) y) P ≠ 0 := by
  obtain ⟨Q, hq, hd, win⟩ := split_avoid hP hD
  have each (s : S) : ∃ bad : List ℂ → Finset ℂ, (∀ l, (bad l).card ≤ D) ∧
      (MvPolynomial.eval (seed s) Q ≠ 0 → ∀ y : Fin m → ℂ,
          (∀ i : Fin m, y i ∉ bad ((List.ofFn y).take i.val)) →
            MvPolynomial.eval (Sum.elim (seed s) y) P ≠ 0) := by
    by_cases h : MvPolynomial.eval (seed s) Q = 0
    · exact ⟨fun _ => ∅, by simp, fun hn => (hn h).elim⟩
    obtain ⟨b, hb, hw⟩ := (win (seed s) h).lists
    exact ⟨b, hb, fun _ => hw⟩
  choose b hb hw using each
  exact ⟨Q, hq, hd, b, hb, hw⟩

set_option maxHeartbeats 800000 in
theorem Chart.network {F : Poly} {D σ d : ℕ} (g : Chart F A B p m D σ)
    (hn : 0 < A.card) (hc : Clean F A B) (hd : F.totalDegree ≤ d) :
    Nonempty (NetworkData F A B p m ((d+1)*D) σ) := by
  let := g.fS
  let := g.dS
  let := g.fW
  let := g.dW
  obtain ⟨Q,hq,hdeg,bad,size,win⟩ := strategies g.seed g.nonzero g.degree
  obtain ⟨history,hpre⟩ := observed_prefix (observed g.pairs)
  let step (i : Fin m) : Gate g.S (g.W × ℝ) := {
    key := gateKey (g.pairs i) (table F)
    banned := fun h s =>
      let k := gateKey (g.pairs i) (table F) s
      let pair := history h s
      univ.filter fun t => gateKey (g.pairs i) (table F) t = k ∧
        (g.pairs i t).2.1.val ∈ intBan A (bad pair.1 pair.2) }
  let initial := univ.filter fun s => MvPolynomial.eval (g.seed s) Q ≠ 0
  have subset : (paths (List.ofFn step) initial : Set (List g.S)) ⊆
      regularPaths F g.pairs g.seed g.P := by
    intro l hl
    obtain ⟨x,hx,h₀,hs⟩ := (paths_ofFn step initial l).mp hl
    refine ⟨x,hx,fun i => (mem_filter.mp (hs i)).2.1,?_⟩
    apply win (x 0) (mem_filter.mp h₀).2
    intro i hi
    have h := (mem_filter.mp (hs i)).2
    apply h.2
    refine mem_filter.mpr ⟨mem_univ _, h.1.symm, ?_⟩
    rw [hpre x i]
    exact mem_filter.mpr ⟨(g.pairs i (x (i.val+1))).2.1.property, hi⟩
  refine ⟨{ S := g.S, W := g.W, states := g.states, initial := initial,
            initial_loss := ?_, steps := List.ofFn step, count := List.length_ofFn,
            pair := ?_, drop := ?_, fibers := g.geometry.restrict subset }⟩
  · apply sufficient_initial hn g.grid g.size g.seed g.inject g.mem g.states Q hq
    exact hdeg.trans (by rw [Nat.add_mul, one_mul]; omega)
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨g.pairs i, rfl⟩
  · intro a ha h s
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    let b := bad (history h s).1 (history h s).2
    let k := gateKey (g.pairs i) (table F) s
    refine (gateKey_fiber_X_card (g.pairs i) (table F) k (intBan A b)
      F.totalDegree (fun x hx _ => hc x hx _)).trans ?_
    exact Nat.mul_le_mul (hd.trans (Nat.le_succ _))
      ((intBan_card A b).trans (size _ _))

end ER
