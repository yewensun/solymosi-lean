import ER.NF.ProgramChart
import ER.NF.MovingGridGT

/-! History data and incidence for a schedule with local transpositions.
The first wire remains marked in either orientation. -/
namespace ER.NF.Program.Flip

open MvPolynomial UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

variable {a b m : ℕ} {A B : Finset ℂ}

def fiber (g : Program a b m) (F : Fin m → Poly) (l r : Fin (width a b) → ℂ) :
    Set (Fin (size a b m) → ℂ) :=
  {z | atTime z 0 = l ∧ atTime z (Fin.last m) = r ∧
    ∀ i : Fin m, g.Compatible (F i) i (atTime z i.castSucc) (atTime z i.succ)}

def Exceptional (g : Program a b m) (F : Fin m → Poly) (D σ : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin (width a b) ⊕ Fin m) ℂ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
    ∀ l r Z, Irred (fiber g F l r) Z → CutOutInWeight (ack 23 (σ+1)) Z →
      Z.Nontrivial → (∀ e, ¬ Dominates e Z) → ∀ z ∈ Z, eval (g.project z) P = 0

/-- The two sets of endpoint equations, the copies of unchanged coordinates
and the prescribed equality of the two slot values. -/
def equations (g : Program a b m) (F : Fin m → Poly) (l r : Fin (width a b) → ℂ) :
    Set (MvPolynomial (Fin (size a b m)) ℂ) :=
  {P |
    (∃ j, P = X (cell 0 j) - C (l j)) ∨
    (∃ j, P = X (cell (Fin.last m) j) - C (r j)) ∨
    (∃ i j, j ≠ g.xSlot i ∧ j ≠ g.ySlot i ∧
      P = X (cell i.castSucc j) - X (cell i.succ j)) ∨
    (∃ i : Fin m, P = g.slotPolynomial (F i) i i.castSucc - g.slotPolynomial (F i) i i.succ)}

theorem equations_degree (g : Program a b m) (F : Fin m → Poly)
    (l r : Fin (width a b) → ℂ) {σ : ℕ} (hs : 1 ≤ σ) (hd : ∀ i, (F i).totalDegree ≤ σ) :
    ∀ P ∈ equations g F l r, P.totalDegree ≤ σ := by
  rintro P (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, _, _, rfl⟩ | ⟨i, rfl⟩)
  · exact (totalDegree_sub _ _).trans (by simpa using hs)
  · exact (totalDegree_sub _ _).trans (by simpa using hs)
  · exact (totalDegree_sub _ _).trans (by simpa using hs)
  · exact (totalDegree_sub _ _).trans (max_le
      ((g.slotPolynomial_degree (F i) i _).trans (hd i)) ((g.slotPolynomial_degree (F i) i _).trans (hd i)))

theorem fiber_eq_zeroSet (g : Program a b m) (F : Fin m → Poly)
    (l r : Fin (width a b) → ℂ) :
    fiber g F l r = {z | ∀ P ∈ equations g F l r, eval z P = 0} := by
  ext z
  constructor
  · rintro ⟨hl, hr, hc⟩ P (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hj, hk, rfl⟩ | ⟨i, rfl⟩)
    · rw [map_sub, eval_X, eval_C, sub_eq_zero]
      exact congrFun hl j
    · rw [map_sub, eval_X, eval_C, sub_eq_zero]
      exact congrFun hr j
    · rw [map_sub, eval_X, eval_X, sub_eq_zero]
      exact (hc i).1 j hj hk
    · rw [map_sub, eval_slotPolynomial, eval_slotPolynomial, sub_eq_zero]
      exact (hc i).2
  · intro hz
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · funext j
      have he := hz _ (Or.inl ⟨j, rfl⟩)
      rw [map_sub, eval_X, eval_C, sub_eq_zero] at he
      exact he
    · funext j
      have he := hz _ (Or.inr (Or.inl ⟨j, rfl⟩))
      rw [map_sub, eval_X, eval_C, sub_eq_zero] at he
      exact he
    · intro j hj hk
      have he := hz _ (Or.inr (Or.inr (Or.inl ⟨i, j, hj, hk, rfl⟩)))
      rw [map_sub, eval_X, eval_X, sub_eq_zero] at he
      exact he
    · have he := hz _ (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
      rw [map_sub, eval_slotPolynomial, eval_slotPolynomial, sub_eq_zero] at he
      exact he

/-- Degree bound in the exact format of the uniform arithmetic input. -/
theorem cutOut (g : Program a b m) (F : Fin m → Poly) (l r : Fin (width a b) → ℂ)
    {σ : ℕ} (hs : 1 ≤ σ) (hd : ∀ i, (F i).totalDegree ≤ σ) :
    CutOutInWeight σ (fiber g F l r) :=
  ⟨equations g F l r, equations_degree g F l r hs hd, fiber_eq_zeroSet g F l r⟩

theorem history_data (g : Program a b m) (F : Fin m → Poly) (σ : ℕ)
    (hs : 1 ≤ σ) (hn : size a b m ≤ σ)
    (cut : ∀ l r, UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight σ
      (fiber g F l r))
    (hi : Function.Injective (seed (a:=a) (b:=b) (A:=A) (B:=B)))
    (K : IntermediateField ℚ ℂ) (hfin : FiniteDimensional ℚ K) (hdeg : Module.finrank ℚ K ≤ σ)
    (hz : ∀ (s : State a b A B) (i : Fin (width a b)), seed s i ∈ K)
    (hc : Fintype.card (State a b A B) = A.card ^ width a b)
    (s : State a b A B)
    (P : MvPolynomial (Fin (width a b) ⊕ Fin m) ℂ)
    (hP : ∀ l r Z, UniformBombieriLang.DynamicalSetting.Irred (fiber g F l r) Z →
      UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight (ack 23 (σ+1)) Z →
      Z.Nontrivial → (∀ e, ¬ UniformBombieriLang.UniformBounds.GeneralPosition.Dominates e Z) →
      ∀ z ∈ Z, MvPolynomial.eval (g.project z) P = 0)
    (U : Set (List (State a b A B)))
    (valid : ∀ l ∈ U, ∃ t : Run a b m A B, l = List.ofFn t ∧
      encode t ∈ fiber g F (seed (t 0)) (seed (t (Fin.last m))) ∧
      MvPolynomial.eval (g.project (encode t)) P ≠ 0) :
    Nonempty (FiberData U A.card (width a b) σ) := by
  classical
  have count : Fintype.card (State a b A B × State a b A B) = A.card ^ (2*width a b) := by
    rw [Fintype.card_prod, hc, two_mul, pow_add A.card (width a b) (width a b)]
  let index := Fintype.equivFinOfCardEq count
  let read : List (State a b A B) → Run a b m A B := readRun s
  let edge := fun l => index (read l 0, read l (Fin.last m))
  let pin := fun j => fiber g F (seed (index.symm j).1) (seed (index.symm j).2)
  refine ⟨{K := K, finite := hfin, degree := hdeg,
           N := size a b m, hσ := hs, hN := hn, boundary := edge, coord := encode ∘ read,
           X := pin, E := fun _ => {z | MvPolynomial.eval (g.project z) P = 0},
           equations := fun _ => cut _ _, exceptional := ?_, inject := ?_, avoid := ?_}⟩
  · intro j Z hir hw no
    by_cases hp : Z.Subsingleton
    · exact Or.inl hp
    exact Or.inr (hP _ _ Z hir hw (Set.not_subsingleton_iff.mp hp) no)
  · intro l hl r hr he
    obtain ⟨t,rfl,_,_⟩ := valid l hl
    obtain ⟨u,rfl,_,_⟩ := valid r hr
    have eq : encode (read (List.ofFn t)) = encode (read (List.ofFn u)) := congrArg Prod.snd he
    simp only [read, readRun_ofFn] at eq
    exact congrArg _ (encode_injective hi eq)
  · intro l hl
    obtain ⟨t,rfl,hf,hp⟩ := valid l hl
    simp only [Function.comp_apply, pin, edge, read, readRun_ofFn, Equiv.symm_apply_apply]
    exact ⟨hf, hp, encode_mem hz t⟩


end ER.NF.Program.Flip

namespace ER.NF.Flip
open Finset

variable {S W : Type} {A B : Finset ℂ} {m p : ℕ}

/-- All complete histories away from the algebraic exception. -/
def regularPaths (F : Fin m → Poly) (e : Fin m → S ≃ W × (↥A × ↥B)) (seed : S → Fin p → ℂ)
    (P : MvPolynomial (Fin p ⊕ Fin m) ℂ) : Set (List S) :=
  {l | ∃ x : ℕ → S,
    l = List.ofFn (fun i : Fin (m+1) => x i.val) ∧
    (∀ i : Fin m, gateKey (e i) (table (F i)) (x i.val) =
      gateKey (e i) (table (F i)) (x (i.val+1))) ∧
    MvPolynomial.eval (Sum.elim (seed (x 0))
      (fun i : Fin m => observed e i (x (i.val+1)))) P ≠ 0}

/-- The geometric data needed by the finite proof. No condition on the number
of rational points is present. -/
structure Chart {m : ℕ} (F : Fin m → Poly) (A B : Finset ℂ) (p D σ : ℕ) where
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
theorem Chart.network {F : Poly} {D σ d : ℕ} (orient : Fin m → Bool)
    (g : Chart (fun i => orientation (orient i) F) A A p D σ)
    (hn : 0 < A.card)
    (hc : ∀ i, ∀ x ∈ A, ∀ z : ℂ,
      (A.filter fun y => table (orientation (orient i) F) x y = z).card ≤ d) :
    Nonempty (NetworkData F A A p m ((d+1)*D) σ) := by
  let := g.fS
  let := g.dS
  let := g.fW
  let := g.dW
  obtain ⟨Q,hq,hdeg,bad,size,win⟩ := strategies g.seed g.nonzero g.degree
  obtain ⟨history,hpre⟩ := observed_prefix (observed g.pairs)
  let step (i : Fin m) : Gate g.S (g.W × ℂ) := {
    key := gateKey (g.pairs i) (table (orientation (orient i) F))
    banned := fun h s =>
      let k := gateKey (g.pairs i) (table (orientation (orient i) F)) s
      let pair := history h s
      univ.filter fun t => gateKey (g.pairs i) (table (orientation (orient i) F)) t = k ∧
        (g.pairs i t).2.1.val ∈ bad pair.1 pair.2 }
  let initial := univ.filter fun s => MvPolynomial.eval (g.seed s) Q ≠ 0
  have subset : (paths (List.ofFn step) initial : Set (List g.S)) ⊆
      regularPaths (fun i => orientation (orient i) F) g.pairs g.seed g.P := by
    intro l hl
    obtain ⟨x,hx,h₀,hs⟩ := (paths_ofFn step initial l).mp hl
    refine ⟨x,hx,fun i => (mem_filter.mp (hs i)).2.1,?_⟩
    apply win (x 0) (mem_filter.mp h₀).2
    intro i hi
    have h := (mem_filter.mp (hs i)).2
    apply h.2
    refine mem_filter.mpr ⟨mem_univ _, h.1.symm, ?_⟩
    rw [hpre x i]
    exact hi
  refine ⟨{ S := g.S, W := g.W, states := g.states, initial := initial,
            initial_loss := ?_, steps := List.ofFn step, count := List.length_ofFn,
            pair := ?_, drop := ?_, fibers := g.geometry.restrict subset }⟩
  · apply sufficient_initial hn g.grid g.size g.seed g.inject g.mem g.states Q hq
    exact hdeg.trans (by rw [Nat.add_mul, one_mul]; omega)
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    change ∃ e : g.S ≃ g.W × (↥A × ↥A),
      gateKey (g.pairs i) (table (orientation (orient i) F)) = gateKey e (table F)
    cases orient i
    · exact ⟨g.pairs i, rfl⟩
    refine ⟨(g.pairs i).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)), ?_⟩
    funext s
    exact Prod.ext rfl (table_swap F _ _)
  · intro a ha h s
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    let b := bad (history h s).1 (history h s).2
    let k := gateKey (g.pairs i) (table (orientation (orient i) F)) s
    refine (gateKey_fiber_X_card (g.pairs i) (table (orientation (orient i) F)) k b
      d (fun x hx _ => hc i x hx _)).trans ?_
    exact Nat.mul_le_mul (Nat.le_succ _)
      (size _ _)


end ER.NF.Flip

namespace ER.NF.Program.Flip

variable {a b m D σ : ℕ} {A B : Finset ℂ}

theorem chart (g : Program a b m) (F : Fin m → Poly)
    (hs : 1 ≤ σ) (hn : size a b m ≤ σ) (hd : ∀ i, (F i).totalDegree ≤ σ)
    (h : Exceptional g F D σ) (ha : 0 < A.card) (he : A.card = B.card)
    (hK : Inputs σ A B) :
    Nonempty (NF.Flip.Chart F A B (width a b) D σ) := by
  classical
  obtain ⟨K,hfin,hKdegree,hA,hB⟩ := hK
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ha
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (he ▸ ha : 0 < B.card)
  let s : State a b A B := (fun _ => ⟨x,hx⟩, fun _ => ⟨y,hy⟩)
  obtain ⟨grid,hsz,hmem⟩ := exists_grid (a:=a) (b:=b) he
  obtain ⟨P,hP,hdeg,hE⟩ := h
  let U := NF.Flip.regularPaths F (g.pairs A B) seed P
  have valid : ∀ l ∈ U, ∃ t : Run a b m A B, l = List.ofFn t ∧
      encode t ∈ fiber g F (seed (t 0)) (seed (t (Fin.last m))) ∧
      MvPolynomial.eval (g.project (encode t)) P ≠ 0 := by
    intro l hl
    obtain ⟨u,rfl,hk,hu⟩ := hl
    let t : Run a b m A B := fun i => u i.val
    refine ⟨t,rfl,?_,?_⟩
    · refine ⟨atTime_encode t _,atTime_encode t _,?_⟩
      intro i
      rw [atTime_encode,atTime_encode]
      exact g.compatible_of_key (F i) i _ _ (hk i)
    · simpa only [project, atTime_encode, observe_eq, t, Fin.val_zero, Fin.val_succ] using hu
  obtain ⟨geom⟩ := history_data g F σ hs hn (fun l r => cutOut g F l r hs hd)
    seed_injective K hfin hKdegree (seed_mem hA hB) (states_card he) s P hE U valid
  exact ⟨{ S := State a b A B, W := Rest a b A B, states := states_card he,
           grid := grid, size := hsz, seed := seed, inject := seed_injective, mem := hmem,
           pairs := g.pairs A B, P := P, nonzero := hP, degree := hdeg, geometry := geom }⟩

end ER.NF.Program.Flip
