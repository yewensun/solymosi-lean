import ER.NF.Program
import ER.NF.Network

namespace ER.NF.Program

variable {a b m : ℕ} {A B : Finset ℂ}

abbrev Run (a b m : ℕ) (A B : Finset ℂ) := Fin (m+1) → State a b A B

noncomputable def encode (t : Run a b m A B) : Fin (size a b m) → ℂ :=
  fun k => let ij : Fin (m+1) × Fin (width a b) := finProdFinEquiv.symm k
           seed (t ij.1) ij.2

@[simp] theorem atTime_encode (t : Run a b m A B) (i : Fin (m+1)) :
    atTime (encode t) i = seed (t i) := by
  funext j
  simp [atTime, encode, cell]

theorem encode_injective (hi : Function.Injective (seed (a:=a) (b:=b) (A:=A) (B:=B))) :
    Function.Injective (encode (a:=a) (b:=b) (m:=m) (A:=A) (B:=B)) := by
  intro t u h
  funext i
  apply hi
  rw [← atTime_encode, ← atTime_encode, h]

theorem encode_mem {K : IntermediateField ℚ ℂ}
    (hz : ∀ (s : State a b A B) (i : Fin (width a b)), seed s i ∈ K)
    (t : Run a b m A B) (j : Fin (size a b m)) : encode t j ∈ K := by
  unfold encode
  exact hz _ _

/-- The value on malformed lists is irrelevant. -/
def readRun (s : State a b A B) (l : List (State a b A B)) : Run a b m A B :=
  fun i => l[i.val]?.getD s

@[simp] theorem readRun_ofFn (s : State a b A B) (t : Run a b m A B) :
    readRun (m:=m) s (List.ofFn t) = t := by
  funext i
  unfold readRun
  rw [List.getElem?_eq_getElem (by simpa using i.isLt), List.getElem_ofFn]
  rfl

theorem history_data (g : Program a b m) (F : Poly) (σ : ℕ)
    (hs : 1 ≤ σ) (hn : size a b m ≤ σ)
    (cut : ∀ l r, UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight σ
      (g.fiber F l r))
    (hi : Function.Injective (seed (a:=a) (b:=b) (A:=A) (B:=B)))
    (K : IntermediateField ℚ ℂ) (hfin : FiniteDimensional ℚ K) (hdeg : Module.finrank ℚ K ≤ σ)
    (hz : ∀ (s : State a b A B) (i : Fin (width a b)), seed s i ∈ K)
    (hc : Fintype.card (State a b A B) = A.card ^ width a b)
    (s : State a b A B)
    (P : MvPolynomial (Fin (width a b) ⊕ Fin m) ℂ)
    (hP : ∀ l r Z, UniformBombieriLang.DynamicalSetting.Irred (g.fiber F l r) Z →
      UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight (ack 23 (σ+1)) Z →
      Z.Nontrivial → (∀ e, ¬ UniformBombieriLang.UniformBounds.GeneralPosition.Dominates e Z) →
      ∀ z ∈ Z, MvPolynomial.eval (g.project z) P = 0)
    (U : Set (List (State a b A B)))
    (valid : ∀ l ∈ U, ∃ t : Run a b m A B, l = List.ofFn t ∧
      encode t ∈ g.fiber F (seed (t 0)) (seed (t (Fin.last m))) ∧
      MvPolynomial.eval (g.project (encode t)) P ≠ 0) :
    Nonempty (FiberData U A.card (width a b) σ) := by
  classical
  have count : Fintype.card (State a b A B × State a b A B) = A.card ^ (2*width a b) := by
    rw [Fintype.card_prod, hc, two_mul, pow_add A.card (width a b) (width a b)]
  let index := Fintype.equivFinOfCardEq count
  let read : List (State a b A B) → Run a b m A B := readRun s
  let edge := fun l => index (read l 0, read l (Fin.last m))
  let pin := fun j => g.fiber F (seed (index.symm j).1) (seed (index.symm j).2)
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

end ER.NF.Program
