import ER.NF.Statement
import ER.GenericCut

/-! A concrete schedule of successive replacements of one X and one Y coordinate.
All histories use coordinates in a fixed affine space, also over ℂ. -/
namespace ER.NF

structure Program (a b m : ℕ) where
  row : Fin m → Fin (a+1)
  col : Fin m → Fin (b+1)

namespace Program
open MvPolynomial UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

abbrev width (a b : ℕ) := (a+1)+(b+1)
abbrev size (a b m : ℕ) := (m+1)*width a b
abbrev State (a b : ℕ) (A B : Finset ℂ) := (Fin (a+1) → ↥A) × (Fin (b+1) → ↥B)
abbrev Rest (a b : ℕ) (A B : Finset ℂ) := (Fin a → ↥A) × (Fin b → ↥B)

variable {a b m : ℕ}

/-- The order of the gates does not depend on the ground field of the samples. -/
def toER (g : Program a b m) : ER.Program a b m := ⟨g.row, g.col⟩

def ofER (g : ER.Program a b m) : Program a b m := ⟨g.row, g.col⟩

@[simp] theorem toER_ofER (g : ER.Program a b m) : (ofER g).toER = g := rfl
@[simp] theorem ofER_toER (g : Program a b m) : ofER g.toER = g := rfl

def cell (i : Fin (m+1)) (j : Fin (width a b)) : Fin (size a b m) :=
  finProdFinEquiv (i,j)

def xSlot (g : Program a b m) (i : Fin m) : Fin (width a b) := (g.row i).castAdd (b+1)
def ySlot (g : Program a b m) (i : Fin m) : Fin (width a b) := (g.col i).natAdd (a+1)

noncomputable def seed {A B : Finset ℂ} (s : State a b A B) : Fin (width a b) → ℂ :=
  Fin.append (fun i => (s.1 i).val) (fun j => (s.2 j).val)

noncomputable def atTime (z : Fin (size a b m) → ℂ) (i : Fin (m+1)) :
    Fin (width a b) → ℂ := fun j => z (cell i j)

def Compatible (g : Program a b m) (F : Poly) (i : Fin m)
    (u v : Fin (width a b) → ℂ) : Prop :=
  (∀ j, j ≠ g.xSlot i → j ≠ g.ySlot i → u j = v j) ∧
    aeval ![u (g.xSlot i), u (g.ySlot i)] F =
    aeval ![v (g.xSlot i), v (g.ySlot i)] F

def fiber (g : Program a b m) (F : Poly) (l r : Fin (width a b) → ℂ) :
    Set (Fin (size a b m) → ℂ) :=
  {z | atTime z 0 = l ∧ atTime z (Fin.last m) = r ∧
    ∀ i : Fin m, g.Compatible F i (atTime z i.castSucc) (atTime z i.succ)}

noncomputable def project (g : Program a b m) (z : Fin (size a b m) → ℂ) :
    Fin (width a b) ⊕ Fin m → ℂ :=
  Sum.elim (atTime z 0) (fun i => atTime z i.succ (g.xSlot i))

section Generic

variable {k K : Type}

abbrev cut (z : Fin (size a b m) → K) (t : Fin (m+1)) : Fin (width a b) → K :=
  ER.Program.cut z t

abbrev cutProjection (g : Program a b m) (z : Fin (size a b m) → K) :
    Fin (width a b) ⊕ Fin m → K :=
  g.toER.cutProjection z

abbrev CutCompatible [Field k] [Field K] [Algebra k K] (g : Program a b m)
    (H : MvPolynomial (Fin 2) k) (z : Fin (size a b m) → K) : Prop :=
  g.toER.CutCompatible H z

theorem slots_ne (g : Program a b m) (i : Fin m) : g.xSlot i ≠ g.ySlot i :=
  g.toER.slots_ne i

theorem cut_eq_atTime (w : Fin (size a b m) → ℂ) (t : Fin (m + 1)) :
    cut w t = atTime w t := rfl

theorem cutProjection_eq_project (g : Program a b m) (w : Fin (size a b m) → ℂ) :
    g.cutProjection w = g.project w := rfl

theorem cutCompatible_iff (g : Program a b m) (F : Poly) (w : Fin (size a b m) → ℂ) :
    g.CutCompatible F w ↔
      ∀ i : Fin m, g.Compatible F i (atTime w i.castSucc) (atTime w i.succ) := Iff.rfl

end Generic

/-- A single nonzero projected polynomial cuts out all bounded-complexity,
positive-dimensional exceptional pieces in all the boundary fibers. -/
def Exceptional (g : Program a b m) (F : Poly) (D σ : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin (width a b) ⊕ Fin m) ℂ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
    ∀ l r Z, Irred (g.fiber F l r) Z → CutOutInWeight (ack 23 (σ+1)) Z →
      Z.Nontrivial → (∀ e, ¬ Dominates e Z) → ∀ z ∈ Z, eval (g.project z) P = 0

end Program
end ER.NF

