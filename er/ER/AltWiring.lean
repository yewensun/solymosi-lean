import ER.Wiring
import ER.Alternating

/-!
# Labels of the alternating grid

On an edge between consecutive positions the even endpoint belongs to X
and the odd endpoint belongs to Y. Each gate replaces its left edge with
its right edge while preserving those two sorts.
-/

namespace ER.Alternating.Grid

abbrev Raw (s : ℕ) := Index s × ℕ

variable {K L s a b m : ℕ}

def xIn (K : ℕ) (g : Index s) : Raw s :=
  (left K g, if g.1.2 % 2 = 0 then g.1.2 else g.1.2+1)

def yIn (K : ℕ) (g : Index s) : Raw s :=
  (left K g, if g.1.2 % 2 = 0 then g.1.2+1 else g.1.2)

def xOut (K : ℕ) (g : Index s) : Raw s :=
  (right K g, if g.1.2 % 2 = 0 then g.1.2 else g.1.2+1)

def yOut (K : ℕ) (g : Index s) : Raw s :=
  (right K g, if g.1.2 % 2 = 0 then g.1.2+1 else g.1.2)

/-- A realization of the alternating grid by an ordered program. -/
structure Layout (K L s a b m : ℕ) [NeZero s] where
  e : Fin m ≃ Gate K L s
  g : Program a b m
  v : Program.Vertex a b m → Raw s
  inj : Function.Injective v
  xIn : ∀ i, v (g.inX i) = Grid.xIn K (e i).val
  yIn : ∀ i, v (g.inY i) = Grid.yIn K (e i).val
  xOut : ∀ i, v (Program.outX i) = Grid.xOut K (e i).val
  yOut : ∀ i, v (Program.outY i) = Grid.yOut K (e i).val
  start_fresh : ∀ j, (∃ i, v (Program.start j) = Grid.xIn K (e i).val ∨
      v (Program.start j) = Grid.yIn K (e i).val) ∧
    ∀ i, v (Program.start j) ≠ Grid.xOut K (e i).val ∧
      v (Program.start j) ≠ Grid.yOut K (e i).val

end ER.Alternating.Grid
