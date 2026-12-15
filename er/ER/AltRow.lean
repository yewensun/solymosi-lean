import ER.Alternating

/-!
# Pinned Jacobian over an arbitrary field

A single slot in block j starting at position i is
`Z j i + Z j (i+1) ^ r i`. Its derivative only uses these two positions.
The row of a gate subtracts the right slot differential from the left.
-/

namespace ER.Alternating.Grid

variable {k : Type} [Field k] {K L s : ℕ}

def regularPartial (r : ℕ → ℕ) (Z : ℕ → ℕ → k) (j i t : ℕ) : k :=
  if t = i then 1 else if t = i+1 then (r i : k) * Z j (i+1) ^ (r i - 1) else 0

def regularRow (r : ℕ → ℕ) (Z : ℕ → ℕ → k) (g : Index s) (x : Column K L s) : k :=
  (if left K g = x.val.1 then regularPartial r Z g.1.1 g.1.2 x.val.2 else 0) -
  (if right K g = x.val.1 then regularPartial r Z (g.1.1+1) g.1.2 x.val.2 else 0)

theorem regularRow_real (r : ℕ → ℕ) (g : Index s) (x : Column K L s) :
    regularRow r (point r) g x = row r g x := rfl

theorem map_regularRow {k' : Type} [Field k'] (φ : k →+* k') (r : ℕ → ℕ)
    (Z : ℕ → ℕ → k) (g : Index s) (x : Column K L s) :
    φ (regularRow r Z g x) = regularRow r (fun j i => φ (Z j i)) g x := by
  simp [regularRow,regularPartial,apply_ite φ]

end ER.Alternating.Grid
