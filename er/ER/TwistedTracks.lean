import ER.Families

/-!
# Diagonal tracks in a shifted rectangular grid

A gate (i,j,z) meets horizontal wire (i,z) and vertical wire
(j,z + i*j). The two slots of a gate lie on consecutive diagonals.
The residue in a diagonal label compensates for the changes in the
vertical wire index. It uses an integer triangular number before reduction,
so it makes sense even for even moduli.
-/

namespace ER.Twisted

variable {u v s : ℕ}

/-- Labels of the incoming pair. -/
def inLabel (i : Fin u) (j : Fin v) (z : ZMod s) : ℕ × ZMod s :=
  (i.val + j.val, z - (j.val.choose 2 : ZMod s))

/-- Labels of the outgoing pair. -/
def outLabel (i : Fin u) (j : Fin v) (z : ZMod s) : ℕ × ZMod s :=
  (i.val + j.val + 1, z - ((j.val + 1).choose 2 : ZMod s))

theorem inLabel_eq (i : Fin u) (j : Fin v) (z : ZMod s) :
    inLabel i j z = (i.val + j.val, z - ((j.val * (j.val - 1) / 2 : ℕ) : ZMod s)) := by
  rw [inLabel, Nat.choose_two_right]

theorem outLabel_eq (i : Fin u) (j : Fin v) (z : ZMod s) :
    outLabel i j z = (i.val + j.val + 1, z - ((j.val * (j.val + 1) / 2 : ℕ) : ZMod s)) := by
  rw [outLabel, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (j.val + 1)]

theorem inLabel_ne_outLabel (i : Fin u) (j : Fin v) (z : ZMod s) :
    inLabel i j z ≠ outLabel i j z := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Prod.fst h)

private theorem choose_succ (j : ℕ) : (j + 1).choose 2 = j + j.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- The difference of the two residues recovers the column index modulo s. -/
theorem label_difference (i : Fin u) (j : Fin v) (z : ZMod s) :
    (inLabel i j z).2 - (outLabel i j z).2 = (j.val : ZMod s) := by
  simp only [inLabel, outLabel, choose_succ, Nat.cast_add]
  abel

/-- The horizontal wire is unchanged along the row. -/
theorem outLabel_x_next (i : Fin u) (j j' : Fin v) (z : ZMod s)
    (hj : j.val + 1 = j'.val) : outLabel i j z = inLabel i j' z := by
  simp only [outLabel, inLabel, ← hj, Nat.add_assoc]

/-- The vertical wire has constant value z + i*j, hence its next gate
has residue z − j. -/
theorem outLabel_y_next (i i' : Fin u) (j : Fin v) (z : ZMod s)
    (hi : i.val + 1 = i'.val) : outLabel i j z = inLabel i' j (z - (j.val : ZMod s)) := by
  apply Prod.ext
  · simp only [outLabel, inLabel]
    omega
  · simp only [outLabel, inLabel, choose_succ, Nat.cast_add, sub_sub]

variable {i i' : Fin u} {j j' : Fin v} {z z' : ZMod s}

theorem labels_forward_once (hs : v < s)
    (he : inLabel i j z = inLabel i' j' z') (hf : outLabel i j z = outLabel i' j' z') :
    i = i' ∧ j = j' ∧ z = z' := by
  have hres := label_difference i j z
  rw [he, hf, label_difference] at hres
  have hval := congrArg ZMod.val hres
  rw [ZMod.val_natCast_of_lt (j'.isLt.trans hs),
    ZMod.val_natCast_of_lt (j.isLt.trans hs)] at hval
  have hcol : j = j' := Fin.ext hval.symm
  subst j'
  simp only [inLabel, Prod.mk.injEq] at he
  exact ⟨Fin.ext (Nat.add_right_cancel he.1), rfl, sub_left_inj.mp he.2⟩

theorem labels_no_reverse (he : inLabel i j z = outLabel i' j' z')
    (hf : outLabel i j z = inLabel i' j' z') : False := by
  simp only [inLabel, outLabel, Prod.mk.injEq] at he hf
  omega

/-- Even disregarding the order of the two slots, a pair of tracks occurs
at most once in the entire rectangle. -/
theorem labels_once (hs : v < s)
    (h : (inLabel i j z = inLabel i' j' z' ∧ outLabel i j z = outLabel i' j' z') ∨
         (inLabel i j z = outLabel i' j' z' ∧ outLabel i j z = inLabel i' j' z')) :
    i = i' ∧ j = j' ∧ z = z' := by
  rcases h with ⟨he, hf⟩ | ⟨he, hf⟩
  · exact labels_forward_once hs he hf
  · exact (labels_no_reverse he hf).elim

/-! ## The finite matching used by the alternating order estimate -/

abbrev Track (u v s : ℕ) := Fin (u+v+1) × ZMod s

def inTrack (i : Fin u) (j : Fin v) (z : ZMod s) : Track u v s :=
  (⟨i.val + j.val, by omega⟩, (inLabel i j z).2)

def outTrack (i : Fin u) (j : Fin v) (z : ZMod s) : Track u v s :=
  (⟨i.val + j.val + 1, by omega⟩, (outLabel i j z).2)

private def forget {n : ℕ} (x : Fin n × ZMod s) : ℕ × ZMod s := (x.1.val, x.2)

private theorem forget_injective {n : ℕ} : Function.Injective (forget (n := n) (s := s)) := by
  intro a b h
  simp only [forget, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

theorem inTrack_ne_outTrack (i : Fin u) (j : Fin v) (z : ZMod s) :
    inTrack i j z ≠ outTrack i j z :=
  fun h => inLabel_ne_outLabel i j z (congrArg forget h)

theorem outTrack_x_next (i : Fin u) (j j' : Fin v) (z : ZMod s)
    (hj : j.val + 1 = j'.val) : outTrack i j z = inTrack i j' z :=
  forget_injective (outLabel_x_next i j j' z hj)

theorem outTrack_y_next (i i' : Fin u) (j : Fin v) (z : ZMod s)
    (hi : i.val + 1 = i'.val) : outTrack i j z = inTrack i' j (z - (j.val : ZMod s)) :=
  forget_injective (outLabel_y_next i i' j z hi)

/-- The crossed sweep moves along rows in increasing column order and
against the original wiring on each column. -/
def stage (i : Fin u) (j : Fin v) : ℕ := u - 1 - i.val + j.val

theorem stage_lt (i : Fin u) (j : Fin v) : stage i j < u + v - 1 := by
  unfold stage
  omega

theorem stage_x_next (i : Fin u) (j j' : Fin v) (hj : j.val + 1 = j'.val) :
    stage i j + 1 = stage i j' := by
  unfold stage
  omega

theorem stage_y_next (i i' : Fin u) (j : Fin v) (hi : i.val + 1 = i'.val) :
    stage i' j + 1 = stage i j := by
  unfold stage
  omega

def Forward (u v s t : ℕ) (a b : Track u v s) : Prop :=
  ∃ (i : Fin u) (j : Fin v) (z : ZMod s),
    stage i j = t ∧ inTrack i j z = a ∧ outTrack i j z = b

def Meet (u v s t : ℕ) (a b : Track u v s) : Prop :=
  Forward u v s t a b ∨ Forward u v s t b a

variable {a b c : Track u v s} {t t' : ℕ}

private theorem forward_once (hs : v < s) (h : Forward u v s t a b)
    (h' : Forward u v s t' a b) : t = t' := by
  obtain ⟨i, j, z, rfl, rfl, rfl⟩ := h
  obtain ⟨i', j', z', rfl, he, hf⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := labels_forward_once (i := i') (j := j') (z := z')
    (i' := i) (j' := j) (z' := z) hs (congrArg forget he) (congrArg forget hf)
  rfl

private theorem forward_no_reverse (h : Forward u v s t a b)
    (h' : Forward u v s t' b a) : False := by
  obtain ⟨i, j, z, _, rfl, rfl⟩ := h
  obtain ⟨i', j', z', _, he, hf⟩ := h'
  exact labels_no_reverse (i := i') (j := j') (z := z') (i' := i) (j' := j) (z' := z)
    (congrArg forget he) (congrArg forget hf)

/-- A finite matching with no repeat of an unordered pair. -/
theorem matching (u : ℕ) (hs : v < s) : Alternating.Matching (Meet u v s) where
  symm := fun h => Or.symm h
  distinct := by
    intro t a b h he
    subst b
    rcases h with h | h <;> exact forward_no_reverse h h
  once := by
    intro t t' a b h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact forward_once hs h h'
    · exact (forward_no_reverse h h').elim
    · exact (forward_no_reverse h h').elim
    · exact forward_once hs h h'

/-- At a fixed stage the label of either slot determines the gate,
without any restriction on s. -/
theorem inTrack_once (ht : stage i j = stage i' j')
    (he : inTrack i j z = inTrack i' j' z') : i = i' ∧ j = j' ∧ z = z' := by
  have hd := congrArg (fun a : Track u v s => a.1.val) he
  simp only [inTrack] at hd
  unfold stage at ht
  have hi : i = i' := Fin.ext (by omega)
  have hj : j = j' := Fin.ext (by omega)
  subst i' j'
  simp [inTrack, inLabel] at he
  exact ⟨rfl, rfl, he⟩

theorem outTrack_once (ht : stage i j = stage i' j')
    (he : outTrack i j z = outTrack i' j' z') : i = i' ∧ j = j' ∧ z = z' := by
  have hd := congrArg (fun a : Track u v s => a.1.val) he
  simp only [outTrack] at hd
  unfold stage at ht
  have hi : i = i' := Fin.ext (by omega)
  have hj : j = j' := Fin.ext (by omega)
  subst i' j'
  simp [outTrack, outLabel] at he
  exact ⟨rfl, rfl, he⟩

theorem inTrack_ne_outTrack_at (ht : stage i j = stage i' j') :
    inTrack i j z ≠ outTrack i' j' z' := by
  intro he
  have hd := congrArg (fun a : Track u v s => a.1.val) he
  simp only [inTrack, outTrack] at hd
  unfold stage at ht
  omega

theorem partner_unique (h : Meet u v s t a b) (h' : Meet u v s t a c) : b = c := by
  rcases h with ⟨i, j, z, ht, rfl, rfl⟩ | ⟨i, j, z, ht, rfl, rfl⟩ <;>
    rcases h' with ⟨i', j', z', ht', he, hf⟩ | ⟨i', j', z', ht', he, hf⟩
  · obtain ⟨rfl, rfl, rfl⟩ := inTrack_once (ht'.trans ht.symm) he
    exact hf
  · exact (inTrack_ne_outTrack_at (ht.trans ht'.symm) hf.symm).elim
  · exact (inTrack_ne_outTrack_at (ht'.trans ht.symm) he).elim
  · obtain ⟨rfl, rfl, rfl⟩ := outTrack_once (ht'.trans ht.symm) hf
    exact he

open Finset Alternating.Grid

/-- Each of the 2k interfaces has exactly k permitted positions.
Halving the position index is injective once its parity is prescribed. -/
theorem altM_eq (k : ℕ) : altM k = k * (2*k) * (2*k+1) := by
  let s := 2*k+1
  let A := (range (2*k) ×ˢ range k) ×ˢ (univ : Finset (ZMod s))
  have ha : A.card = k * (2*k) * (2*k+1) := by
    simp [A, s, ZMod.card, Nat.mul_comm k (2*k)]
  apply le_antisymm
  · rw [← ha]
    unfold altM
    apply card_le_card_of_injOn (fun g : Index s => ((g.1.1, g.1.2 / 2), g.2))
    · intro g hg
      obtain ⟨hi, hj, _⟩ := mem_gates.mp hg
      simp [A, hi]
      omega
    · intro g hg h hh e
      obtain ⟨_, _, eg⟩ := mem_gates.mp hg
      obtain ⟨_, _, eh⟩ := mem_gates.mp hh
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.1.1 (by omega)) e.2
  · have h := gates_lower (2*k) (2*k) (2*k+1)
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.mul_comm (2*k)] at h
    exact h

/-- Enumerate the 2k−1 interior blocks, followed by one exterior track
for each position. Odd and even positions use opposite ends. -/
private def encode (k : ℕ) (x : ℕ × ZMod s) : Index s :=
  if x.1 < 2*k-1 then ((x.1+1, 0), x.2)
  else
    let j := x.1 - (2*k-1)
    ((if j % 2 = 0 then 2*k else 0, j+1), x.2)

private theorem encode_injective (k : ℕ) : Function.Injective (encode (s := s) k) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  simp only [encode] at he
  by_cases hi : i < 2*k - 1 <;> by_cases hj : j < 2*k - 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] at he <;>
    exact Prod.ext (by omega) he.2

private theorem encode_mem [NeZero s] (k : ℕ) (hk : 1 ≤ k)
    (x : ℕ × ZMod s) (hx : x.1 < 4*k-1) :
    encode k x ∈ Alternating.Grid.paths (2*k) (2*k) s := by
  unfold encode Alternating.Grid.paths
  split
  next ht =>
    let j := x.1+1
    let i := (j+1) % 2
    have hj : j < 2*k := by unfold j; omega
    refine mem_union_left _ (mem_image.mpr ⟨((j, i), x.2), ?_, ?_⟩)
    · apply mem_gates.mpr
      dsimp only [i]
      omega
    · simp [left, tag, j, hj.ne]
  next ht =>
    let i := x.1 - (2*k-1)
    have hi : i < 2*k := by unfold i; omega
    by_cases he : i % 2 = 0
    · refine mem_union_right _ (mem_image.mpr ⟨((2*k-1, i), x.2 - (↑(i+1 : ℕ) : ZMod s)), ?_, ?_⟩)
      · apply mem_gates.mpr
        dsimp only
        omega
      · simp [right, tag, show 2*k-1+1 = 2*k by omega, i, show (x.1 - (2*k-1)) % 2 = 0 from he]
    · refine mem_union_left _ (mem_image.mpr ⟨((0, i), x.2), ?_, ?_⟩)
      · apply mem_gates.mpr
        dsimp only
        omega
      · simp [left, tag, i, show (x.1 - (2*k-1)) % 2 ≠ 0 from he]

theorem altP_many (k : ℕ) (hk : 1 ≤ k) :
    (4*k-1) * (2*k+1) ≤ altP k := by
  let A := range (4*k-1) ×ˢ (univ : Finset (ZMod (2*k+1)))
  have ha : A.card = (4*k-1) * (2*k+1) := by simp [A, ZMod.card]
  rw [← ha]
  exact card_le_card_of_injOn (encode k)
    (fun x hx => encode_mem k hk x (mem_range.mp (mem_product.mp hx).1))
    (encode_injective k).injOn

/-- Thus the k × 2k shifted grid fits the alternating shape, with spare
wires permitted on the boundary. -/
theorem altP_lower (k : ℕ) (hk : 1 ≤ k) :
    (k + 2*k) * (2*k+1) ≤ altP k :=
  (Nat.mul_le_mul_right _ (show k + 2*k ≤ 4*k-1 by omega)).trans (altP_many k hk)

end ER.Twisted
