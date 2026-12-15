import Mathlib

/-!
# Differential rank on the constant-row, constant-column rectangle

On an (m+1) by (n+1) grid write A and B for the two partial derivatives of
the common polynomial. Each internal edge meets two cells. Vanishing of
a weighted sum of the differential rows forces the product of the weight
with A to be constant along rows, and its product with B along columns.
A nonzero two-by-two minor of A/B then rules out a nonzero weight.

We use finite matrices for both the pinned equation differential and the
map from the horizontal increments to the remaining boundary variations.
-/

namespace ER.RectangleRank

variable {I J 𝕜 : Type*} [Field 𝕜]

/-- A witnessed failure of multiplicative separation. -/
def Minor (c : I → J → 𝕜) : Prop :=
  ∃ i k j l, c i j * c k l ≠ c i l * c k j

theorem minor_iff (c : I → J → 𝕜) :
    Minor c ↔ ¬ ∃ a : I → 𝕜, ∃ b : J → 𝕜, ∀ i j, c i j = a i * b j := by
  constructor
  · rintro ⟨i, k, j, l, h⟩ ⟨a, b, he⟩
    apply h
    simp_rw [he]
    ring
  · intro h
    by_contra hn
    unfold Minor at hn
    push Not at hn
    by_cases hz : ∀ i j, c i j = 0
    · exact h ⟨fun _ => 0, fun _ => 0, fun i j => by simp [hz]⟩
    push Not at hz
    obtain ⟨k, l, hkl⟩ := hz
    apply h
    refine ⟨fun i => c i l, fun j => c k j / c k l, fun i j => ?_⟩
    rw [← mul_div_assoc, eq_div_iff hkl]
    exact hn i k j l

/-- Common linear algebra step for the two rank assertions. -/
theorem no_dependence {c : I → J → 𝕜} (hc : ∀ i j, c i j ≠ 0)
    (hm : Minor c) (u : I → 𝕜) (v : J → 𝕜)
    (h : ∀ i j, u i = v j * c i j) :
    (∀ i, u i = 0) ∧ (∀ j, v j = 0) := by
  obtain ⟨i, k, j, l, hd⟩ := hm
  have hv (b : J) : v b = 0 := by
    by_contra hb
    have hui : u i ≠ 0 := by rw [h i b]; exact mul_ne_zero hb (hc i b)
    have hv' (a : J) : v a ≠ 0 := by
      intro ha
      apply hui
      rw [h i a, ha, zero_mul]
    apply hd
    apply mul_left_cancel₀ (mul_ne_zero (hv' j) (hv' l))
    calc
      _ = u i * u k := by rw [h i j, h k l]; ring
      _ = _ := by rw [h i l, h k j]; ring
  exact ⟨fun a => by rw [h a j, hv j, zero_mul], hv⟩

/-- Full row rank implies surjectivity of the matrix action. -/
theorem surjective_of_rows [Fintype I] [Fintype J] {M : Matrix I J 𝕜}
    (h : LinearIndependent 𝕜 M.row) : Function.Surjective M.mulVecLin := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact h.rank_matrix

section Boundary

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- With the incoming edges fixed, the outgoing variations are the row sums
of the horizontal increments and the negatives of their c-weighted column sums. -/
def boundary (c : I → J → 𝕜) : Matrix (I ⊕ J) (I × J) 𝕜 :=
  Matrix.of fun k z =>
    match k with
    | .inl i => if i = z.1 then 1 else 0
    | .inr j => if j = z.2 then -c z.1 z.2 else 0

theorem boundary_independent {c : I → J → 𝕜} (hc : ∀ i j, c i j ≠ 0)
    (hm : Minor c) : LinearIndependent 𝕜 (boundary c).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  have h (i : I) (j : J) : u (.inl i) = u (.inr j) * c i j := by
    have he := congrFun hu (i,j)
    rw [Finset.sum_apply, Fintype.sum_sum_type] at he
    simp [boundary, Matrix.row, mul_ite, ← sub_eq_add_neg, sub_eq_zero] at he
    exact he
  obtain ⟨h₁, h₂⟩ := no_dependence hc hm (fun i => u (.inl i)) (fun j => u (.inr j)) h
  rintro (i | j)
  · exact h₁ i
  · exact h₂ j

theorem boundary_rank {c : I → J → 𝕜} (hc : ∀ i j, c i j ≠ 0)
    (hm : Minor c) : (boundary c).rank = Fintype.card I + Fintype.card J := by
  simpa using (boundary_independent hc hm).rank_matrix

theorem boundary_surjective {c : I → J → 𝕜} (hc : ∀ i j, c i j ≠ 0)
    (hm : Minor c) : Function.Surjective (boundary c).mulVecLin :=
  surjective_of_rows (boundary_independent hc hm)

end Boundary

abbrev Cell (m n : ℕ) := Fin (m+1) × Fin (n+1)

/-- Horizontal interior edges first, vertical interior edges second. -/
abbrev Interior (m n : ℕ) :=
  (Fin (m+1) × Fin n) ⊕ (Fin m × Fin (n+1))

variable {m n : ℕ}

def quotient (A B : Cell m n → 𝕜) (i : Fin (m+1)) (j : Fin (n+1)) : 𝕜 :=
  A (i,j) / B (i,j)

/-- The interior matrix of the differentials of the equations
h(left,top)-h(right,bottom)=0. -/
def pinned (A B : Cell m n → 𝕜) : Matrix (Cell m n) (Interior m n) 𝕜 :=
  Matrix.of fun g e =>
    match e with
    | .inl (i, j) =>
        (if g = (i, j.succ) then A g else 0) -
        (if g = (i, j.castSucc) then A g else 0)
    | .inr (i, j) =>
        (if g = (i.succ, j) then B g else 0) -
        (if g = (i.castSucc, j) then B g else 0)

omit [Field 𝕜] in
private theorem along {k : ℕ} (f : Fin (k+1) → 𝕜)
    (h : ∀ i : Fin k, f i.succ = f i.castSucc) (j : Fin (k+1)) : f j = f 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => exact (h i).trans ih

variable {A B : Cell m n → 𝕜}

theorem pinned_independent (ha : ∀ g, A g ≠ 0) (hb : ∀ g, B g ≠ 0)
    (hm : Minor (quotient A B)) : LinearIndependent 𝕜 (pinned A B).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  have hH (i : Fin (m+1)) (j : Fin n) :
      u (i, j.succ) * A (i, j.succ) = u (i, j.castSucc) * A (i, j.castSucc) := by
    have he := congrFun hu (.inl (i,j))
    rw [Finset.sum_apply] at he
    simpa [pinned, Matrix.row, mul_sub, mul_ite, Finset.sum_sub_distrib, sub_eq_zero] using he
  have hV (j : Fin (n+1)) (i : Fin m) :
      u (i.succ, j) * B (i.succ, j) = u (i.castSucc, j) * B (i.castSucc, j) := by
    have he := congrFun hu (.inr (i,j))
    rw [Finset.sum_apply] at he
    simpa [pinned, Matrix.row, mul_sub, mul_ite, Finset.sum_sub_distrib, sub_eq_zero] using he
  let a (i : Fin (m+1)) := u (i,0) * A (i,0)
  let b (j : Fin (n+1)) := u (0,j) * B (0,j)
  have h₁ (i j) : u (i,j) * A (i,j) = a i :=
    along (fun l => u (i,l) * A (i,l)) (hH i) j
  have h₂ (i j) : u (i,j) * B (i,j) = b j :=
    along (fun k => u (k,j) * B (k,j)) (hV j) i
  have hc (i j) : quotient A B i j ≠ 0 := div_ne_zero (ha _) (hb _)
  have eq (i j) : a i = b j * quotient A B i j := by
    rw [← h₁ i j, ← h₂ i j, quotient, ← mul_div_assoc, eq_div_iff (hb _)]
    ring
  have hz := (no_dependence hc hm a b eq).1
  rintro ⟨i,j⟩
  exact (mul_eq_zero.mp ((h₁ i j).trans (hz i))).resolve_right (ha _)

theorem pinned_rank (ha : ∀ g, A g ≠ 0) (hb : ∀ g, B g ≠ 0)
    (hm : Minor (quotient A B)) : (pinned A B).rank = (m+1) * (n+1) := by
  simpa [Cell] using (pinned_independent ha hb hm).rank_matrix

theorem pinned_surjective (ha : ∀ g, A g ≠ 0) (hb : ∀ g, B g ≠ 0)
    (hm : Minor (quotient A B)) : Function.Surjective (pinned A B).mulVecLin :=
  surjective_of_rows (pinned_independent ha hb hm)

end ER.RectangleRank

namespace ER.RectangleRank

variable {I J 𝕜 : Type*} [Field 𝕜]

/-- Every pair of outgoing boundary variations is realized by a choice of
horizontal increments, with the incoming boundary kept fixed. -/
theorem prescribed_boundary [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {c : I → J → 𝕜} (hc : ∀ i j, c i j ≠ 0) (hm : Minor c)
    (u : I → 𝕜) (v : J → 𝕜) :
    ∃ a : I × J → 𝕜, (∀ i, (∑ j, a (i,j)) = u i) ∧
      (∀ j, (∑ i, -c i j * a (i,j)) = v j) := by
  obtain ⟨a, ha⟩ := boundary_surjective hc hm (Sum.elim u v)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have he := congrFun ha (.inl i)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
      boundary, ite_mul] using he
  · intro j
    have he := congrFun ha (.inr j)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      boundary, ite_mul] using he

variable {m n : ℕ} {A B : Cell m n → 𝕜}

/-- Kernel dimension for the differential with every boundary coordinate
pinned. Addition avoids all truncation conventions for natural subtraction. -/
theorem pinned_nullity (ha : ∀ g, A g ≠ 0) (hb : ∀ g, B g ≠ 0)
    (hm : Minor (quotient A B)) :
    Module.finrank 𝕜 (LinearMap.ker (pinned A B).mulVecLin) + (m+1) + (n+1) =
      (m+1) * (n+1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (pinned A B).mulVecLin
  have hh := pinned_rank ha hb hm
  unfold Matrix.rank at hh
  rw [hh, Module.finrank_pi] at h
  simp only [Interior, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  nlinarith

end ER.RectangleRank

namespace ER.RectangleRank

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : ℕ}

/-- A slot changes with a chosen interior coordinate exactly when the
coordinate is incident on the indicated side. -/
def move (g a : Cell m n) (f : 𝕜 → 𝕜) : 𝕜 → 𝕜 :=
  if g = a then f else fun _ => f 0

theorem move_zero (g a : Cell m n) (f : 𝕜 → 𝕜) : move g a f 0 = f 0 := by
  unfold move
  split <;> rfl

theorem move_deriv (g a : Cell m n) {f : 𝕜 → 𝕜} {d : 𝕜} (hf : HasDerivAt f d 0) :
    HasDerivAt (move g a f) (if g = a then d else 0) 0 := by
  unfold move
  split
  · exact hf
  · exact hasDerivAt_const _ _

/-- The gate equation along the coordinate line of one interior edge e.
At parameter zero the horizontal edges in each row have the common value x_i
and the vertical edges in each column have value y_j. -/
def gateAlong (h : 𝕜 → 𝕜 → 𝕜) (x : Fin (m+1) → 𝕜) (y : Fin (n+1) → 𝕜)
    (g : Cell m n) (e : Interior m n) : 𝕜 → 𝕜 :=
  match e with
  | .inl (i,j) =>
    let f (t : 𝕜) := h (x g.1 + t) (y g.2)
    move g (i, j.succ) f - move g (i, j.castSucc) f
  | .inr (i,j) =>
    let f (t : 𝕜) := h (x g.1) (y g.2 + t)
    move g (i.succ, j) f - move g (i.castSucc, j) f

/-- All the equations vanish at the constant-row, constant-column point. -/
theorem gate_zero (h : 𝕜 → 𝕜 → 𝕜) (x : Fin (m+1) → 𝕜) (y : Fin (n+1) → 𝕜)
    (g : Cell m n) (e : Interior m n) :
    gateAlong h x y g e 0 = 0 := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [gateAlong, move_zero]

variable {h : 𝕜 → 𝕜 → 𝕜} {x : Fin (m+1) → 𝕜} {y : Fin (n+1) → 𝕜}
  {A B : Cell m n → 𝕜}

/-- Identification of the entries of the finite pinned matrix with the
partial derivatives of the original equations. -/
theorem gate_deriv
    (hx : ∀ g : Cell m n, HasDerivAt (fun t => h t (y g.2)) (A g) (x g.1))
    (hy : ∀ g : Cell m n, HasDerivAt (h (x g.1)) (B g) (y g.2))
    (g : Cell m n) (e : Interior m n) :
    HasDerivAt (gateAlong h x y g e) (pinned A B g e) 0 := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · have hd : HasDerivAt (fun t => h (x g.1 + t) (y g.2)) (A g) 0 := by
      apply HasDerivAt.comp_const_add (f := fun t => h t (y g.2))
      simpa using hx g
    exact (move_deriv g (i,j.succ) hd).sub (move_deriv g (i,j.castSucc) hd)
  · have hd : HasDerivAt (fun t => h (x g.1) (y g.2 + t)) (B g) 0 := by
      apply HasDerivAt.comp_const_add (f := h (x g.1))
      simpa using hy g
    exact (move_deriv g (i.succ,j) hd).sub (move_deriv g (i.castSucc,j) hd)

def jacobian (h : 𝕜 → 𝕜 → 𝕜) (x : Fin (m+1) → 𝕜) (y : Fin (n+1) → 𝕜) :
    Matrix (Cell m n) (Interior m n) 𝕜 :=
  Matrix.of fun g e => deriv (gateAlong h x y g e) 0

theorem jacobian_eq
    (hx : ∀ g : Cell m n, HasDerivAt (fun t => h t (y g.2)) (A g) (x g.1))
    (hy : ∀ g : Cell m n, HasDerivAt (h (x g.1)) (B g) (y g.2)) :
    jacobian h x y = pinned A B := by
  ext g e
  exact (gate_deriv hx hy g e).deriv

/-- Full pinned rank at the witness, including for the complex ground field. -/
theorem jacobian_rank
    (hx : ∀ g : Cell m n, HasDerivAt (fun t => h t (y g.2)) (A g) (x g.1))
    (hy : ∀ g : Cell m n, HasDerivAt (h (x g.1)) (B g) (y g.2))
    (ha : ∀ g, A g ≠ 0) (hb : ∀ g, B g ≠ 0) (hm : Minor (quotient A B)) :
    (jacobian h x y).rank = (m+1) * (n+1) := by
  rw [jacobian_eq hx hy]
  exact pinned_rank ha hb hm

end
end ER.RectangleRank

namespace ER.RectangleRank

variable {I J 𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A two-by-two witness suffices for rectangles of all larger sizes:
one may repeat rows and columns when testing the differential at a point.
The sampling sets I,J need not be finite. -/
theorem witness (h : 𝕜 → 𝕜 → 𝕜) (X : I → 𝕜) (Y : J → 𝕜)
    (A B : I → J → 𝕜)
    (hx : ∀ i j, HasDerivAt (fun t => h t (Y j)) (A i j) (X i))
    (hy : ∀ i j, HasDerivAt (h (X i)) (B i j) (Y j))
    (ha : ∀ i j, A i j ≠ 0) (hb : ∀ i j, B i j ≠ 0)
    (hn : ¬ ∃ a : I → 𝕜, ∃ b : J → 𝕜, ∀ i j, A i j / B i j = a i * b j)
    (m n : ℕ) :
    ∃ x : Fin (m+2) → 𝕜, ∃ y : Fin (n+2) → 𝕜,
      (∀ g e, gateAlong h x y g e 0 = 0) ∧
      (jacobian h x y).rank = (m+2) * (n+2) := by
  obtain ⟨i, k, j, l, hd⟩ := (minor_iff (fun a b => A a b / B a b)).mpr hn
  let u (a : Fin (m+2)) := if a.val = 0 then i else k
  let v (b : Fin (n+2)) := if b.val = 0 then j else l
  let C (g : Cell (m+1) (n+1)) := A (u g.1) (v g.2)
  let D (g : Cell (m+1) (n+1)) := B (u g.1) (v g.2)
  have hm : Minor (quotient C D) := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simpa [u, v, C, D, quotient] using hd
  refine ⟨X ∘ u, Y ∘ v, gate_zero _ _ _, ?_⟩
  exact jacobian_rank (A := C) (B := D) (fun _ => hx _ _) (fun _ => hy _ _)
    (fun _ => ha _ _) (fun _ => hb _ _) hm

end ER.RectangleRank

namespace ER.RectangleRank

/-!
## Polynomial nonseparation gives a good point

The test polynomial uses two horizontal variables and two vertical variables.
Multiplying it by all the denominators, numerators and open-set conditions
before specialization ensures that the same point works for all of them.
-/

noncomputable section

open MvPolynomial

abbrev Axis := Fin 2 ⊕ Fin 2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

abbrev Bivar (𝕜 : Type*) [NontriviallyNormedField 𝕜] := MvPolynomial (Fin 2) 𝕜

def value (P : Bivar 𝕜) (x y : 𝕜) : 𝕜 := eval ![x,y] P

def corner (P : Bivar 𝕜) (i j : Fin 2) : MvPolynomial Axis 𝕜 :=
  rename ![Sum.inl i, Sum.inr j] P

/-- The cleared two-by-two determinant of the rational function A/B. -/
def cross (A B : Bivar 𝕜) : MvPolynomial Axis 𝕜 :=
  corner A 0 0 * corner A 1 1 * (corner B 0 1 * corner B 1 0) -
  corner A 0 1 * corner A 1 0 * (corner B 0 0 * corner B 1 1)

theorem eval_corner (P : Bivar 𝕜) (z : Axis → 𝕜) (i j : Fin 2) :
    eval z (corner P i j) = value P (z (.inl i)) (z (.inr j)) := by
  rw [corner, eval_rename, value]
  have he : z ∘ ![Sum.inl i, Sum.inr j] = ![z (.inl i), z (.inr j)] := by
    funext k
    fin_cases k <;> rfl
  rw [he]

private theorem corner_ne {P : Bivar 𝕜} (hP : P ≠ 0) (i j : Fin 2) :
    corner P i j ≠ 0 := by
  have hinj : Function.Injective (![Sum.inl i, Sum.inr j] : Fin 2 → Axis) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  intro he
  apply hP
  apply rename_injective _ hinj
  rw [map_zero]
  exact he

theorem good_corners {A B Q : Bivar 𝕜} (hd : cross A B ≠ 0) (hQ : Q ≠ 0) :
    ∃ x y : Fin 2 → 𝕜,
      (∀ i j, value A (x i) (y j) ≠ 0 ∧ value B (x i) (y j) ≠ 0 ∧
        value Q (x i) (y j) ≠ 0) ∧
      Minor (fun i j => value A (x i) (y j) / value B (x i) (y j)) := by
  have ha : A ≠ 0 := by intro h; apply hd; simp [cross, corner, h]
  have hb : B ≠ 0 := by intro h; apply hd; simp [cross, corner, h]
  let F := cross A B * ∏ i : Fin 2, ∏ j : Fin 2, corner (A * B * Q) i j
  have hF : F ≠ 0 := by
    refine mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))
    exact Finset.prod_ne_zero_iff.mpr fun j _ => corner_ne (mul_ne_zero (mul_ne_zero ha hb) hQ) i j
  have hz : ∃ z : Axis → 𝕜, eval z F ≠ 0 := by
    by_contra! h
    exact hF (MvPolynomial.funext fun z => by rw [h, map_zero])
  obtain ⟨z, hz⟩ := hz
  unfold F at hz
  rw [map_mul, map_prod] at hz
  have hp := (mul_ne_zero_iff.mp hz).2
  let x (i : Fin 2) := z (.inl i)
  let y (j : Fin 2) := z (.inr j)
  have hall (i j : Fin 2) :
      value A (x i) (y j) ≠ 0 ∧ value B (x i) (y j) ≠ 0 ∧ value Q (x i) (y j) ≠ 0 := by
    have hi := Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)
    rw [map_prod] at hi
    have hij := Finset.prod_ne_zero_iff.mp hi j (Finset.mem_univ _)
    rw [eval_corner] at hij
    simpa [x, y, value, mul_ne_zero_iff, and_assoc] using hij
  refine ⟨x, y, hall, 0, 1, 0, 1, ?_⟩
  intro he
  have hh := (mul_ne_zero_iff.mp hz).1
  apply hh
  simp only [cross, map_sub, map_mul, eval_corner, sub_eq_zero]
  rw [div_mul_div_comm, div_mul_div_comm] at he
  exact (div_eq_div_iff (mul_ne_zero (hall 0 0).2.1 (hall 1 1).2.1)
    (mul_ne_zero (hall 0 1).2.1 (hall 1 0).2.1)).mp he

theorem has_partial_x (P : Bivar 𝕜) (x y : 𝕜) :
    HasDerivAt (fun t => value P t y) (value (pderiv 0 P) x y) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [value] using hasDerivAt_const x a
  | add p q hp hq => simpa [value] using hp.fun_add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa [value, pderiv_mul, pderiv_X, add_comm, mul_comm] using hp.fun_mul (hasDerivAt_id' x)
    · simpa [value, pderiv_mul, pderiv_X, mul_comm] using hp.fun_mul (hasDerivAt_const x y)

theorem has_partial_y (P : Bivar 𝕜) (x y : 𝕜) :
    HasDerivAt (fun t => value P x t) (value (pderiv 1 P) x y) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [value] using hasDerivAt_const y a
  | add p q hp hq => simpa [value] using hp.fun_add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa [value, pderiv_mul, pderiv_X, mul_comm] using hp.fun_mul (hasDerivAt_const y x)
    · simpa [value, pderiv_mul, pderiv_X, add_comm, mul_comm] using hp.fun_mul (hasDerivAt_id' y)

/-- Any nonzero polynomial Q may be used to specify a simultaneous open set
at every slot. For example one can require both coordinates and the value to
be nonzero. No genericity hypothesis on the derivative evaluations is needed. -/
theorem polynomial_witness (P Q : Bivar 𝕜)
    (hd : cross (pderiv 0 P) (pderiv 1 P) ≠ 0) (hq : Q ≠ 0) (m n : ℕ) :
    ∃ x : Fin (m+2) → 𝕜, ∃ y : Fin (n+2) → 𝕜,
      (∀ i j, value (pderiv 0 P) (x i) (y j) ≠ 0 ∧
        value (pderiv 1 P) (x i) (y j) ≠ 0 ∧ value Q (x i) (y j) ≠ 0) ∧
      (∀ g e, gateAlong (value P) x y g e 0 = 0) ∧
      (jacobian (value P) x y).rank = (m+2) * (n+2) := by
  obtain ⟨X, Y, hall, i, k, j, l, hminor⟩ := good_corners hd hq
  let u (a : Fin (m+2)) := if a.val = 0 then i else k
  let v (b : Fin (n+2)) := if b.val = 0 then j else l
  let C (g : Cell (m+1) (n+1)) := value (pderiv 0 P) (X (u g.1)) (Y (v g.2))
  let D (g : Cell (m+1) (n+1)) := value (pderiv 1 P) (X (u g.1)) (Y (v g.2))
  have hm : Minor (quotient C D) := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simpa [u, v, C, D, quotient] using hminor
  refine ⟨X ∘ u, Y ∘ v, fun _ _ => hall _ _, gate_zero _ _ _, ?_⟩
  exact jacobian_rank (A := C) (B := D) (fun _ => has_partial_x P _ _)
    (fun _ => has_partial_y P _ _) (fun _ => (hall _ _).1) (fun _ => (hall _ _).2.1) hm

end
end ER.RectangleRank

namespace ER.RectangleRank

open MvPolynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Rational separation expressed as a polynomial identity. No values at
poles of the individual one-variable factors are required. -/
def RationallySeparated (A B : Bivar 𝕜) : Prop :=
  ∃ U V S T : Polynomial 𝕜, S ≠ 0 ∧ T ≠ 0 ∧ ∀ x y,
    value A x y * S.eval x * T.eval y = value B x y * U.eval x * V.eval y

private theorem line (P : Bivar 𝕜) (R S : Polynomial 𝕜) :
    ∃ W : Polynomial 𝕜, ∀ t, W.eval t = value P (R.eval t) (S.eval t) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun t => by simp [value]⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun t => by rw [Polynomial.eval_add, hp', hq']; simp [value]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    fin_cases i
    · exact ⟨p' * R, fun t => by rw [Polynomial.eval_mul, hp']; simp [value]⟩
    · exact ⟨p' * S, fun t => by rw [Polynomial.eval_mul, hp']; simp [value]⟩

/-- A vanishing four-variable determinant forces rational separation by
fixing one row and one column through a point where A and B are nonzero. -/
theorem cross_ne_of_nonseparation {A B : Bivar 𝕜} (ha : A ≠ 0) (hb : B ≠ 0)
    (hn : ¬ RationallySeparated A B) : cross A B ≠ 0 := by
  intro hd
  apply hn
  have hex : ∃ z : Fin 2 → 𝕜, eval z (A*B) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero ha hb (MvPolynomial.funext fun z => by rw [h, map_zero])
  obtain ⟨z, hz⟩ := hex
  let a := z 0
  let b := z 1
  have hab : z = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  have h₀ : value A a b ≠ 0 ∧ value B a b ≠ 0 := by
    rw [hab, map_mul] at hz
    exact mul_ne_zero_iff.mp hz
  obtain ⟨P, hP⟩ := line A Polynomial.X (Polynomial.C b)
  obtain ⟨Q, hQ⟩ := line A (Polynomial.C a) Polynomial.X
  obtain ⟨R, hR⟩ := line B Polynomial.X (Polynomial.C b)
  obtain ⟨T, hT⟩ := line B (Polynomial.C a) Polynomial.X
  simp only [Polynomial.eval_X, Polynomial.eval_C] at hP hQ hR hT
  refine ⟨P * Polynomial.C (value B a b), Q, R * Polynomial.C (value A a b), T,
    ?_, ?_, ?_⟩
  · apply mul_ne_zero
    · intro he
      apply h₀.2
      rw [← hR a, he, Polynomial.eval_zero]
    · exact Polynomial.C_ne_zero.mpr h₀.1
  · intro he
    apply h₀.2
    rw [← hT b, he, Polynomial.eval_zero]
  · intro x y
    have he := congrArg (eval (Sum.elim ![x,a] ![y,b] : Axis → 𝕜)) hd
    simp only [cross, map_sub, map_zero, map_mul, eval_corner, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero] at he
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        hP, hQ, hR, hT]
    convert he using 1 <;> ring

/-- Polynomial form of the rectangular differential-rank assertion directly
from nonseparation of the quotient of the two formal partial derivatives. -/
theorem nonseparated_witness (P Q : Bivar 𝕜)
    (ha : pderiv 0 P ≠ 0) (hb : pderiv 1 P ≠ 0)
    (hn : ¬ RationallySeparated (pderiv 0 P) (pderiv 1 P)) (hq : Q ≠ 0) (m n : ℕ) :
    ∃ x : Fin (m+2) → 𝕜, ∃ y : Fin (n+2) → 𝕜,
      (∀ i j, value (pderiv 0 P) (x i) (y j) ≠ 0 ∧
        value (pderiv 1 P) (x i) (y j) ≠ 0 ∧ value Q (x i) (y j) ≠ 0) ∧
      (∀ g e, gateAlong (value P) x y g e 0 = 0) ∧
      (jacobian (value P) x y).rank = (m+2) * (n+2) :=
  polynomial_witness P Q (cross_ne_of_nonseparation ha hb hn) hq m n

end ER.RectangleRank
