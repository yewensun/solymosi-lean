import Mathlib

/-!
Section 5. Count all collisions on a table by grouping them into ordered row pairs.
The bound for the nonexceptional pairs is the only geometric input to the final estimate.
-/

namespace ER

open Finset

variable {K : Type*} [DecidableEq K]

/-- Number of ordered pairs of columns where the indicated rows agree. -/
def rowCollisions (h : ℤ → ℤ → K) (B : Finset ℤ) (p : ℤ × ℤ) : ℕ :=
  ((B ×ˢ B).filter fun z => h p.1 z.1 = h p.2 z.2).card

/-- Cauchy–Schwarz on the sizes of the fibers of a finite map. -/
private theorem square_le_image_mul_collisions {α : Type*} (S : Finset α) (f : α → K) :
    S.card ^ 2 ≤ (S.image f).card * ((S ×ˢ S).filter fun z => f z.1 = f z.2).card := by
  let T := (S ×ˢ S).filter fun z => f z.1 = f z.2
  have hmap : Set.MapsTo (fun z : α × α => f z.1) T (S.image f) := by
    intro z hz
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1
  have heq : T.card = ∑ y ∈ S.image f, (S.filter fun z => f z = y).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro y _
    rw [sq, ← card_product]
    apply congrArg Finset.card
    ext z
    simp only [T, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, e⟩, h⟩
      exact ⟨⟨h₁, h⟩, h₂, e.symm.trans h⟩
    · rintro ⟨⟨h₁, e₁⟩, h₂, e₂⟩
      exact ⟨⟨⟨h₁, h₂⟩, e₁.trans e₂.symm⟩, e₁⟩
  change S.card ^ 2 ≤ (S.image f).card * T.card
  rw [heq, card_eq_sum_card_image f S]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (S.image f) 1
    (fun y => (S.filter fun z => f z = y).card)

/-- Regroup the collisions by the two row indices. -/
theorem row_collision_energy (A B : Finset ℤ) (h : ℤ → ℤ → K) :
    (A.card * B.card) ^ 2 ≤
      ((A ×ˢ B).image (fun z => h z.1 z.2)).card * ∑ p ∈ A ×ˢ A, rowCollisions h B p := by
  rw [← card_product]
  refine (square_le_image_mul_collisions (A ×ˢ B) (fun z => h z.1 z.2)).trans ?_
  apply Nat.mul_le_mul_left
  let T := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter
    fun z => h z.1.1 z.2.1 = h z.1.2 z.2.2
  apply le_of_eq
  calc
    _ = T.card := card_equiv (.prodProdProdComm _ _ _ _) (by
      simp [T, and_and_and_comm])
    _ = _ := by
      unfold T rowCollisions
      rw [card_filter, sum_product]
      simp only [card_filter]

/-- The rectangular statement allows for deletion of constant rows. -/
theorem row_image_bound {A B : Finset ℤ} {h : ℤ → ℤ → K} {E : Finset (ℤ × ℤ)}
    {C D B₀ : ℕ} (hB : 0 < B.card) (hAB : A.card ≤ B.card)
    (hE : E.card ≤ C * B.card)
    (hbad : ∀ p ∈ A ×ˢ A, p ∈ E → rowCollisions h B p ≤ D * B.card)
    (hgood : ∀ p ∈ A ×ˢ A, p ∉ E → rowCollisions h B p ≤ B₀) :
    A.card ^ 2 ≤ (C * D + B₀) * ((A ×ˢ B).image (fun z => h z.1 z.2)).card := by
  have htotal : ∑ p ∈ A ×ˢ A, rowCollisions h B p ≤ (C * D + B₀) * B.card ^ 2 := by
    rw [← sum_filter_add_sum_filter_not _ (fun p => p ∈ E)]
    have h₁ : ((A ×ˢ A).filter fun p => p ∈ E).card ≤ C * B.card :=
      (card_le_card (fun _ hp => (mem_filter.mp hp).2)).trans hE
    have h₂ : ((A ×ˢ A).filter fun p => p ∉ E).card ≤ B.card ^ 2 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, sq]
      exact Nat.mul_le_mul hAB hAB
    calc
      _ ≤ (C * B.card) * (D * B.card) + B.card ^ 2 * B₀ := by
        apply Nat.add_le_add
        · refine le_trans (sum_le_card_nsmul _ _ (D * B.card) ?_) ?_
          · intro p hp
            exact hbad p (mem_filter.mp hp).1 (mem_filter.mp hp).2
          · exact Nat.mul_le_mul_right _ h₁
        · refine le_trans (sum_le_card_nsmul _ _ B₀ ?_) ?_
          · intro p hp
            exact hgood p (mem_filter.mp hp).1 (mem_filter.mp hp).2
          · exact Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hB 2)
  calc
    _ = (A.card * B.card) ^ 2 := by ring
    _ ≤ _ := row_collision_energy A B h
    _ ≤ _ := Nat.mul_le_mul_left _ htotal
    _ = _ := by ring

/-- Equal-size specialization of the row count. -/
theorem row_image_bound_equal {A B : Finset ℤ} {h : ℤ → ℤ → K} {E : Finset (ℤ × ℤ)}
    {n C D B₀ : ℕ} (hn : 0 < n) (hA : A.card = n) (hB : B.card = n)
    (hE : E.card ≤ C * n)
    (hbad : ∀ p ∈ A ×ˢ A, p ∈ E → rowCollisions h B p ≤ D * n)
    (hgood : ∀ p ∈ A ×ˢ A, p ∉ E → rowCollisions h B p ≤ B₀) :
    n ^ 2 ≤ (C * D + B₀) * ((A ×ˢ B).image (fun z => h z.1 z.2)).card := by
  subst n
  rw [← hB] at hE hbad
  exact row_image_bound (hB.symm ▸ hn) hB.ge hE hbad hgood

/-- Schwartz–Zippel bounds the exceptional ordered row pairs in an integer grid.
The polynomial cutting them out may have arbitrary complex coefficients. -/
theorem exceptional_card_le {A : Finset ℤ} {E : Finset (ℤ × ℤ)}
    {q : MvPolynomial (Fin 2) ℂ} (hq : q ≠ 0) (hE : E ⊆ A ×ˢ A)
    (hzero : ∀ p ∈ E, MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] q = 0) :
    E.card ≤ q.totalDegree * A.card := by
  classical
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simpa using Finset.card_le_card hE
  let S := A.image (fun a : ℤ => (a : ℂ))
  let Z := (Fintype.piFinset fun _ : Fin 2 => S).filter fun f => MvPolynomial.eval f q = 0
  have hS : S.card = A.card := Finset.card_image_of_injective A (Int.cast_injective (α := ℂ))
  have hEZ : E.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun p => ![(p.1 : ℂ), (p.2 : ℂ)])
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (hE hp)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hzero p hp⟩
      intro i
      fin_cases i
      · exact Finset.mem_image_of_mem (fun a : ℤ => (a : ℂ)) hp₁
      · exact Finset.mem_image_of_mem (fun a : ℤ => (a : ℂ)) hp₂
    · intro p _ r _ h
      exact Prod.ext (Int.cast_injective (α := ℂ) (congrFun h 0))
        (Int.cast_injective (α := ℂ) (congrFun h 1))
  apply hEZ.trans
  have hpos := Finset.card_pos.mpr hA
  have hz := MvPolynomial.schwartz_zippel_totalDegree hq S
  rw [hS, div_le_div_iff₀ (by positivity) (by positivity), sq, ← mul_assoc] at hz
  apply le_of_mul_le_mul_right _ hpos
  exact_mod_cast hz

/-- A single nonzero complex polynomial may encode the exceptional locus by
multiplying its defining tests. Off that locus we require the uniform point bound. -/
theorem row_image_bound_off_hypersurface {A B : Finset ℤ} {h : ℤ → ℤ → K}
    {D B₀ : ℕ} {q : MvPolynomial (Fin 2) ℂ} (hB : 0 < B.card)
    (hAB : A.card ≤ B.card) (hq : q ≠ 0)
    (hbad : ∀ p ∈ A ×ˢ A, rowCollisions h B p ≤ D * B.card)
    (hgood : ∀ p ∈ A ×ˢ A, MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] q ≠ 0 →
      rowCollisions h B p ≤ B₀) :
    A.card ^ 2 ≤ (q.totalDegree * D + B₀) * ((A ×ˢ B).image (fun z => h z.1 z.2)).card := by
  classical
  let E := (A ×ˢ A).filter fun p => MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] q = 0
  have hexc : E.card ≤ q.totalDegree * B.card := by
    refine (exceptional_card_le hq (filter_subset _ _) ?_).trans (Nat.mul_le_mul_left _ hAB)
    intro p hp
    exact (mem_filter.mp hp).2
  refine row_image_bound hB hAB hexc (fun p hp _ => hbad p hp) ?_
  intro p hp hpe
  exact hgood p hp (fun he => hpe (mem_filter.mpr ⟨hp, he⟩))

/-- Convert a slice multiplicity bound into the estimate on one exceptional pair. -/
theorem rowCollisions_le_of_fibers {B : Finset ℤ} {p : ℤ × ℤ}
    {h : ℤ → ℤ → K} {D : ℕ}
    (hfib : ∀ v : K, (B.filter fun z => h p.2 z = v).card ≤ D) :
    rowCollisions h B p ≤ D * B.card := by
  unfold rowCollisions
  rw [card_filter, sum_product, mul_comm D]
  refine le_trans (sum_le_card_nsmul _ _ D ?_) le_rfl
  intro y _
  simpa only [card_filter, eq_comm] using hfib (h p.1 y)

/-- Remove up to `D` rows before applying the estimate. The slice assumption
has the form supplied by `ER.table_slice_bound` for a nonspecial polynomial. -/
theorem row_image_bound_after_deletion {A B : Finset ℤ} {h : ℤ → ℤ → K}
    {D B₀ : ℕ} {q : MvPolynomial (Fin 2) ℂ} (hB : 0 < B.card)
    (hAB : A.card ≤ B.card) (hq : q ≠ 0)
    (hslices : ∃ T : Finset ℤ, T.card ≤ D ∧ ∀ x : ℤ, x ∉ T →
      ∀ (S : Finset ℤ) (v : K), (S.filter fun z => h x z = v).card ≤ D)
    (hgood : ∀ p ∈ A ×ˢ A, MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] q ≠ 0 →
      rowCollisions h B p ≤ B₀) :
    (A.card - D) ^ 2 ≤
      (q.totalDegree * D + B₀) * ((A ×ˢ B).image (fun z => h z.1 z.2)).card := by
  obtain ⟨T, hT, hv⟩ := hslices
  have hsub : A \ T ⊆ A := sdiff_subset
  have hsize : A.card - D ≤ (A \ T).card :=
    (Nat.sub_le_sub_left hT _).trans (le_card_sdiff T A)
  have hbad : ∀ p ∈ (A \ T) ×ˢ (A \ T), rowCollisions h B p ≤ D * B.card := by
    intro p hp
    exact rowCollisions_le_of_fibers (hv p.2 (mem_sdiff.mp (mem_product.mp hp).2).2 B)
  calc
    _ ≤ (A \ T).card ^ 2 := Nat.pow_le_pow_left hsize _
    _ ≤ _ := row_image_bound_off_hypersurface hB ((card_le_card hsub).trans hAB) hq
      hbad (fun p hp => hgood p (product_subset_product hsub hsub hp))
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card
      (image_subset_image (product_subset_product_left hsub)))

section PolynomialRows

variable [CommRing K] [IsDomain K] [CharZero K]

/-- If the second row is a nonconstant polynomial, each value from the first row
has at most its degree many preimages in the second. -/
theorem rowCollisions_le_of_polynomial {B : Finset ℤ} {p : ℤ × ℤ}
    {h : ℤ → ℤ → K} {f : Polynomial K} {D : ℕ}
    (hp : 0 < f.natDegree) (hdeg : f.natDegree ≤ D)
    (hval : ∀ z ∈ B, h p.2 z = f.eval (z : K)) :
    rowCollisions h B p ≤ D * B.card := by
  apply rowCollisions_le_of_fibers
  intro v
  have hne : f - Polynomial.C v ≠ 0 := by
    intro heq
    rw [sub_eq_zero.mp heq, Polynomial.natDegree_C] at hp
    exact lt_irrefl _ hp
  let roots := (f - Polynomial.C v).roots
  refine (card_le_card_of_injOn (t := roots.toFinset) (Int.cast : ℤ → K) ?_
    Int.cast_injective.injOn).trans ?_
  · intro z hz
    obtain ⟨hzB, hzy⟩ := mem_filter.mp hz
    change (z : K) ∈ (f - Polynomial.C v).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, ← hval z hzB]
    exact hzy
  · refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [hdeg])

/-- Combine polynomial slices with a uniform point bound off a hypersurface. -/
theorem row_image_bound_polynomial {A B : Finset ℤ} {h : ℤ → ℤ → K}
    {D B₀ : ℕ} {q : MvPolynomial (Fin 2) ℂ} (hB : 0 < B.card)
    (hAB : A.card ≤ B.card) (hq : q ≠ 0)
    (hrows : ∀ x ∈ A, ∃ f : Polynomial K, 0 < f.natDegree ∧ f.natDegree ≤ D ∧
      ∀ y ∈ B, h x y = f.eval (y : K))
    (hgood : ∀ p ∈ A ×ˢ A, MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] q ≠ 0 →
      rowCollisions h B p ≤ B₀) :
    A.card ^ 2 ≤ (q.totalDegree * D + B₀) * ((A ×ˢ B).image (fun z => h z.1 z.2)).card := by
  refine row_image_bound_off_hypersurface hB hAB hq ?_ hgood
  intro p hp
  obtain ⟨f, hf, hd, he⟩ := hrows p.2 (mem_product.mp hp).2
  exact rowCollisions_le_of_polynomial hf hd he

end PolynomialRows

end ER
