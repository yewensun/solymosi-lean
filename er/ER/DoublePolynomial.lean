import ER.DoubleModel
import ER.GenericPolynomial

/-!
# Nonspeciality of the two-root polynomial

Every nonzero scale t gives a column with roots c t and f t, but with
nonzero value at zero. In either special form, the two corresponding
values of the inner expression would lie in a finite set. A pair of
values attained at infinitely many scales forces a polynomial identity
between the two rescaled first-coordinate polynomials. This also covers
the case in which the column at zero is nonconstant.
-/

namespace ER.TwoRoot

variable {k : Type} [Field k] {a b d m n : ℕ} {c f : k}

section Pairs

open Polynomial

private theorem fixed_roots [Infinite k] {P : Polynomial k} (hP : P ≠ 0)
    (R : k → k → k → Prop)
    (h : ∀ t : k, t ≠ 0 → ∃ p q : k, P.eval p = 0 ∧ P.eval q = 0 ∧ R t p q) :
    ∃ T : Set k, T.Infinite ∧ ∃ p q : k, ∀ t ∈ T, R t p q := by
  classical
  let G : Set k := Set.univ \ {0}
  let : Infinite G := Set.infinite_coe_iff.mpr (Set.infinite_univ.sdiff (Set.finite_singleton 0))
  have hw (t : G) := h t.val t.property.2
  choose p q hp hq hr using hw
  let A := P.roots.toFinset
  let roots (t : G) : A × A :=
    (⟨p t, Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hp t))⟩,
     ⟨q t, Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hq t))⟩)
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber roots
  refine ⟨Subtype.val '' (roots ⁻¹' {v}),
    Set.Infinite.image Subtype.val_injective.injOn (Set.infinite_coe_iff.mp hv),
    v.1.val, v.2.val, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change roots t = v at ht
  rw [← ht]
  exact hr t

private theorem extend_linear (U : Polynomial k) (c f l r s : k)
    {T : Set k} (hT : T.Infinite)
    (h : ∀ t ∈ T, l * U.eval (c * t) - r * U.eval (f * t) = s) :
    ∀ t : k, l * U.eval (c * t) - r * U.eval (f * t) = s := by
  have he : C l * U.comp (C c * X) - C r * U.comp (C f * X) = C s := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hT.mono fun t ht => ?_
    simp only [Set.mem_ofPred_eq, eval_sub, eval_mul, eval_C, eval_comp, eval_X]
    exact h t ht
  intro t
  simpa using congrArg (Polynomial.eval t) he

/-- If an additive representation exists, the two first-coordinate
expressions differ by a constant. At zero the constant must vanish. -/
private theorem additive_symmetry [Infinite k] (P U V : Polynomial k)
    (c f : k) (hP : P ≠ 0)
    (h : ∀ t : k, t ≠ 0 → ∃ y : k,
      P.eval (U.eval (c * t) + V.eval y) = 0 ∧
      P.eval (U.eval (f * t) + V.eval y) = 0) :
    ∀ t : k, U.eval (c * t) = U.eval (f * t) := by
  obtain ⟨T,hT,p,q,hpq⟩ := fixed_roots hP
    (fun t p q => U.eval (c * t) - U.eval (f * t) = p - q) (by
      intro t ht
      obtain ⟨y,hc,hf⟩ := h t ht
      exact ⟨_, _, hc, hf, by ring⟩)
  have he := extend_linear U c f 1 1 (p - q) hT (by simpa only [one_mul])
  have he₀ : 0 = p - q := by simpa using he 0
  intro t
  exact sub_eq_zero.mp (by simpa only [one_mul] using (he t).trans he₀.symm)

/-- In a multiplicative representation the ratio is constant. The
nonvanishing of U at zero makes that ratio one. -/
private theorem multiplicative_symmetry [Infinite k] (P U V : Polynomial k)
    (c f : k) (hP : P ≠ 0) (hu : U.eval 0 ≠ 0)
    (h : ∀ t : k, t ≠ 0 → ∃ y : k,
      P.eval (U.eval (c * t) * V.eval y) = 0 ∧
      P.eval (U.eval (f * t) * V.eval y) = 0 ∧ V.eval y ≠ 0) :
    ∀ t : k, U.eval (c * t) = U.eval (f * t) := by
  obtain ⟨T,hT,p,q,hpq⟩ := fixed_roots hP
    (fun t p q => q * U.eval (c * t) - p * U.eval (f * t) = 0 ∧
      (p = 0 → U.eval (c * t) = 0)) (by
      intro t ht
      obtain ⟨y,hc,hf,hv⟩ := h t ht
      exact ⟨_, _, hc, hf, by ring, fun hz => (mul_eq_zero.mp hz).resolve_right hv⟩)
  have he := extend_linear U c f q p 0 hT (fun t ht => (hpq t ht).1)
  have he₀ : q = p := mul_right_cancel₀ hu (sub_eq_zero.mp (by simpa only [mul_zero] using he 0))
  have hp : p ≠ 0 := by
    intro hp
    have hzero := extend_linear U c f 1 0 0 hT (fun t ht => by
      rw [one_mul, zero_mul, sub_zero]
      exact (hpq t ht).2 hp)
    exact hu (by simpa using hzero 0)
  intro t
  exact mul_left_cancel₀ hp (by simpa only [he₀] using sub_eq_zero.mp (he t))

end Pairs

open MvPolynomial

theorem Data.origin (h : Data a b d m n c f) :
    eval ![0,0] (initial a b d m n c f) = 0 := by
  rw [eval_initial]
  by_cases ha : a = 0
  · have hd : d ≠ 0 := fun hd => by simpa [ha, hd] using h.hD
    simp [zero_pow hd, zero_pow h.hm.ne']
  · simp [zero_pow ha]

theorem Data.vertical (h : Data a b d m n c f) {y : k} (hy : y ≠ 0) :
    eval ![0,y] (initial a b d m n c f) ≠ 0 := by
  rw [eval_initial, zero_mul, zero_sub, zero_sub]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hy)
    (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero h.hc (pow_ne_zero _ hy)))))
    (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero h.hf (pow_ne_zero _ hy))))

private theorem scale_column [IsAlgClosed k] (hbd : b ≠ d) (t : k) (ht : t ≠ 0) :
    ∃ y : k, y ≠ 0 ∧ t * y ^ b = y ^ d := by
  rcases lt_or_gt_of_ne hbd with h | h
  · obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.sub_pos_of_lt h)
    refine ⟨y, fun hz => ht ?_, ?_⟩
    · rw [← hy, hz, zero_pow (Nat.sub_pos_of_lt h).ne']
    · rw [← hy, ← pow_add, Nat.sub_add_cancel h.le]
  · obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq t⁻¹ (Nat.sub_pos_of_lt h)
    refine ⟨y, fun hz => (inv_ne_zero ht) ?_, ?_⟩
    · rw [← hy, hz, zero_pow (Nat.sub_pos_of_lt h).ne']
    · have hb : y ^ b = y ^ (b - d) * y ^ d := by rw [← pow_add, Nat.sub_add_cancel h.le]
      rw [hb, hy, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

theorem Data.paired [IsAlgClosed k] (h : Data a b d m n c f) (t : k) (ht : t ≠ 0) :
    ∃ y : k, eval ![c * t,y] (initial a b d m n c f) = 0 ∧
      eval ![f * t,y] (initial a b d m n c f) = 0 ∧
      eval ![0,y] (initial a b d m n c f) ≠ 0 := by
  obtain ⟨y,hy,he⟩ := scale_column h.hbd t ht
  refine ⟨y, ?_, ?_, h.vertical hy⟩
  · rw [eval_initial, mul_assoc c, he, sub_self, zero_pow h.hm.ne', mul_zero, zero_mul]
  · rw [eval_initial, mul_assoc f, he, sub_self, zero_pow h.hn.ne', mul_zero]

theorem Data.asymmetry [CharZero k] (h : Data a b d m n c f) :
    eval ![c * (f / c),1] (initial a b d m n c f) ≠
      eval ![f * (f / c),1] (initial a b d m n c f) := by
  have h₁ : f * (f / c) ≠ f := by
    intro he
    have he' : f / c = 1 := mul_left_cancel₀ h.hf (he.trans (mul_one _).symm)
    exact h.hcf ((div_eq_iff h.hc).mp he' |>.trans (one_mul c)).symm
  have h₂ : f * (f / c) ≠ c := by
    intro he
    rw [← mul_div_assoc, div_eq_iff h.hc, ← sq, ← sq] at he
    have hf : f = -c := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h.hcf.symm
    have hrel := h.hrel
    rw [hf, mul_neg, add_comm, ← sub_eq_add_neg, ← sub_mul] at hrel
    have hmn := sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right h.hc)
    exact h.hmn (by exact_mod_cast hmn.symm)
  rw [eval_initial, eval_initial, mul_div_cancel₀ _ h.hc]
  simp only [one_pow, one_mul, mul_one, sub_self, zero_pow h.hn.ne', mul_zero]
  exact Ne.symm (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h₂))
    (pow_ne_zero _ (sub_ne_zero.mpr h₁)))

/-- Both special forms would make the first-coordinate polynomial invariant
under the ratio of the two roots. The weighted relation forbids this symmetry. -/
theorem initial_nonspecial [CharZero k] [IsAlgClosed k] (h : Data a b d m n c f) :
    ¬ SpecialOver (initial a b d m n c f) := by
  rintro (⟨P,U,V,H⟩ | ⟨P,U,V,H⟩)
  · have hP : P ≠ 0 := fun hp => h.vertical one_ne_zero (by rw [H, hp, Polynomial.eval_zero])
    have hs := additive_symmetry P U V c f hP (by
      intro t ht
      obtain ⟨y,h₁,h₂,_⟩ := h.paired t ht
      rw [H] at h₁ h₂
      exact ⟨y,h₁,h₂⟩)
    exact h.asymmetry (by rw [H,H,hs])
  · have hP : P ≠ 0 := fun hp => h.vertical one_ne_zero (by rw [H, hp, Polynomial.eval_zero])
    have hu : U.eval 0 ≠ 0 := by
      intro hz
      have ho := h.origin
      rw [H, hz, zero_mul] at ho
      exact h.vertical one_ne_zero (by rw [H,hz,zero_mul,ho])
    have hs := multiplicative_symmetry P U V c f hP hu (by
      intro t ht
      obtain ⟨y,h₁,h₂,h₀⟩ := h.paired t ht
      rw [H] at h₁ h₂ h₀
      refine ⟨y,h₁,h₂,?_⟩
      intro hy
      rw [hy,mul_zero] at h₁ h₀
      exact h₀ h₁)
    exact h.asymmetry (by rw [H,H,hs])

theorem Data.degree [CharZero k] [IsAlgClosed k] (h : Data a b d m n c f) (i : Fin 2) :
    (initial a b d m n c f).degreeOf i ≠ 0 :=
  not_special_degreeOf_ne_zero (initial_nonspecial h) i

end ER.TwoRoot
