import ER.SeparatedDescent

/-!
# Maximal cyclic extraction

A nonconstant row has a maximal exponent k for a power after subtracting
a constant. Descent constructs the inner factor over the original
coefficient field, apart from a k-th root of a polynomial in the
parameter. When k=1 the extracted presentation is the original row.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x : L}

theorem maximal_row_power {f : L[X]} (hf : f.natDegree ≠ 0) :
    ∃ k : ℕ, ∃ c : K, ∃ H : L[X], 0 < k ∧ (k = 1 → c = 0) ∧
      f - C (algebraMap K L c) = H ^ k ∧
      ∀ (m : ℕ) (b : K) (G : L[X]), f - C (algebraMap K L b) = G ^ m → m ≤ k := by
  classical
  let P : ℕ → Prop := fun n => ∃ b : K, ∃ G : L[X], f - C (algebraMap K L b) = G ^ n
  have h₁ : P 1 := ⟨0,f,by simp⟩
  have hle : 1 ≤ f.natDegree := Nat.pos_of_ne_zero hf
  let k := Nat.findGreatest P f.natDegree
  have hk : 1 ≤ k := Nat.le_findGreatest hle h₁
  have hmax (m : ℕ) (b : K) (G : L[X]) (he : f - C (algebraMap K L b) = G ^ m) : m ≤ k := by
    have hd := congrArg natDegree he
    rw [natDegree_sub_C, natDegree_pow] at hd
    have hg : 0 < G.natDegree := Nat.pos_of_ne_zero (fun h => hf (by rw [hd,h,mul_zero]))
    exact Nat.le_findGreatest ((Nat.le_mul_of_pos_right m hg).trans_eq hd.symm)
      (show P m from ⟨b,G,he⟩)
  by_cases he : k = 1
  · exact ⟨k,0,f,hk,fun _ => rfl,by simp [he],hmax⟩
  obtain ⟨c,H,h⟩ := (show P k from Nat.findGreatest_spec hle h₁)
  exact ⟨k,c,H,hk,fun h' => (he h').elim,h,hmax⟩

/-- A maximal presentation in both the polynomial ring and its generic fiber. -/
structure Extraction (F : Biv K) (x : L) where
  k : ℕ
  c : K
  A : K[X]
  Q : Biv K
  a : L
  H : L[X]
  positive : 0 < k
  normalized : k = 1 → c = 0 ∧ A = 1 ∧ Q = F
  nonzero : A ≠ 0
  scalar_ne : a ≠ 0
  scalar : a ^ k = aeval x A
  factor : F = MvPolynomial.C c + xp A * Q ^ k
  inner : H = C a * specializeY Q x
  outer : specializeY F x - C (algebraMap K L c) = H ^ k
  nonconstant : H.natDegree ≠ 0
  maximal : ∀ (m : ℕ) (b : K) (G : L[X]),
    specializeY F x - C (algebraMap K L b) = G ^ m → m ≤ k

theorem specializeY_xp_base (A : K[X]) (x : L) : specializeY (xp A) x = C (aeval x A) := by
  rw [specializeY, flip_xp, row_yp, map_C]
  rfl

variable [CharZero K]

theorem row_nonconstant (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0) :
    (specializeY F x).natDegree ≠ 0 := by
  rw [specializeY_degree F hx]
  exact (dx_pos (F := flip F) (by
    rw [flip_Xderiv]
    exact fun h => hd (flip_injective (h.trans (map_zero flip).symm)))).ne'

theorem exists_extraction [IsAlgClosed L] (hx : Transcendental K x)
    (hd : pderiv 1 F ≠ 0) : Nonempty (Extraction F x) := by
  have hf := row_nonconstant hx hd
  obtain ⟨k,c,H,hk,hc,he,hm⟩ := maximal_row_power (K := K) hf
  by_cases h₁ : k = 1
  · subst k
    exact ⟨⟨1,0,1,F,1,specializeY F x,hk,fun _ => ⟨rfl,rfl,rfl⟩,
      one_ne_zero,one_ne_zero,by simp,by simp,by simp,by simp,hf,hm⟩⟩
  obtain ⟨A,Q,hQ⟩ := descend_power hx he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x A) hk
  let H' := C a * specializeY Q x
  have houter : specializeY F x - C (algebraMap K L c) = H' ^ k := by
    have hv : F - MvPolynomial.C c = xp A * Q ^ k := by rw [hQ, add_sub_cancel_left]
    rw [← specializeY_C, ← specializeY_sub, hv, specializeY_mul, specializeY_xp_base,
      specializeY_pow, ← ha, map_pow, ← mul_pow]
  have hn : H'.natDegree ≠ 0 := by
    intro h
    have hh := congrArg natDegree houter
    rw [natDegree_sub_C, natDegree_pow, h, mul_zero] at hh
    exact hf hh
  have ha0 : a ≠ 0 := by
    intro h
    exact hn (by simp [H',h])
  have hA : A ≠ 0 := by
    intro h
    exact pow_ne_zero k ha0 (by rw [ha,h,map_zero])
  exact ⟨⟨k,c,A,Q,a,H',hk,fun h => (h₁ h).elim,hA,ha0,ha,hQ,rfl,houter,hn,hm⟩⟩

end ER.Separated
