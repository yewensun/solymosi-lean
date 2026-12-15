import Solymosi.Statement

/-!
# Descent of the two exceptional forms

Work over any characteristic-zero field with a fixed embedding in ℂ. We
differentiate polynomial slices at points over the base field. Two evaluations
of the ratio of partial derivatives recover the shifts in the product case.
A linear retraction on coefficients descends the outer polynomial.
-/

namespace Solymosi
open Polynomial

variable {K : Type*} [Field K]

/-- The two exceptional forms with all parameters and coefficients in K. -/
def ExceptionalOver (F : MvPolynomial (Fin 2) K) : Prop :=
  (∃ (P : Polynomial K) (a b : K), ∀ x y : K,
    MvPolynomial.eval ![x,y] F = P.eval (a * x + b * y)) ∨
  (∃ (P : Polynomial K) (a b : K) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : K,
    MvPolynomial.eval ![x,y] F = P.eval ((x + a)^r * (y + b)^s))

namespace Descent

variable [Algebra K ℂ]
local notation "ι" => algebraMap K ℂ

/-- Evaluation on a base-field pair commutes with extending coefficients. -/
theorem map_value (F : MvPolynomial (Fin 2) K) (x y : K) :
    MvPolynomial.eval ![ι x,ι y] (MvPolynomial.map ι F) =
    ι (MvPolynomial.eval ![x,y] F) := by
  have h : (ι ∘ ![x,y]) = ![ι x,ι y] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.map_eval, h]

private theorem project (p : ℂ →ₗ[K] K) (P : Polynomial ℂ) :
    ∃ Q : Polynomial K, ∀ x : K, Q.eval x = p (P.eval (ι x)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun x => by rw [eval_add, eval_add, map_add, hp', hq']⟩
  | monomial n a =>
    refine ⟨monomial n (p a), fun x => ?_⟩
    rw [eval_monomial, eval_monomial, mul_comm a, ← map_pow, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]

private theorem outer {f g : K → K → K} {P : Polynomial ℂ}
    (h : ∀ x y, ι (f x y) = P.eval (ι (g x y))) :
    ∃ Q : Polynomial K, ∀ x y, f x y = Q.eval (g x y) := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  obtain ⟨Q,hQ⟩ := project p P
  refine ⟨Q, fun x y => ?_⟩
  rw [hQ, ← h, ← Algebra.linearMap_apply, ← LinearMap.comp_apply, hp]
  rfl

private noncomputable def row (F : MvPolynomial (Fin 2) K) (y : K) : Polynomial K :=
  MvPolynomial.aeval ![X, C y] F

private noncomputable def col (F : MvPolynomial (Fin 2) K) (x : K) : Polynomial K :=
  MvPolynomial.aeval ![C x, X] F

omit [Algebra K ℂ] in
private theorem row_eval (F : MvPolynomial (Fin 2) K) (x y : K) :
    (row F y).eval x = MvPolynomial.eval ![x,y] F := by
  unfold row
  induction F using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

omit [Algebra K ℂ] in
private theorem col_eval (F : MvPolynomial (Fin 2) K) (x y : K) :
    (col F x).eval y = MvPolynomial.eval ![x,y] F := by
  unfold col
  induction F using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

variable [CharZero K]

omit [Algebra K ℂ] in
private theorem two_points (F : MvPolynomial (Fin 2) K)
    (hn : ¬ ExceptionalOver F) :
    ∃ y x x' : K, x ≠ x' ∧ (derivative (row F y)).eval x ≠ 0 ∧
      (derivative (row F y)).eval x' ≠ 0 := by
  have h : ∃ y : K, derivative (row F y) ≠ 0 := by
    by_contra! h
    apply hn
    left
    refine ⟨col F 0, 0, 1, fun x y => ?_⟩
    rw [zero_mul, one_mul, zero_add, col_eval, ← row_eval, ← row_eval,
      eq_C_of_derivative_eq_zero (h y), eval_C, eval_C]
  obtain ⟨y,hy⟩ := h
  obtain ⟨x,hx,x',hx',hne⟩ := (Set.infinite_univ.sdiff
    (finite_setOfPred_isRoot hy)).nontrivial
  exact ⟨y,x,x',hne,hx.2,hx'.2⟩

private theorem diff {P : Polynomial K} {Q : Polynomial ℂ}
    (h : ∀ x : K, ι (P.eval x) = Q.eval (ι x)) (x : K) :
    ι ((derivative P).eval x) = (derivative Q).eval (ι x) := by
  have hm : P.map ι = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap K ℂ).injective).mono ?_
    rintro _ ⟨y,rfl⟩
    exact (eval_map_apply ι y).trans (h y)
  rw [← hm, derivative_map, eval_map_apply]

private theorem linear {F : MvPolynomial (Fin 2) K}
    {P : Polynomial ℂ} {a b : ℂ}
    (h : ∀ x y : K, ι (MvPolynomial.eval ![x,y] F) =
       P.eval (a * ι x + b * ι y)) : ExceptionalOver F := by
  by_contra hn
  obtain ⟨y,x,_,_,hx,_⟩ := two_points F hn
  have h₁ : ι ((derivative (row F y)).eval x) =
      a * (derivative P).eval (a * ι x + b * ι y) := by
    rw [diff (Q := P.comp (C a * X + C (b * ι y))) (fun t => by
      rw [row_eval, h, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]) x]
    simp [derivative_comp]
  have h₂ : ι ((derivative (col F x)).eval y) =
      b * (derivative P).eval (a * ι x + b * ι y) := by
    rw [diff (Q := P.comp (C (a * ι x) + C b * X)) (fun t => by
      rw [col_eval, h, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]) y]
    simp [derivative_comp]
  let c := (derivative (col F x)).eval y / (derivative (row F y)).eval x
  have hc : a * ι c = b := by
    unfold c
    rw [map_div₀, ← mul_div_assoc, div_eq_iff ((map_ne_zero ι).mpr hx), h₁, h₂]
    ring
  obtain ⟨R,hR⟩ := outer (f := fun u v => MvPolynomial.eval ![u,v] F)
    (g := fun u v => 1 * u + c * v) (P := P.comp (C a * X)) (fun u v => by
      rw [h, eval_comp, eval_mul, eval_C, eval_X, one_mul, map_add, map_mul, mul_add,
        ← mul_assoc a (ι c), hc])
  exact hn (.inl ⟨R,1,c,hR⟩)

/-- Two samples of the same affine function recover its slope and intercept. -/
private theorem shifts {y x x' : K} {a b : ℂ} (hxx : x ≠ x')
    (h : ∃ z : K, ι x + a = ι z * (ι y + b))
    (h' : ∃ z : K, ι x' + a = ι z * (ι y + b)) :
    ∃ a' b' : K, ι a' = a ∧ ι b' = b := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨z',hz'⟩ := h'
  have hn : z ≠ z' := by
    rintro rfl
    exact hxx ((algebraMap K ℂ).injective (add_right_cancel (hz.trans hz'.symm)))
  let c := (x - x') / (z - z')
  have hc : ι c = ι y + b := by
    unfold c
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).mpr (sub_ne_zero.mpr hn)), map_sub, map_sub]
    linear_combination hz - hz'
  refine ⟨z * c - x, c - y, ?_, ?_⟩
  · rw [map_sub, map_mul, hc, ← hz]
    ring
  · rw [map_sub, hc]
    ring

private theorem ratio {F : MvPolynomial (Fin 2) K} {P : Polynomial ℂ}
    {a b : ℂ} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ x y : K, ι (MvPolynomial.eval ![x,y] F) =
       P.eval ((ι x + a)^r * (ι y + b)^s)) (x y : K)
    (hx : (derivative (row F y)).eval x ≠ 0) :
    ∃ z : K, ι x + a = ι z * (ι y + b) := by
  have h₁ : ι ((derivative (row F y)).eval x) =
      (r : ℂ) * (ι x + a)^(r-1) * (ι y + b)^s *
        (derivative P).eval ((ι x + a)^r * (ι y + b)^s) := by
    rw [diff (Q := P.comp ((X + C a)^r * C ((ι y + b)^s))) (fun t => by
      rw [row_eval, h, eval_comp, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_C]) x]
    simp [derivative_comp, derivative_pow]
  have h₂ : ι ((derivative (col F x)).eval y) =
      (ι x + a)^r * ((s : ℂ) * (ι y + b)^(s-1)) *
        (derivative P).eval ((ι x + a)^r * (ι y + b)^s) := by
    rw [diff (Q := P.comp (C ((ι x + a)^r) * (X + C b)^s)) (fun t => by
      rw [col_eval, h, eval_comp, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_C]) y]
    simp [derivative_comp, derivative_pow]
  refine ⟨((r : K) * (derivative (col F x)).eval y) /
    ((s : K) * (derivative (row F y)).eval x), ?_⟩
  have hden := (map_ne_zero ι).mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') hx)
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hden, map_mul, map_mul, h₁, h₂,
    map_natCast, map_natCast]
  have ex : (ι x + a)^(r-1) * (ι x + a) = (ι x + a)^r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have ey : (ι y + b)^(s-1) * (ι y + b) = (ι y + b)^s := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [← ex, ← ey]
  ring

private theorem shifted {F : MvPolynomial (Fin 2) K} {P : Polynomial ℂ}
    {a b : ℂ} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ x y : K, ι (MvPolynomial.eval ![x,y] F) =
       P.eval ((ι x + a)^r * (ι y + b)^s)) : ExceptionalOver F := by
  by_contra hn
  obtain ⟨y,x,x',hne,hx,hx'⟩ := two_points F hn
  obtain ⟨a',b',ha,hb⟩ := shifts hne (ratio hr hs h x y hx) (ratio hr hs h x' y hx')
  obtain ⟨R,hR⟩ := outer (f := fun u v => MvPolynomial.eval ![u,v] F)
    (g := fun u v => (u + a')^r * (v + b')^s) (P := P) (fun u v => by
      rw [h, map_mul, map_pow, map_pow, map_add, map_add, ha, hb])
  exact hn (.inr ⟨R,a',b',r,s,hr,hs,hR⟩)

theorem descend {F : MvPolynomial (Fin 2) K}
    (h : Exceptional (MvPolynomial.map ι F)) : ExceptionalOver F := by
  rcases h with ⟨P,a,b,h⟩ | ⟨P,a,b,r,s,hr,hs,h⟩
  · exact linear (P := P) (a := a) (b := b) fun x y => (map_value F x y).symm.trans (h _ _)
  · exact shifted (P := P) (a := a) (b := b) hr hs fun x y =>
      (map_value F x y).symm.trans (h _ _)

private theorem dense {F : MvPolynomial (Fin 2) K}
    {P : Polynomial ℂ} {G : MvPolynomial (Fin 2) ℂ}
    (h : ∀ x y : K, ι (MvPolynomial.eval ![x,y] F) =
      P.eval (MvPolynomial.eval ![ι x,ι y] G)) :
    ∀ x y : ℂ, MvPolynomial.eval ![x,y] (MvPolynomial.map ι F) =
      P.eval (MvPolynomial.eval ![x,y] G) := by
  have hh (v : Fin 2 → ℂ) :
      MvPolynomial.eval v (aeval G P) = P.eval (MvPolynomial.eval v G) := by
    clear h
    induction P using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | monomial n a _ => simp
  have he : MvPolynomial.map ι F = aeval G P := by
    apply MvPolynomial.funext_set (fun _ => Set.range ι)
      (fun _ => Set.infinite_range_of_injective (algebraMap K ℂ).injective)
    intro v hv
    obtain ⟨x,hx⟩ := hv 0 (Set.mem_univ _)
    obtain ⟨y,hy⟩ := hv 1 (Set.mem_univ _)
    have hev : v = ![ι x,ι y] := by
      funext i
      fin_cases i
      · exact hx.symm
      · exact hy.symm
    rw [hev, hh, map_value, h]
  intro x y
  rw [he, hh]

theorem extend {F : MvPolynomial (Fin 2) K}
    (h : ExceptionalOver F) : Exceptional (MvPolynomial.map ι F) := by
  rcases h with ⟨P,a,b,h⟩ | ⟨P,a,b,r,s,hr,hs,h⟩
  · let G : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (ι a) * MvPolynomial.X 0 + MvPolynomial.C (ι b) * MvPolynomial.X 1
    have hg (x y : ℂ) : MvPolynomial.eval ![x,y] G = ι a * x + ι b * y := by
      simp [G]
    refine .inl ⟨P.map ι,ι a,ι b,fun x y => ?_⟩
    rw [← hg]
    apply dense
    intro u v
    rw [h, hg, ← map_mul, ← map_mul, ← map_add, eval_map_apply]
  · let G : MvPolynomial (Fin 2) ℂ :=
      (MvPolynomial.X 0 + MvPolynomial.C (ι a))^r *
      (MvPolynomial.X 1 + MvPolynomial.C (ι b))^s
    have hg (x y : ℂ) : MvPolynomial.eval ![x,y] G = (x + ι a)^r * (y + ι b)^s := by
      simp [G]
    refine .inr ⟨P.map ι,ι a,ι b,r,s,hr,hs,fun x y => ?_⟩
    rw [← hg]
    apply dense
    intro u v
    rw [h, hg, ← map_add, ← map_add, ← map_pow, ← map_pow, ← map_mul, eval_map_apply]

end Descent

/-- Both exceptional representations may equivalently be tested over K.
The field need not be finite over ℚ. -/
theorem exceptional_map_iff [CharZero K] [Algebra K ℂ] (F : MvPolynomial (Fin 2) K) :
    Exceptional (MvPolynomial.map (algebraMap K ℂ) F) ↔ ExceptionalOver F :=
  ⟨Descent.descend, Descent.extend⟩

end Solymosi
