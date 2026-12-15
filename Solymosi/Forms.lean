import Solymosi.Descent

/-!
# Descent for each exceptional family

A product of positive shifted powers vanishes along a horizontal and
a vertical line. At least one of these lines realizes all values of
any given linear form. Thus only constants belong to both families.
-/

namespace Solymosi

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
local notation "ι" => algebraMap K ℂ

namespace Forms

private def Linear (F : MvPolynomial (Fin 2) K) : Prop :=
  ∃ (P : Polynomial K) (a b : K), ∀ x y : K,
    MvPolynomial.eval ![x,y] F = P.eval (a * x + b * y)

private def Shifted (F : MvPolynomial (Fin 2) K) : Prop :=
  ∃ (P : Polynomial K) (a b : K) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : K,
    MvPolynomial.eval ![x,y] F = P.eval ((x + a)^r * (y + b)^s)

omit [CharZero K] in
private theorem both {F : MvPolynomial (Fin 2) K}
    (hl : Linear (MvPolynomial.map ι F)) (hs : Shifted (MvPolynomial.map ι F)) :
    ∃ c : K, ∀ x y : K, MvPolynomial.eval ![x,y] F = c := by
  obtain ⟨P,a,b,hP⟩ := hl
  obtain ⟨Q,u,v,r,s,hr,hs,hQ⟩ := hs
  have h (x y : ℂ) : MvPolynomial.eval ![x,y] (MvPolynomial.map ι F) = Q.eval 0 := by
    by_cases ha : a = 0
    · rw [hP, show a * x + b * y = a * (-u) + b * y by simp [ha], ← hP, hQ]
      simp [zero_pow hr.ne']
    · have e : a * x + b * y = a * ((a * x + b * y + b * v) / a) + b * (-v) := by
        rw [mul_div_cancel₀ _ ha]
        ring
      rw [hP, e, ← hP, hQ]
      simp [zero_pow hs.ne']
  refine ⟨MvPolynomial.eval ![0,0] F, fun x y => (algebraMap K ℂ).injective ?_⟩
  rw [← Descent.map_value, ← Descent.map_value, h, h]

private theorem extend {F : MvPolynomial (Fin 2) K} (P : Polynomial ℂ)
    (G : MvPolynomial (Fin 2) ℂ)
    (h : ∀ x y : K, ι (MvPolynomial.eval ![x,y] F) =
      P.eval (MvPolynomial.eval ![ι x,ι y] G)) (x y : ℂ) :
    MvPolynomial.eval ![x,y] (MvPolynomial.map ι F) =
      P.eval (MvPolynomial.eval ![x,y] G) := by
  have he (v : Fin 2 → ℂ) :
      MvPolynomial.eval v (Polynomial.aeval G P) = P.eval (MvPolynomial.eval v G) :=
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval v) G P).symm
  have hF : MvPolynomial.map ι F = Polynomial.aeval G P := by
    apply MvPolynomial.funext_set (fun _ => Set.range ι)
      (fun _ => Set.infinite_range_of_injective (algebraMap K ℂ).injective)
    intro v hv
    obtain ⟨a,ha⟩ := hv 0 (Set.mem_univ _)
    obtain ⟨b,hb⟩ := hv 1 (Set.mem_univ _)
    have e : v = ![ι a,ι b] := by
      funext i
      fin_cases i
      · exact ha.symm
      · exact hb.symm
    rw [e, he, Descent.map_value, h]
  rw [hF, he]

private theorem extend_linear {F : MvPolynomial (Fin 2) K} (h : Linear F) :
    Linear (MvPolynomial.map ι F) := by
  obtain ⟨P,a,b,h⟩ := h
  let G : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (ι a) * MvPolynomial.X 0 + MvPolynomial.C (ι b) * MvPolynomial.X 1
  have hg (x y : ℂ) : MvPolynomial.eval ![x,y] G = ι a * x + ι b * y := by simp [G]
  refine ⟨P.map ι,ι a,ι b,fun x y => ?_⟩
  rw [← hg]
  apply extend
  intro u v
  rw [h, hg, ← map_mul, ← map_mul, ← map_add, Polynomial.eval_map_apply]

private theorem extend_shifted {F : MvPolynomial (Fin 2) K} (h : Shifted F) :
    Shifted (MvPolynomial.map ι F) := by
  obtain ⟨P,a,b,r,s,hr,hs,h⟩ := h
  let G : MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.X 0 + MvPolynomial.C (ι a))^r *
    (MvPolynomial.X 1 + MvPolynomial.C (ι b))^s
  have hg (x y : ℂ) : MvPolynomial.eval ![x,y] G = (x + ι a)^r * (y + ι b)^s := by
    simp [G]
  refine ⟨P.map ι,ι a,ι b,r,s,hr,hs,fun x y => ?_⟩
  rw [← hg]
  apply extend
  intro u v
  rw [h, hg, ← map_add, ← map_add, ← map_pow, ← map_pow, ← map_mul, Polynomial.eval_map_apply]

end Forms

/-- Descent for polynomials in a linear form, including the univariate cases. -/
theorem linear_map_iff (F : MvPolynomial (Fin 2) K) :
    (∃ (P : Polynomial ℂ) (a b : ℂ), ∀ x y : ℂ,
      MvPolynomial.eval ![x,y] (MvPolynomial.map ι F) = P.eval (a * x + b * y)) ↔
    (∃ (P : Polynomial K) (a b : K), ∀ x y : K,
      MvPolynomial.eval ![x,y] F = P.eval (a * x + b * y)) := by
  refine ⟨fun h => ?_, Forms.extend_linear⟩
  rcases (exceptional_map_iff F).mp (.inl h) with h' | h'
  · exact h'
  · obtain ⟨c,hc⟩ := Forms.both h (Forms.extend_shifted h')
    exact ⟨Polynomial.C c,0,0,fun x y => by rw [hc, Polynomial.eval_C]⟩

/-- Descent for polynomials in a product of positive shifted powers. -/
theorem shifted_map_iff (F : MvPolynomial (Fin 2) K) :
    (∃ (P : Polynomial ℂ) (a b : ℂ) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : ℂ,
      MvPolynomial.eval ![x,y] (MvPolynomial.map ι F) = P.eval ((x + a)^r * (y + b)^s)) ↔
    (∃ (P : Polynomial K) (a b : K) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : K,
      MvPolynomial.eval ![x,y] F = P.eval ((x + a)^r * (y + b)^s)) := by
  refine ⟨fun h => ?_, Forms.extend_shifted⟩
  rcases (exceptional_map_iff F).mp (.inr h) with h' | h'
  · obtain ⟨c,hc⟩ := Forms.both (Forms.extend_linear h') h
    exact ⟨Polynomial.C c,0,0,1,1,by decide,by decide,fun x y => by rw [hc, Polynomial.eval_C]⟩
  · exact h'

end Solymosi
