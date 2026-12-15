import ER.SeparatedCritical
import ER.SeparatedConstant

/-!
# When all critical points with moving values are fixed

The factor criterion is equivalent to the geometric criterion at any
transcendental x over an algebraically closed constant field. In particular,
a critical point whose value moves but which itself is fixed is *not*
counted as a moving mixed curve. No simplicity hypothesis occurs here.
-/

namespace ER.Separated

open MvPolynomial (pderiv)
open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F P : Biv K} {x y : L}

theorem irreducible_vanishing (hf : F ≠ 0) (hz : MvPolynomial.aeval ![x,y] F = 0) :
    ∃ P : Biv K, Irreducible P ∧ P ∣ F ∧ MvPolynomial.aeval ![x,y] P = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ f hu => exact ((hu.map (MvPolynomial.aeval ![x,y])).ne_zero hz).elim
  | h₃ f p hn hp ih =>
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right _ _, h⟩
    · obtain ⟨P,hp',hd,hP⟩ := ih hn h
      exact ⟨P,hp',dvd_mul_of_dvd_right hd _,hP⟩

theorem algebraic_iff_constant [IsAlgClosed K] {v : L} :
    IsAlgebraic K v ↔ v ∈ Set.range (algebraMap K L) := by
  rw [← mem_algebraicClosure_iff, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K L),
    IntermediateField.mem_bot]

variable [CharZero K]

theorem y_partial_ne (hx : Transcendental K x) (hp : P ≠ 0)
    (hz : MvPolynomial.aeval ![x,y] P = 0) : pderiv 1 P ≠ 0 := by
  intro h
  refine hp (zeroPureY hx hz ?_)
  rw [dx, ← derivative_eq_zero, ← row_dx, flip_Xderiv, h, map_zero, map_zero]

theorem mixed_at_transcendentals (hx : Transcendental K x) (hy : Transcendental K y)
    (hp : P ≠ 0) (hz : MvPolynomial.aeval ![x,y] P = 0) : Mixed P := by
  have hz' : MvPolynomial.aeval ![y,x] (flip P) = 0 := by rw [aeval_flip_ext, hz]
  have hp' : flip P ≠ 0 := fun h => hp (flip_injective (h.trans (map_zero flip).symm))
  refine ⟨?_, y_partial_ne hx hp hz⟩
  intro h
  exact y_partial_ne hy hp' hz' (by rw [flip_Yderiv, h, map_zero])

/-- If the point and value are both nonconstant, an exclusive critical
factor passes through the point, including when the root is multiple. -/
theorem factor_of_critical (hd : pderiv 1 F ≠ 0) (hx : Transcendental K x)
    (hy : Transcendental K y) (hz : MvPolynomial.aeval ![x,y] (pderiv 1 F) = 0)
    (hv : Transcendental K (MvPolynomial.aeval ![x,y] F)) :
    ∃ P : Biv K, Irreducible P ∧ Mixed P ∧ P ∣ pderiv 1 F ∧ ¬ P ∣ pderiv 0 F ∧
      MvPolynomial.aeval ![x,y] P = 0 := by
  obtain ⟨P,hp,hdiv,hP⟩ := irreducible_vanishing hd hz
  refine ⟨P,hp,mixed_at_transcendentals hx hy hp.ne_zero hP,hdiv,?_,hP⟩
  intro he
  exact hv (algebraic_of_partials F x y ((generic_point hx hp hP _).mpr he) hz)

theorem movingFactor_iff [IsAlgClosed L] (hd : pderiv 1 F ≠ 0)
    (hx : Transcendental K x) :
    MovingFactor F ↔ ∃ y : L, Transcendental K y ∧
      (derivative (specializeY F x)).IsRoot y ∧
      Transcendental K ((specializeY F x).eval y) := by
  simp only [derivative_specializeY, Polynomial.IsRoot, eval_specializeY]
  constructor
  · intro h
    obtain ⟨y,hy,hz,_,hv⟩ := h.exists_critical hx
    exact ⟨y,hy,hz,hv⟩
  · rintro ⟨y,hy,hz,hv⟩
    obtain ⟨P,hp,hm,he,hne,_⟩ := factor_of_critical hd hx hy hz hv
    exact ⟨P,hp,hm,he,hne⟩

/-- The fixed-point alternative used for the row collision curve, stated
directly in terms of the derivative and values of the univariate row. -/
theorem no_moving_iff_fixed [IsAlgClosed K] [IsAlgClosed L]
    (hd : pderiv 1 F ≠ 0) (hx : Transcendental K x) :
    ¬ MovingFactor F ↔ ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      (specializeY F x).eval y ∉ Set.range (algebraMap K L) →
      y ∈ Set.range (algebraMap K L) := by
  rw [movingFactor_iff hd hx]
  simp only [Transcendental, algebraic_iff_constant]
  constructor
  · intro h y hz hv
    by_contra hy
    exact h ⟨y,hy,hz,hv⟩
  · rintro h ⟨y,hy,hz,hv⟩
    exact hy (h y hz hv)

end ER.Separated
