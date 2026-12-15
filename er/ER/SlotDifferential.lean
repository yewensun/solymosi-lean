import ER.SweepFrame

/-!
# Derivative columns of bivariate slots

Both partials contribute to the same entry if the two input labels agree.
The derivations may be relative to an intermediate constant field.
-/

noncomputable section

namespace ER.Slot

open MvPolynomial

variable {V : Type*} [DecidableEq V]
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable (z : V → E) (x y : V) (H : MvPolynomial (Fin 2) k)

/-- Partial derivatives with respect to the ambient list of coordinates. -/
def deriv : V → E := fun v =>
  (if x = v then aeval ![z x,z y] (pderiv 0 H) else 0) +
  (if y = v then aeval ![z x,z y] (pderiv 1 H) else 0)

/-- The logarithmic derivative column, with Lean's total division. -/
def logDeriv : V → E := fun v =>
  deriv z x y H v / aeval ![z x,z y] H

theorem deriv_x (h : x ≠ y) :
    deriv z x y H x = aeval ![z x,z y] (pderiv 0 H) := by
  simp [deriv, h.symm]

theorem deriv_y (h : x ≠ y) :
    deriv z x y H y = aeval ![z x,z y] (pderiv 1 H) := by
  simp [deriv, h]

@[simp] theorem deriv_same :
    deriv z x x H x = aeval ![z x,z x] (pderiv 0 H) + aeval ![z x,z x] (pderiv 1 H) := by
  simp [deriv]

theorem deriv_other {v : V} (hx : x ≠ v) (hy : y ≠ v) : deriv z x y H v = 0 := by
  simp [deriv, hx, hy]

theorem logDeriv_x (h : x ≠ y) :
    logDeriv z x y H x = aeval ![z x,z y] (pderiv 0 H) / aeval ![z x,z y] H := by
  rw [logDeriv, deriv_x z x y H h]

theorem logDeriv_y (h : x ≠ y) :
    logDeriv z x y H y = aeval ![z x,z y] (pderiv 1 H) / aeval ![z x,z y] H := by
  rw [logDeriv, deriv_y z x y H h]

@[simp] theorem logDeriv_same :
    logDeriv z x x H x =
      (aeval ![z x,z x] (pderiv 0 H) + aeval ![z x,z x] (pderiv 1 H)) / aeval ![z x,z x] H := by
  rw [logDeriv, deriv_same]

theorem logDeriv_other {v : V} (hx : x ≠ v) (hy : y ≠ v) : logDeriv z x y H v = 0 := by
  rw [logDeriv, deriv_other z x y H hx hy, zero_div]

variable [Fintype V]

theorem sum_mul_deriv (f : V → E) :
    ∑ v, f v * deriv z x y H v =
      f x * aeval ![z x,z y] (pderiv 0 H) + f y * aeval ![z x,z y] (pderiv 1 H) := by
  simp [deriv, mul_add, mul_ite, Finset.sum_add_distrib]

theorem sum_mul_logDeriv (f : V → E) :
    ∑ v, f v * logDeriv z x y H v =
      (∑ v, f v * deriv z x y H v) / aeval ![z x,z y] H := by
  simp only [logDeriv, ← mul_div_assoc, Finset.sum_div]

variable {F : Type} [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
variable (D : Derivation F E E)

theorem sum_deriv :
    ∑ v, D (z v) * deriv z x y H v = D (aeval ![z x,z y] H) := by
  rw [sum_mul_deriv z x y H (fun v => D (z v))]
  have h := SweepFrame.deriv_aeval (D.restrictScalars k) ![z x,z y] H
  rw [Fin.sum_univ_two] at h
  rw [mul_comm (D (z x)), mul_comm (D (z y))]
  exact h.symm

theorem sum_logDeriv :
    ∑ v, D (z v) * logDeriv z x y H v = D (aeval ![z x,z y] H) / aeval ![z x,z y] H := by
  rw [sum_mul_logDeriv z x y H (fun v => D (z v)), sum_deriv]

theorem dot_deriv :
    (fun v => D (z v)) ⬝ᵥ deriv z x y H = D (aeval ![z x,z y] H) :=
  sum_deriv z x y H D

theorem dot_logDeriv :
    (fun v => D (z v)) ⬝ᵥ logDeriv z x y H = D (aeval ![z x,z y] H) / aeval ![z x,z y] H :=
  sum_logDeriv z x y H D

variable {z x y H} {x' y' : V} {G : MvPolynomial (Fin 2) k}

theorem dot_deriv_sub (h : aeval ![z x,z y] H = aeval ![z x',z y'] G) :
    (fun v => D (z v)) ⬝ᵥ (deriv z x y H - deriv z x' y' G) = 0 := by
  rw [dotProduct_sub, dot_deriv, dot_deriv, h, sub_self]

theorem dot_logDeriv_sub (h : aeval ![z x,z y] H = aeval ![z x',z y'] G) :
    (fun v => D (z v)) ⬝ᵥ (logDeriv z x y H - logDeriv z x' y' G) = 0 := by
  rw [dotProduct_sub, dot_logDeriv, dot_logDeriv, h, sub_self]

theorem sum_deriv_sub (h : aeval ![z x,z y] H = aeval ![z x',z y'] G) :
    ∑ v, D (z v) * (deriv z x y H v - deriv z x' y' G v) = 0 :=
  dot_deriv_sub D h

theorem sum_logDeriv_sub (h : aeval ![z x,z y] H = aeval ![z x',z y'] G) :
    ∑ v, D (z v) * (logDeriv z x y H v - logDeriv z x' y' G v) = 0 :=
  dot_logDeriv_sub D h

section Matrix

variable {I J : Type*} (z : V → E) (d : I → Derivation F E E)
    (x y : J → V) (H : J → MvPolynomial (Fin 2) k)

/-- The rectangular chain rule for a family of slot values. -/
theorem matrix_deriv :
    (Matrix.of fun i v => d i (z v)) * (Matrix.of fun v j => deriv z (x j) (y j) (H j) v) =
      Matrix.of fun i j => d i (aeval ![z (x j),z (y j)] (H j)) := by
  ext i j
  exact sum_deriv z (x j) (y j) (H j) (d i)

theorem matrix_logDeriv :
    (Matrix.of fun i v => d i (z v)) * (Matrix.of fun v j => logDeriv z (x j) (y j) (H j) v) =
      Matrix.of fun i j =>
        d i (aeval ![z (x j),z (y j)] (H j)) / aeval ![z (x j),z (y j)] (H j) := by
  ext i j
  exact sum_logDeriv z (x j) (y j) (H j) (d i)

variable (x' y' : J → V) (G : J → MvPolynomial (Fin 2) k)

theorem matrix_deriv_sub
    (h : ∀ j, aeval ![z (x j),z (y j)] (H j) = aeval ![z (x' j),z (y' j)] (G j)) :
    (Matrix.of fun i v => d i (z v)) *
      (Matrix.of fun v j => deriv z (x j) (y j) (H j) v - deriv z (x' j) (y' j) (G j) v) = 0 := by
  ext i j
  exact sum_deriv_sub (d i) (h j)

theorem matrix_logDeriv_sub
    (h : ∀ j, aeval ![z (x j),z (y j)] (H j) = aeval ![z (x' j),z (y' j)] (G j)) :
    (Matrix.of fun i v => d i (z v)) *
      (Matrix.of fun v j => logDeriv z (x j) (y j) (H j) v - logDeriv z (x' j) (y' j) (G j) v)
      = 0 := by
  ext i j
  exact sum_logDeriv_sub (d i) (h j)

end Matrix

end ER.Slot
