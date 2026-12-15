import ER.NF.RowForms
import ER.RowLocus

/-!
# Irreducible factors of a row collision equation

The Nullstellensatz identifies the vanishing ideal of an irreducible
hypersurface with its principal prime ideal. This yields exactly the
relative irreducibility predicate used by the arithmetic statement.
A factor of a nonzero row collision equation inherits the original degree
bound, independently of the row parameters and of its multiplicity.
-/

namespace ER.NF

open MvPolynomial
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

variable {F : Poly} {x y : ℂ} {d : ℕ} {P : MvPolynomial (Fin 2) ℂ}

theorem rowLocus_degree (hd : F.totalDegree ≤ d) (hne : rowCollisionEquation F x y ≠ 0)
    (hdiv : P ∣ rowCollisionEquation F x y) : P.totalDegree ≤ d :=
  (totalDegree_le_of_dvd_of_isDomain hdiv hne).trans
    ((degree_rowCollisionEquation F x y).trans hd)

/-- Uniform input for the irreducibility and weight tests in LimitGT. -/
theorem rowLocus (hd : F.totalDegree ≤ d) (hne : rowCollisionEquation F x y ≠ 0)
    (hirr : Irreducible P) (hdiv : P ∣ rowCollisionEquation F x y) :
    (∃ X, Irred X {z | eval z P = 0}) ∧ CutOutInWeight d {z | eval z P = 0} :=
  ⟨⟨Set.univ, hypersurface_irred hirr⟩, hypersurface_cutout (rowLocus_degree hd hne hdiv)⟩

end ER.NF
