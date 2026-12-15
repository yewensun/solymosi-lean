import ER.SeparatedRational
import ER.SeparatedIntegral
import ER.SeparatedTransferPower
import ER.SeparatedTransfer
import ER.SeparatedExtraction
import ER.SeparatedInvariant

/-!
# No moving critical values force a linear inner row

For a row with only constant critical values, its derivative divides its
parameter derivative. Over the rational function field their quotient is
affine in Y. The invariant-ring argument therefore applies. It gives a
translated power of exponent equal to the full row degree, using
indecomposability over the original polynomial ring. This avoids any
separate assertion of rigidity of covers with a fixed branch locus.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x : L}

theorem coeffD_specialize (D : Derivation K L L) (hD : D x = 1) (F : Biv K) :
    coeffD D (specializeY F x) = specializeY (pderiv 0 F) x := by
  have hadd (P Q : Biv K) : specializeY (P+Q) x = specializeY P x + specializeY Q x := by
    simp [specializeY]
  have hX₀ : specializeY (MvPolynomial.X 0 : Biv K) x = C x := by simp [specializeY]
  have hX₁ : specializeY (MvPolynomial.X 1 : Biv K) x = X := by simp [specializeY]
  have hdX : coeffD D X = 0 := by
    ext n
    rw [coeffD_coeff, coeff_X, coeff_zero]
    split <;> simp
  induction F using MvPolynomial.induction_on with
  | C a => simp [coeffD_C, Derivation.map_algebraMap]
  | add P Q hP hQ => rw [hadd, map_add, hP, hQ, map_add, hadd]
  | mul_X P i hP =>
    rw [specializeY_mul, Derivation.leibniz, hP, MvPolynomial.pderiv_mul, hadd,
      specializeY_mul, specializeY_mul]
    fin_cases i <;> simp [hX₀, hX₁, hdX, coeffD_C, hD, MvPolynomial.pderiv_X_of_ne
      one_ne_zero, mul_comm, add_comm]

variable [CharZero K]

theorem full_power_of_divides [IsAlgClosed L]
    (hi : ER.IndecompOver F) (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0)
    (hh : derivative (specializeY F x) ∣ specializeY (pderiv 0 F) x) :
    ∃ (c : K) (H : L[X]), specializeY F x - C (algebraMap K L c) =
      H ^ (specializeY F x).natDegree := by
  obtain ⟨M,iM,iKM,u,D,hu,hD,hconst,hgen⟩ := rational_derivation K
  have : CharZero M := Algebra.charZero_of_charZero K M
  rw [derivative_specializeY] at hh
  have hhu := transfer_divides hx hu hh
  rw [← derivative_specializeY] at hhu
  obtain ⟨A,hA,he⟩ := affine_quotient hu hd hhu
  have hflow : flow D A (specializeY F u) = 0 := by
    rw [flow,coeffD_specialize D hD,he,sub_self]
  have hn := row_nonconstant hu hd
  obtain ⟨c,b,G,hG⟩ := invariant_power hconst hA hflow hn
    (fun _ _ eq => indecomp_row hi hu hgen eq)
  obtain ⟨H,hH⟩ := transfer_power hx hu hgen (Nat.pos_of_ne_zero hn) hG
  exact ⟨c,H,by rw [specializeY_degree F hu] at hH; rw [specializeY_degree F hx]; exact hH⟩

/-- When all critical values lie in the base field, a maximal extraction
has degree one, including rows of arbitrary initial degree. -/
theorem Extraction.linear_of_no_moving [IsAlgClosed L] (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0)
    (hc : ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      (specializeY F x).eval y ∈ Set.range (algebraMap K L)) : e.H.natDegree = 1 := by
  obtain ⟨c,H,hH⟩ := full_power_of_divides hi hx hd (no_moving_divides hx hd hc)
  have hle := e.maximal _ c H hH
  have he := congrArg natDegree e.outer
  rw [natDegree_sub_C, natDegree_pow] at he
  rw [he] at hle
  have hle' : e.H.natDegree ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact hle) e.positive
  exact Nat.le_antisymm hle' (Nat.pos_of_ne_zero e.nonconstant)

end ER.Separated
