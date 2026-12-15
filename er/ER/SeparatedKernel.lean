import ER.SeparatedMixed

/-!
# Generic points of a plane curve via pseudo-division

Among nonzero polynomials vanishing at a point select one of least
degree in Y. If the X coordinate is transcendental, the leading
coefficient of that polynomial does not vanish at the point.
Multiplying by this coefficient allows a division step without denominators.
As a result an irreducible equation through the point generates the kernel.
-/

namespace ER.Separated

noncomputable section

open Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]

def dy (F : Biv K) : ℕ := dx (flip F)

def yTop (F : Biv K) : Biv K := xp (top (flip F))

omit [CharZero K] in
theorem dy_yTop (F : Biv K) : dy (yTop F) = 0 := by
  simp [dy, yTop, dx]

theorem yTop_ne {F : Biv K} (hf : F ≠ 0) : yTop F ≠ 0 := by
  apply xp_ne
  apply top_ne
  intro h
  exact hf (flip_injective (h.trans (map_zero flip).symm))

/-- Eliminate the highest power of Y by cross multiplication. -/
def eliminate (M Q : Biv K) : Biv K :=
  yTop M * Q - yTop Q * M * MvPolynomial.X 1 ^ (dy Q - dy M)

theorem eliminate_lt {M Q : Biv K} (hm : M ≠ 0) (hq : Q ≠ 0)
    (hd : 0 < dy M) (hle : dy M ≤ dy Q) : dy (eliminate M Q) < dy Q := by
  let m := row (flip M)
  let q := row (flip Q)
  have hm' : m ≠ 0 := leadingCoeff_ne_zero.mp (top_ne
    (show flip M ≠ 0 from fun h => hm (flip_injective (h.trans (map_zero flip).symm))))
  have hq' : q ≠ 0 := leadingCoeff_ne_zero.mp (top_ne
    (show flip Q ≠ 0 from fun h => hq (flip_injective (h.trans (map_zero flip).symm))))
  have hcm := leadingCoeff_ne_zero.mpr hm'
  have hcq := leadingCoeff_ne_zero.mpr hq'
  have he : row (flip (eliminate M Q)) =
      C m.leadingCoeff * q -
        C q.leadingCoeff * m * X ^ (q.natDegree - m.natDegree) := by
    simp [m,q,eliminate,dy,dx,top,yTop]
  change 0 < m.natDegree at hd
  change m.natDegree ≤ q.natDegree at hle
  change (row (flip (eliminate M Q))).natDegree < q.natDegree
  rw [he]
  let A := C m.leadingCoeff * q
  let B := C q.leadingCoeff * m * X ^ (q.natDegree - m.natDegree)
  have hA : A.natDegree = q.natDegree := natDegree_C_mul hcm
  have hB : B.natDegree = q.natDegree := by
    unfold B
    rw [natDegree_mul_X_pow _ (mul_ne_zero (C_ne_zero.mpr hcq) hm'),
      natDegree_C_mul hcq, Nat.add_sub_of_le hle]
  have hC : A.leadingCoeff = B.leadingCoeff := by
    simp [A, B, leadingCoeff_mul, mul_comm]
  change (A-B).natDegree < q.natDegree
  suffices hh : (A-B).natDegree ≤ q.natDegree - 1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub]
  by_cases heq : q.natDegree = i
  · rw [← heq, ← hA, coeff_natDegree, hA, ← hB, coeff_natDegree, hC, sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i), sub_zero]

variable (φ : Biv K →ₐ[K] L)

/-- Divisibility after multiplication by a factor which does not vanish. -/
private theorem localized_divides
    (hφ : ∀ Q : Biv K, φ Q = 0 → dy Q = 0 → Q = 0)
    {M : Biv K} (hm : M ≠ 0) (hz : φ M = 0)
    (hmin : ∀ R : Biv K, R ≠ 0 → φ R = 0 → dy M ≤ dy R)
    (Q : Biv K) (hq : φ Q = 0) :
    ∃ W : Biv K, φ W ≠ 0 ∧ M ∣ W * Q := by
  generalize eq : dy Q = n
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hQ : Q = 0
    · exact ⟨1, by simp, by simp [hQ]⟩
    have hd : 0 < dy M := Nat.pos_of_ne_zero (fun he => hm (hφ M hz he))
    have htop : φ (yTop M) ≠ 0 := fun he => yTop_ne hm (hφ _ he (dy_yTop _))
    have he := eliminate_lt hm hQ hd (hmin Q hQ hq)
    have hz' : φ (eliminate M Q) = 0 := by simp [eliminate, hq, hz]
    obtain ⟨W, hw, hW⟩ := ih _ (he.trans_eq eq) _ hz' rfl
    refine ⟨W * yTop M, by rw [map_mul]; exact mul_ne_zero hw htop, ?_⟩
    unfold eliminate at hW
    rw [mul_sub, ← mul_assoc W (yTop M)] at hW
    have hdvd : M ∣ W * (yTop Q * M * MvPolynomial.X 1 ^ (dy Q - dy M)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    exact (dvd_sub_left hdvd).mp hW

/-- The entire kernel is determined by any irreducible polynomial it contains.
The point need not be chosen separately for each test polynomial. -/
theorem kernel_of_irreducible
    (hφ : ∀ Q : Biv K, φ Q = 0 → dy Q = 0 → Q = 0)
    {P : Biv K} (hp : Irreducible P) (hz : φ P = 0) :
    ∀ Q : Biv K, φ Q = 0 ↔ P ∣ Q := by
  classical
  have hex : ∃ n : ℕ, ∃ M : Biv K, M ≠ 0 ∧ φ M = 0 ∧ dy M = n :=
    ⟨_, P, hp.ne_zero, hz, rfl⟩
  obtain ⟨M,hm,hz',eq⟩ := Nat.find_spec hex
  have hmin (R : Biv K) (hr : R ≠ 0) (hR : φ R = 0) : dy M ≤ dy R := by
    rw [eq]
    exact Nat.find_min' hex ⟨R,hr,hR,rfl⟩
  have hdiv := localized_divides φ hφ hm hz' hmin
  have hpm : P ∣ M := by
    obtain ⟨W, hw, A, he⟩ := hdiv P hz
    have hd : P ∣ M*A := he ▸ (dvd_mul_left P W)
    rcases hp.prime.dvd_or_dvd hd with hd | ⟨B,hB⟩
    · exact hd
    · exfalso
      have he' : W = M*B := by
        apply mul_right_cancel₀ hp.ne_zero
        rw [he, hB]
        ring
      exact hw (by rw [he', map_mul, hz', zero_mul])
  intro Q
  constructor
  · intro hq
    obtain ⟨W,hw,hd⟩ := hdiv Q hq
    rcases hp.prime.dvd_or_dvd (hpm.trans hd) with ⟨A,hA⟩ | h
    · exact (hw (by rw [hA, map_mul, hz, zero_mul])).elim
    · exact h
  · rintro ⟨A,rfl⟩
    rw [map_mul, hz, zero_mul]

end
end ER.Separated
