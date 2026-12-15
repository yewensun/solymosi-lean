import ER.SeparatedRoot

/-!
# Invariant polynomials of an affine differential equation

Let D be a derivation of L with constants K. On L[Y] let the derivation
act on coefficients by D and on Y by an affine polynomial. It never
increases the degree. Consequently Euclidean division of two invariant
polynomials produces invariant quotient and remainder. Every invariant
is a polynomial over K in any invariant of least positive degree.
-/

namespace ER.Separated

noncomputable section

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def coeffD (D : Derivation K L L) : Derivation K L[X] L[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

theorem coeffD_coeff (D : Derivation K L L) (f : L[X]) (n : ℕ) :
    (coeffD D f).coeff n = D (f.coeff n) := rfl

theorem coeffD_C (D : Derivation K L L) (c : L) :
    coeffD D (C c) = C (D c) := by
  ext n
  rw [coeffD_coeff, coeff_C, coeff_C]
  split <;> simp

theorem coeffD_derivative (D : Derivation K L L) (f : L[X]) :
    coeffD D (derivative f) = derivative (coeffD D f) := by
  ext n
  simp [coeffD_coeff, coeff_derivative, Derivation.leibniz, Derivation.map_natCast, mul_comm]

def flow (D : Derivation K L L) (A f : L[X]) : L[X] :=
  coeffD D f - A * derivative f

theorem flow_mul (D : Derivation K L L) (A f g : L[X]) :
    flow D A (f * g) = f * flow D A g + g * flow D A f := by
  simp only [flow, Derivation.leibniz, smul_eq_mul, derivative_mul]
  ring

theorem flow_add (D : Derivation K L L) (A f g : L[X]) :
    flow D A (f + g) = flow D A f + flow D A g := by
  simp only [flow, map_add]
  ring

theorem flow_C (D : Derivation K L L) (A : L[X]) (c : L) :
    flow D A (C c) = C (D c) := by
  rw [flow, coeffD_C, derivative_C, mul_zero, sub_zero]

variable {D : Derivation K L L} {A f g : L[X]}

theorem flow_degree (hA : A.natDegree ≤ 1) (f : L[X]) :
    (flow D A f).natDegree ≤ f.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeffD_coeff, coeff_eq_zero_of_natDegree_lt hn, map_zero]
  by_cases hf : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hf, derivative_C, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  refine (natDegree_mul_le).trans ?_
  have hle := natDegree_derivative_le (p := f)
  omega

theorem invariant_div_mod (hA : A.natDegree ≤ 1) (hf : flow D A f = 0)
    (hg : flow D A g = 0) (hd : g.natDegree ≠ 0) :
    flow D A (f / g) = 0 ∧ flow D A (f % g) = 0 := by
  have h := congrArg (flow D A) (EuclideanDomain.div_add_mod f g)
  rw [flow_add, flow_mul, hg, mul_zero, add_zero, hf] at h
  have hv : flow D A (f % g) = g * (-flow D A (f/g)) := by
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  have hz : flow D A (f % g) = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd (show g ∣ flow D A (f%g) from ⟨_,hv⟩) hn
    exact (natDegree_mod_lt f hd).not_ge (hle.trans (flow_degree hA _))
  rw [hz, add_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_left (fun he => hd (by rw [he,natDegree_zero])),hz⟩

theorem invariant_constant (hD : ∀ z : L, D z = 0 → z ∈ Set.range (algebraMap K L))
    (hf : flow D A f = 0) (hd : f.natDegree = 0) :
    ∃ c : K, f = C (algebraMap K L c) := by
  have he := eq_C_of_natDegree_eq_zero hd
  rw [he, flow_C, C_eq_zero] at hf
  obtain ⟨c,hc⟩ := hD _ hf
  exact ⟨c,by rw [hc]; exact he⟩

theorem invariant_generated (hD : ∀ z : L, D z = 0 → z ∈ Set.range (algebraMap K L))
    (hA : A.natDegree ≤ 1) (hg : flow D A g = 0) (hd : g.natDegree ≠ 0)
    (hmin : ∀ q : L[X], flow D A q = 0 → q.natDegree ≠ 0 → g.natDegree ≤ q.natDegree)
    (hf : flow D A f = 0) : ∃ p : K[X], f = aeval g p := by
  generalize eq : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : f.natDegree = 0
    · obtain ⟨c,hc⟩ := invariant_constant hD hf hn
      exact ⟨C c, by rw [aeval_C]; exact hc⟩
    obtain ⟨hq,hr⟩ := invariant_div_mod hA hf hg hd
    have hlt := natDegree_mod_lt f hd
    have hr0 : (f%g).natDegree = 0 := by
      by_contra h
      exact hlt.not_ge (hmin _ hr h)
    obtain ⟨c,hc⟩ := invariant_constant hD hr hr0
    have hqdeg : (f/g).natDegree < n := by
      rw [← eq]
      by_cases hh : f/g = 0
      · rw [hh, natDegree_zero]
        exact Nat.pos_of_ne_zero hn
      have hle : (g * (f/g)).natDegree ≤ f.natDegree := by
        have he : g * (f/g) = f - f%g := eq_sub_of_add_eq (EuclideanDomain.div_add_mod f g)
        rw [he]
        exact (natDegree_sub_le _ _).trans (max_le le_rfl (by omega))
      rw [natDegree_mul (fun h => hd (by rw [h,natDegree_zero])) hh] at hle
      omega
    obtain ⟨p,hp⟩ := ih _ hqdeg hq rfl
    refine ⟨X * p + C c, ?_⟩
    rw [map_add, map_mul, aeval_X, ← hp, aeval_C]
    have h := EuclideanDomain.div_add_mod f g
    rw [hc] at h
    exact h.symm

end
end ER.Separated
