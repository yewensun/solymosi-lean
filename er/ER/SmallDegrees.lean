import Mathlib

/-!
# Two-pole obstructions in degrees four and five

The three rational functions below occur in the fixed-critical-point argument.
After changing the parameter, their poles are at zero and infinity. We work
directly with the reduced numerator and denominator in the rational function
field, so the argument does not require a theory of ramified coverings.
-/

namespace ER.SmallDegrees

open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- If a homogeneous numerator does not vanish on either coordinate axis away
from the origin, and its denominator vanishes precisely on those axes, then
evaluating at a reduced rational function cannot give a nonconstant polynomial. -/
theorem two_poles {A B U : K[X]} (hcop : IsCoprime A B) (N D : K → K → K)
    (hN : ∀ a b, a = 0 ∨ b = 0 → N a b = 0 → a = 0 ∧ b = 0)
    (hD : ∀ a b, D a b = 0 ↔ a = 0 ∨ b = 0)
    (h : ∀ x, N (A.eval x) (B.eval x) = U.eval x * D (A.eval x) (B.eval x)) :
    U.natDegree = 0 := by
  have hn : ∀ x, D (A.eval x) (B.eval x) ≠ 0 := by
    intro x hzero
    have hx := h x
    rw [hzero, mul_zero] at hx
    obtain ⟨ha, hb⟩ := hN _ _ ((hD _ _).mp hzero) hx
    have hc := hcop.map (evalRingHom x)
    change IsCoprime (A.eval x) (B.eval x) at hc
    simp [ha, hb, IsCoprime] at hc
  have hA : A.degree = 0 := by
    by_contra hdeg
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root A hdeg
    exact hn x ((hD _ _).mpr (Or.inl hx))
  have hB : B.degree = 0 := by
    by_contra hdeg
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root B hdeg
    exact hn x ((hD _ _).mpr (Or.inr hx))
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp
    (natDegree_eq_zero_of_isUnit (isUnit_iff_degree_eq_zero.mpr hA))
  obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp
    (natDegree_eq_zero_of_isUnit (isUnit_iff_degree_eq_zero.mpr hB))
  simp only [eval_C] at h hn
  apply natDegree_eq_zero.mpr
  refine ⟨U.eval 0, Polynomial.funext fun x => ?_⟩
  rw [eval_C]
  exact mul_right_cancel₀ (hn x) ((h 0).symm.trans (h x))

variable {U : K[X]}

omit [IsAlgClosed K] [CharZero K] in
private theorem denom_image_ne (z : RatFunc K) :
    algebraMap K[X] (RatFunc K) z.denom ≠ 0 := by
  intro h
  exact z.denom_ne_zero ((RatFunc.algebraMap_injective K)
    (h.trans (map_zero (algebraMap K[X] (RatFunc K))).symm))

/-- Quartic with no cyclic extraction, in the coordinate z = 2t + 1. -/
theorem quartic_shifted (z : RatFunc K)
    (h : z ^ 4 - 6 * z ^ 2 + 8 * z - 3 =
      algebraMap K[X] (RatFunc K) U * (16 * z)) :
    U.natDegree = 0 := by
  have hb := denom_image_ne z
  have hp : z.num ^ 4 - 6 * z.num ^ 2 * z.denom ^ 2 +
      8 * z.num * z.denom ^ 3 - 3 * z.denom ^ 4 =
      U * (16 * z.num * z.denom ^ 3) := by
    apply RatFunc.algebraMap_injective K
    simp only [map_pow, map_mul, map_sub, map_add, map_ofNat]
    rw [← z.num_div_denom] at h
    field_simp at h
    linear_combination h
  refine two_poles z.isCoprime_num_denom
    (fun a b => a ^ 4 - 6 * a ^ 2 * b ^ 2 + 8 * a * b ^ 3 - 3 * b ^ 4)
    (fun a b => 16 * a * b ^ 3) ?_ ?_ ?_
  · intro a b hzero
    rcases hzero with hzero | hzero <;> subst_vars <;> simp
  · intro a b
    simp
  · intro x
    simpa using congrArg (evalRingHom x) hp

/-- Quartic after taking the involution invariant w = (2t + 1)^2. -/
theorem quartic_square_shifted (w : RatFunc K)
    (h : (w ^ 2 - 6 * w - 3) ^ 2 =
      algebraMap K[X] (RatFunc K) U * (64 * w)) :
    U.natDegree = 0 := by
  have hb := denom_image_ne w
  have hp : (w.num ^ 2 - 6 * w.num * w.denom - 3 * w.denom ^ 2) ^ 2 =
      U * (64 * w.num * w.denom ^ 3) := by
    apply RatFunc.algebraMap_injective K
    simp only [map_pow, map_mul, map_sub, map_ofNat]
    rw [← w.num_div_denom] at h
    field_simp at h
    linear_combination h
  refine two_poles w.isCoprime_num_denom
    (fun a b => (a ^ 2 - 6 * a * b - 3 * b ^ 2) ^ 2)
    (fun a b => 64 * a * b ^ 3) ?_ ?_ ?_
  · intro a b hzero
    rcases hzero with hzero | hzero <;> subst_vars <;> simp
  · intro a b
    simp
  · intro x
    simpa using congrArg (evalRingHom x) hp

/-- Quintic in the coordinate z = 5T - 1. -/
theorem quintic_shifted (z : RatFunc K)
    (h : (z + 1) ^ 3 * (24 - z) ^ 2 =
      algebraMap K[X] (RatFunc K) U * (3125 * z ^ 2)) :
    U.natDegree = 0 := by
  have hb := denom_image_ne z
  have hp : (z.num + z.denom) ^ 3 * (24 * z.denom - z.num) ^ 2 =
      U * (3125 * z.num ^ 2 * z.denom ^ 3) := by
    apply RatFunc.algebraMap_injective K
    simp only [map_pow, map_mul, map_sub, map_add, map_ofNat]
    rw [← z.num_div_denom] at h
    field_simp at h
    linear_combination h
  refine two_poles z.isCoprime_num_denom
    (fun a b => (a + b) ^ 3 * (24 * b - a) ^ 2)
    (fun a b => 3125 * a ^ 2 * b ^ 3) ?_ ?_ ?_
  · intro a b hzero
    rcases hzero with hzero | hzero <;> subst_vars <;> simp
  · intro a b
    simp
  · intro x
    simpa using congrArg (evalRingHom x) hp

section Calculations

variable {L : Type*} [Field L] [CharZero L] {F : L[X]} {a b c e B u v : L}

/-- Integrate a quartic derivative with the moving critical point at zero.
The factor 12 avoids fractions in the antiderivative. -/
theorem quartic_integral (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (x : L) :
    12 * (F.eval x - F.eval 0) =
    B * (3 * x ^ 4 - 4 * (a + b) * x ^ 3 + 6 * a * b * x ^ 2) := by
  let P : L[X] := 12 * F -
    C B * (3 * X ^ 4 - 4 * (C a + C b) * X ^ 3 + 6 * C a * C b * X ^ 2)
  have hd : derivative P = 0 := by
    dsimp [P]
    simp only [map_sub, derivative_mul, derivative_add, derivative_ofNat, derivative_C,
      derivative_X_pow, hF, map_natCast]
    norm_num
    ring
  have heval : P.eval x = P.eval 0 := by
    rw [eq_C_of_derivative_eq_zero hd]
    simp
  simp [P] at heval
  linear_combination heval

/-- The shifted quartic identity, with no assumption that the parameter
has already descended to the rational function field. -/
theorem quartic_identity (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (ha : F.eval a = 0) (hb : F.eval b = 1) :
    let z := (a + b) / (b - a)
    z ^ 4 - 6 * z ^ 2 + 8 * z - 3 = F.eval 0 * (16 * z) := by
  have hdiff : b - a ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh, ha] at hb
    exact zero_ne_one hb
  have ea := quartic_integral hF a
  have eb := quartic_integral hF b
  rw [ha] at ea
  rw [hb] at eb
  have h : F.eval 0 * (a + b) * (b - a) ^ 3 = a ^ 3 * (2 * b - a) := by
    linear_combination (b ^ 3 * (2 * a - b) / 12) * ea -
      (a ^ 3 * (2 * b - a) / 12) * eb
  dsimp
  field_simp
  linear_combination -16 * h

/-- After the involution interchanging a and b, the sign of z changes and
the square w = z^2 gives the descended equation. -/
theorem quartic_square_identity
    (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (ha : F.eval a = 0) (hb : F.eval b = 1) :
    let w := ((a + b) / (b - a)) ^ 2
    (w ^ 2 - 6 * w - 3) ^ 2 = (2 * F.eval 0 - 1) ^ 2 * (64 * w) := by
  let z := (a + b) / (b - a)
  have hz : z ^ 4 - 6 * z ^ 2 + 8 * z - 3 = F.eval 0 * (16 * z) :=
    quartic_identity hF ha hb
  have haux : (z ^ 2) ^ 2 - 6 * z ^ 2 - 3 = (2 * F.eval 0 - 1) * (8 * z) := by
    linear_combination hz
  change ((z ^ 2) ^ 2 - 6 * z ^ 2 - 3) ^ 2 = (2 * F.eval 0 - 1) ^ 2 * (64 * z ^ 2)
  rw [haux]
  ring

/-- Quintic with a double pair over zero and another critical point over
one. The second polynomial equality supplies the two remaining derivative roots. -/
theorem quintic_identity (hF : F = C B * X * (X ^ 2 + C u * X + C v) ^ 2)
    (hroots : 5 * X ^ 2 + 3 * C u * X + C v = (5 : L[X]) * (X - C c) * (X - C e))
    (hc : F.eval c = 1) :
    let z := (5 * e - c) / c
    (z + 1) ^ 3 * (24 - z) ^ 2 = F.eval e * (3125 * z ^ 2) := by
  have hc0 : c ≠ 0 := by
    intro h
    simp [hF, h] at hc
  have hv := congrArg (evalRingHom (0 : L)) hroots
  have hcr := congrArg (evalRingHom c) hroots
  have her := congrArg (evalRingHom e) hroots
  simp at hv hcr her
  have hqc : 3 * (c ^ 2 + u * c + v) = 2 * c * (5 * e - c) := by
    linear_combination hcr + 2 * hv
  have hqe : 3 * (e ^ 2 + u * e + v) = 2 * e * (5 * c - e) := by
    linear_combination her + 2 * hv
  have fc : 9 = 4 * B * c ^ 3 * (5 * e - c) ^ 2 := by
    calc
      9 = 9 * F.eval c := by rw [hc, mul_one]
      _ = B * c * (3 * (c ^ 2 + u * c + v)) ^ 2 := by simp [hF]; ring
      _ = _ := by rw [hqc]; ring
  have fe : 9 * F.eval e = 4 * B * e ^ 3 * (5 * c - e) ^ 2 := by
    calc
      _ = B * e * (3 * (e ^ 2 + u * e + v)) ^ 2 := by simp [hF]; ring
      _ = _ := by rw [hqe]; ring
  have h : e ^ 3 * (5 * c - e) ^ 2 = F.eval e * c ^ 3 * (5 * e - c) ^ 2 := by
    linear_combination (e ^ 3 * (5 * c - e) ^ 2 / 9) * fc -
      (c ^ 3 * (5 * e - c) ^ 2 / 9) * fe
  dsimp
  field_simp
  linear_combination 3125 * h

end Calculations

/-- The quartic profile cannot yield a nonconstant polynomial critical value. -/
theorem quartic {F : (RatFunc K)[X]} {a b B : RatFunc K}
    (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (ha : F.eval a = 0) (hb : F.eval b = 1)
    (hU : F.eval 0 = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  apply quartic_shifted ((a + b) / (b - a))
  rw [← hU]
  exact quartic_identity hF ha hb

/-- In the quadratic extraction case it suffices that the two squares have
descended. The critical points themselves may lie in a field extension. -/
theorem quartic_square {L : Type*} [Field L] [CharZero L]
    (j : RatFunc K →+* L) {F : L[X]} {a b B : L}
    (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (ha : F.eval a = 0) (hb : F.eval b = 1)
    (w : RatFunc K) (hw : j w = ((a + b) / (b - a)) ^ 2)
    (hU : j (algebraMap K[X] (RatFunc K) U) = (2 * F.eval 0 - 1) ^ 2) :
    U.natDegree = 0 := by
  apply quartic_square_shifted w
  apply j.injective
  simp only [map_pow, map_sub, map_mul, map_ofNat, hw, hU]
  exact quartic_square_identity hF ha hb

/-- The quintic profile cannot yield a nonconstant polynomial critical value. -/
theorem quintic {F : (RatFunc K)[X]} {B u v c e : RatFunc K}
    (hF : F = C B * X * (X ^ 2 + C u * X + C v) ^ 2)
    (hroots : 5 * X ^ 2 + 3 * C u * X + C v =
      (5 : (RatFunc K)[X]) * (X - C c) * (X - C e))
    (hc : F.eval c = 1)
    (hU : F.eval e = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  apply quintic_shifted ((5 * e - c) / c)
  rw [← hU]
  exact quintic_identity hF hroots hc

section CriticalPoints

variable {L : Type*} [Field L] [CharZero L] {F : L[X]} {a b c e B u v : L}

omit [CharZero L] in
/-- Recover the residual quadratic of the quintic derivative directly from
its two distinct critical points with nonzero values. -/
theorem quintic_derivative_factor
    (hF : F = C B * X * (X ^ 2 + C u * X + C v) ^ 2)
    (hc : F.eval c ≠ 0) (he : F.eval e ≠ 0) (hne : c ≠ e)
    (dc : (derivative F).eval c = 0) (de : (derivative F).eval e = 0) :
    5 * X ^ 2 + 3 * C u * X + C v = (5 : L[X]) * (X - C c) * (X - C e) := by
  have hd : derivative F = C B * (X ^ 2 + C u * X + C v) *
      (5 * X ^ 2 + 3 * C u * X + C v) := by
    rw [hF]
    simp only [derivative_mul, derivative_add, derivative_C,
      derivative_X, derivative_pow, map_natCast]
    norm_num
    ring
  have aux (x : L) (hx : F.eval x ≠ 0) (dx : (derivative F).eval x = 0) :
      5 * x ^ 2 + 3 * u * x + v = 0 := by
    have hfac : B * (x ^ 2 + u * x + v) ≠ 0 := by
      intro hz
      apply hx
      rw [hF]
      simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]
      linear_combination (x * (x ^ 2 + u * x + v)) * hz
    rw [hd] at dx
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_ofNat] at dx
    exact (mul_eq_zero.mp dx).resolve_left hfac
  have hc' := aux c hc dc
  have he' := aux e he de
  have hu : 3 * u = -5 * (c + e) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hc' - he'
  have hv : v = 5 * c * e := by
    linear_combination hc' - c * hu
  have hu' := congrArg (C : L →+* L[X]) hu
  have hv' := congrArg (C : L →+* L[X]) hv
  simp only [map_mul, map_ofNat, map_neg, map_add] at hu' hv'
  linear_combination X * hu' + hv'

/-- An automorphism fixing the squared normalized quartic preserves its
two distinguished critical points as an unordered pair. -/
theorem quartic_pair_stable
    (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (ha : F.eval a = 0) (hb : F.eval b = 1)
    (σ : L →+* L)
    (hσ : ((2 * F - 1) ^ 2).map σ = (2 * F - 1) ^ 2) :
    (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) := by
  have hB : B ≠ 0 := by
    intro h
    have ea := quartic_integral hF a
    have eb := quartic_integral hF b
    rw [h, ha] at ea
    rw [h, hb] at eb
    have : (12 : L) = 0 := by linear_combination eb - ea
    norm_num at this
  have hne : a ≠ b := by
    intro h
    rw [h, hb] at ha
    exact one_ne_zero ha
  have h2 : (2 : L[X]) ≠ 0 := by norm_num
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
    Polynomial.map_one] at hσ
  have hd : (derivative F).map σ = derivative F ∨
      (derivative F).map σ = -derivative F := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσ with heq | heq
    · left
      have he := congrArg derivative heq
      simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_one,
        zero_mul, zero_add, sub_zero, derivative_map] at he
      exact mul_left_cancel₀ h2 he
    · right
      have he := congrArg derivative heq
      simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_one,
        zero_mul, zero_add, sub_zero, derivative_map, map_neg, ← mul_neg] at he
      exact mul_left_cancel₀ h2 he
  have hcrit (x : L) (hx : x = a ∨ x = b) : σ x = a ∨ σ x = b := by
    have hx0 : (derivative F).eval x = 0 := by
      rcases hx with rfl | rfl <;> simp [hF]
    have hx' : ((derivative F).map σ).eval (σ x) = 0 := by
      rw [eval_map_apply, hx0, map_zero]
    have hzero : (derivative F).eval (σ x) = 0 := by
      rcases hd with h | h <;> simpa [h] using hx'
    by_cases hxz : σ x = 0
    · have hxx := (map_eq_zero_iff σ σ.injective).mp hxz
      rw [hxz]
      simpa only [hxx] using hx
    · simpa [hF, hB, hxz, sub_eq_zero] using hzero
  have hσne : σ a ≠ σ b := σ.injective.ne hne
  rcases hcrit a (Or.inl rfl) with h | h <;>
    rcases hcrit b (Or.inr rfl) with k | k
  · exact (hσne (h.trans k.symm)).elim
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr ⟨h, k⟩
  · exact (hσne (h.trans k.symm)).elim

end CriticalPoints

/-- Quintic exclusion from two derivative zeros, without assuming the
factorization of the residual quadratic. -/
theorem quintic_of_critical {F : (RatFunc K)[X]} {B u v c e : RatFunc K}
    (hF : F = C B * X * (X ^ 2 + C u * X + C v) ^ 2)
    (hc : F.eval c = 1) (dc : (derivative F).eval c = 0)
    (de : (derivative F).eval e = 0)
    (hU : F.eval e = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  by_cases he : F.eval e = 0
  · have h : U = 0 := (RatFunc.algebraMap_injective K)
      (hU.symm.trans (he.trans (map_zero _).symm))
    simp [h]
  by_cases hce : c = e
  · rw [← hce, hc] at hU
    have h : U = 1 := (RatFunc.algebraMap_injective K) (hU.symm.trans (map_one _).symm)
    simp [h]
  exact quintic hF (quintic_derivative_factor hF (by rw [hc]; exact one_ne_zero)
    he hce dc de) hc hU

/-- Descent of the square parameter is automatic as soon as the squared
normalized quartic is defined over the rational function field. -/
theorem quartic_square_of_galois
    {L : Type*} [Field L] [CharZero L] [Algebra (RatFunc K) L] [IsGalois (RatFunc K) L]
    {P : (RatFunc K)[X]} {F : L[X]} {a b B : L}
    (hF : derivative F = C B * X * (X - C a) * (X - C b))
    (ha : F.eval a = 0) (hb : F.eval b = 1)
    (hP : P.map (algebraMap (RatFunc K) L) = (2 * F - 1) ^ 2)
    (hU : P.eval 0 = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  let j := algebraMap (RatFunc K) L
  have hw : ((a + b) / (b - a)) ^ 2 ∈ Set.range j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    let ρ : L →+* L := σ.toRingEquiv.toRingHom
    have hcomp : ρ.comp j = j := RingHom.ext fun x => σ.commutes x
    have hσ : ((2 * F - 1) ^ 2).map ρ = (2 * F - 1) ^ 2 := by
      rw [← hP, Polynomial.map_map]
      exact congrArg (fun f => P.map f) hcomp
    change ρ (((a + b) / (b - a)) ^ 2) = _
    rw [map_pow, map_div₀, map_add, map_sub]
    rcases quartic_pair_stable hF ha hb ρ hσ with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb']
    · rw [ha', hb', add_comm b a, ← neg_sub b a, div_neg, neg_sq]
  obtain ⟨w, hw⟩ := hw
  apply quartic_square j hF ha hb w hw
  rw [← hU, ← eval_map_apply]
  change (P.map (algebraMap (RatFunc K) L)).eval ((algebraMap (RatFunc K) L) 0) = _
  rw [hP, map_zero]
  simp

section RootData

variable {L : Type*} [Field L] {F G H : L[X]} {a b : L} {n : ℕ}

private theorem remove_root (hd : F.natDegree ≤ n + 1) (ha : F.eval a = 0) :
    ∃ Q, F = (X - C a) * Q ∧ Q.natDegree ≤ n := by
  obtain ⟨Q, h⟩ := dvd_iff_isRoot.mpr (show F.IsRoot a from ha)
  refine ⟨Q, h, ?_⟩
  by_cases hz : Q = 0
  · simp [hz]
  rw [h, natDegree_mul (X_sub_C_ne_zero a) hz, natDegree_X_sub_C] at hd
  omega

private theorem remove_double_root (hd : F.natDegree ≤ n + 2)
    (ha : F.eval a = 0) (da : (derivative F).eval a = 0) :
    ∃ Q, F = (X - C a) ^ 2 * Q ∧ Q.natDegree ≤ n := by
  obtain ⟨G, hG, hg⟩ := remove_root (n := n + 1) hd ha
  have hga : G.eval a = 0 := by
    simpa [hG, derivative_mul, derivative_sub] using da
  obtain ⟨Q, hQ, hq⟩ := remove_root (n := n) hg hga
  exact ⟨Q, by rw [hG, hQ]; ring, hq⟩

private theorem other_root (h : F = G * H) (ha : F.eval a = 0) (hg : G.eval a ≠ 0) :
    H.eval a = 0 := by
  rw [h, eval_mul] at ha
  exact (mul_eq_zero.mp ha).resolve_left hg

private theorem other_double_root (h : F = G * H) (ha : F.eval a = 0)
    (da : (derivative F).eval a = 0) (hg : G.eval a ≠ 0) :
    H.eval a = 0 ∧ (derivative H).eval a = 0 := by
  have hh := other_root h ha hg
  rw [h, derivative_mul, eval_add, eval_mul, hh, mul_zero, zero_add, eval_mul] at da
  exact ⟨hh, (mul_eq_zero.mp da).resolve_left hg⟩

/-- Three distinct critical points determine the derivative of a quartic
up to the scalar. -/
theorem quartic_shape (hd : F.natDegree ≤ 4) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (d0 : (derivative F).eval 0 = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0) :
    ∃ B, derivative F = C B * X * (X - C a) * (X - C b) := by
  have hd' : (derivative F).natDegree ≤ 3 :=
    (natDegree_derivative_le F).trans (by omega)
  obtain ⟨G, hG, hg⟩ := remove_root (n := 2) hd' d0
  have hga := other_root hG da (by simpa using ha)
  have hgb := other_root hG db (by simpa using hb)
  obtain ⟨H, hH, hh⟩ := remove_root (n := 1) hg hga
  have hhb := other_root hH hgb (by simp [sub_eq_zero, hab.symm])
  obtain ⟨J, hJ, hj⟩ := remove_root (n := 0) hh hhb
  refine ⟨J.coeff 0, ?_⟩
  rw [hG, hH, hJ, map_zero, sub_zero, ← eq_C_of_natDegree_le_zero hj]
  ring

/-- Two double roots and a third distinct root at zero force the required
quintic factorization. No coefficient descent is needed for this step. -/
theorem quintic_shape (hd : F.natDegree ≤ 5) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (h0 : F.eval 0 = 0) (fa : F.eval a = 0) (fb : F.eval b = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0) :
    ∃ B u v, F = C B * X * (X ^ 2 + C u * X + C v) ^ 2 := by
  obtain ⟨G, hG, hg⟩ := remove_root (n := 4) hd h0
  obtain ⟨hga, dga⟩ := other_double_root hG fa da (by simpa using ha)
  obtain ⟨hgb, dgb⟩ := other_double_root hG fb db (by simpa using hb)
  obtain ⟨H, hH, hh⟩ := remove_double_root (n := 2) hg hga dga
  obtain ⟨hhb, dhb⟩ := other_double_root hH hgb dgb (by simp [sub_eq_zero, hab.symm])
  obtain ⟨J, hJ, hj⟩ := remove_double_root (n := 0) hh hhb dhb
  refine ⟨J.coeff 0, -(a + b), a * b, ?_⟩
  rw [hG, hH, hJ, map_zero, sub_zero, ← eq_C_of_natDegree_le_zero hj,
    map_neg, map_add, map_mul]
  ring

end RootData

/-- Quartic exclusion directly from normalized critical points. -/
theorem quartic_from_critical {F : (RatFunc K)[X]} {a b : RatFunc K}
    (hd : F.natDegree ≤ 4) (ha : a ≠ 0) (hb : b ≠ 0)
    (fa : F.eval a = 0) (fb : F.eval b = 1)
    (d0 : (derivative F).eval 0 = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0)
    (hU : F.eval 0 = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  have hab : a ≠ b := fun h => zero_ne_one (fa.symm.trans (h ▸ fb))
  obtain ⟨_, hF⟩ := quartic_shape hd ha hb hab d0 da db
  exact quartic hF fa fb hU

/-- Quartic exclusion over a Galois extension, from the normalized critical
points and descent of the squared polynomial. -/
theorem quartic_square_from_critical
    {L : Type*} [Field L] [CharZero L] [Algebra (RatFunc K) L] [IsGalois (RatFunc K) L]
    {P : (RatFunc K)[X]} {F : L[X]} {a b : L}
    (hd : F.natDegree ≤ 4) (ha : a ≠ 0) (hb : b ≠ 0)
    (fa : F.eval a = 0) (fb : F.eval b = 1)
    (d0 : (derivative F).eval 0 = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0)
    (hP : P.map (algebraMap (RatFunc K) L) = (2 * F - 1) ^ 2)
    (hU : P.eval 0 = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  have hab : a ≠ b := fun h => zero_ne_one (fa.symm.trans (h ▸ fb))
  obtain ⟨_, hF⟩ := quartic_shape hd ha hb hab d0 da db
  exact quartic_square_of_galois hF fa fb hP hU

/-- Quintic exclusion directly from the marked roots and critical points.
The double roots over zero may lie in an extension of the rational function
field. Only the critical point over one and the moving point need descend. -/
theorem quintic_from_critical
    {L : Type*} [Field L] [CharZero L] (j : RatFunc K →+* L)
    {F : L[X]} {a b : L} {c e : RatFunc K}
    (hd : F.natDegree ≤ 5) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h0 : F.eval 0 = 0) (fa : F.eval a = 0) (fb : F.eval b = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0)
    (fc : F.eval (j c) = 1) (dc : (derivative F).eval (j c) = 0)
    (de : (derivative F).eval (j e) = 0)
    (hU : F.eval (j e) = j (algebraMap K[X] (RatFunc K) U)) :
    U.natDegree = 0 := by
  obtain ⟨_, _, _, hF⟩ := quintic_shape hd ha hb hab h0 fa fb da db
  by_cases he : F.eval (j e) = 0
  · have h : U = 0 := by
      apply RatFunc.algebraMap_injective K
      apply j.injective
      rw [← hU, he, map_zero, map_zero]
    simp [h]
  by_cases hce : j c = j e
  · have h : U = 1 := by
      apply RatFunc.algebraMap_injective K
      apply j.injective
      rw [← hU, ← hce, fc, map_one, map_one]
    simp [h]
  have hroots := quintic_derivative_factor hF (by rw [fc]; exact one_ne_zero)
    he hce dc de
  apply quintic_shifted ((5 * e - c) / c)
  apply j.injective
  simp only [map_mul, map_add, map_sub, map_div₀, map_pow, map_ofNat, map_one, ← hU]
  exact quintic_identity hF hroots fc


/-- Quartic with rational-function coefficients. Its three marked critical
points can be exhibited over any Galois extension of the coefficient field. -/
theorem quartic_from_galois
    {L : Type*} [Field L] [CharZero L] [Algebra (RatFunc K) L] [IsGalois (RatFunc K) L]
    {P : (RatFunc K)[X]} {F : L[X]} {a b : L}
    (hd : F.natDegree ≤ 4) (ha : a ≠ 0) (hb : b ≠ 0)
    (fa : F.eval a = 0) (fb : F.eval b = 1)
    (d0 : (derivative F).eval 0 = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0)
    (hP : P.map (algebraMap (RatFunc K) L) = F)
    (hU : P.eval 0 = algebraMap K[X] (RatFunc K) U) :
    U.natDegree = 0 := by
  have hc : ((2 * U - 1) ^ 2).natDegree = 0 := by
    apply quartic_square_from_critical (P := (2 * P - 1) ^ 2) hd ha hb fa fb d0 da db
    · simp [hP]
    · simp [hU, _root_.map_ofNat]
  rw [natDegree_pow] at hc
  obtain ⟨u, hu⟩ := natDegree_eq_zero.mp (show (2 * U - 1).natDegree = 0 by omega)
  apply natDegree_eq_zero.mpr
  refine ⟨(u + 1) / 2, ?_⟩
  apply mul_right_cancel₀ (show (2 : K[X]) ≠ 0 by norm_num)
  rw [← show C (2 : K) = (2 : K[X]) by rw [_root_.map_ofNat], ← map_mul,
    div_mul_cancel₀ _ (by norm_num), map_add, map_one, hu]
  simp [mul_comm, _root_.map_ofNat]

/-- Quintic with rational-function coefficients. The marked roots and critical
points may all be given over a Galois extension. The distinguished critical
points descend by their critical values. -/
theorem quintic_from_galois
    {L : Type*} [Field L] [CharZero L] [Algebra (RatFunc K) L] [IsGalois (RatFunc K) L]
    {P : (RatFunc K)[X]} {F : L[X]} {a b c e : L}
    (hd : F.natDegree ≤ 5) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h0 : F.eval 0 = 0) (fa : F.eval a = 0) (fb : F.eval b = 0)
    (da : (derivative F).eval a = 0) (db : (derivative F).eval b = 0)
    (fc : F.eval c = 1) (dc : (derivative F).eval c = 0)
    (de : (derivative F).eval e = 0)
    (hP : P.map (algebraMap (RatFunc K) L) = F)
    (hU : F.eval e = algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) U)) :
    U.natDegree = 0 := by
  let j := algebraMap (RatFunc K) L
  by_cases he : F.eval e = 0
  · have h : U = 0 := by
      apply RatFunc.algebraMap_injective K
      apply j.injective
      exact hU.symm.trans (he.trans (by simp))
    simp [h]
  by_cases he1 : F.eval e = 1
  · have h : U = 1 := by
      apply RatFunc.algebraMap_injective K
      apply j.injective
      exact hU.symm.trans (he1.trans (by simp))
    simp [h]
  obtain ⟨B, u, v, hF⟩ := quintic_shape hd ha hb hab h0 fa fb da db
  have hce : c ≠ e := fun h => he1 (h ▸ fc)
  have hroots := quintic_derivative_factor hF (by rw [fc]; exact one_ne_zero)
    he hce dc de
  have hder : derivative F = C B * (X ^ 2 + C u * X + C v) *
      (5 * (X - C c) * (X - C e)) := by
    rw [← hroots, hF]
    simp only [derivative_mul, derivative_add, derivative_C,
      derivative_X, derivative_pow, map_natCast]
    norm_num
    ring
  have hcrit (x : L) (hx : F.eval x ≠ 0) (dx : (derivative F).eval x = 0) :
      x = c ∨ x = e := by
    have hB : B ≠ 0 := by
      intro hz
      simp [hF, hz] at hx
    have hq : x ^ 2 + u * x + v ≠ 0 := by
      intro hz
      simp [hF, hz] at hx
    simpa [hder, hB, hq, sub_eq_zero] using dx
  have hfixed (σ : L ≃ₐ[RatFunc K] L) : σ c = c ∧ σ e = e := by
    let ρ : L →+* L := σ.toRingEquiv.toRingHom
    have hcomp : ρ.comp j = j := RingHom.ext fun x => σ.commutes x
    have hσ : F.map ρ = F := by
      rw [← hP, Polynomial.map_map]
      exact congrArg (fun f => P.map f) hcomp
    have hσd : (derivative F).map ρ = derivative F := by rw [← derivative_map, hσ]
    have hfc : F.eval (ρ c) = 1 := by rw [← hσ, eval_map_apply, fc, map_one]
    have hdc : (derivative F).eval (ρ c) = 0 := by
      rw [← hσd, eval_map_apply, dc, map_zero]
    have hfe : F.eval (ρ e) ≠ 0 := by
      rw [← hσ, eval_map_apply]
      exact (map_eq_zero_iff ρ ρ.injective).not.mpr he
    have hde : (derivative F).eval (ρ e) = 0 := by
      rw [← hσd, eval_map_apply, de, map_zero]
    have hcfix : ρ c = c :=
      (hcrit (ρ c) (by rw [hfc]; exact one_ne_zero) hdc).resolve_right
        (fun h => he1 (h ▸ hfc))
    exact ⟨hcfix, (hcrit (ρ e) hfe hde).resolve_left
      (fun h => hce (ρ.injective (hcfix.trans h.symm)))⟩
  obtain ⟨c',hc'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := RatFunc K) c).mpr fun σ => (hfixed σ).1
  obtain ⟨e',he'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := RatFunc K) e).mpr fun σ => (hfixed σ).2
  subst c e
  exact quintic_from_critical j hd ha hb hab h0 fa fb da db fc dc de hU

end ER.SmallDegrees
