import ER.DoubleDeriv
import ER.DoubleSlope

/-!
# Local estimates for a two-root slot

The chronological test uses Y at a nonnegative ratio weight and X at
a negative ratio weight. At weight zero the crossed tests can additionally
detect the depths of the two roots.
-/

noncomputable section
namespace ER.TwoRoot

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b d m n : ℕ} {c f : k} {x y : Fin 2 → E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

private theorem unit_quadratic (hk : ∀ t : k, algebraMap k E t ∈ O)
    {A B : k} (ha : A ≠ 0) (hb : B ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    {z : E} (hz : z ≠ 0) (ht : w O z < 0) :
    let R := algebraMap k E A * (z - algebraMap k E c) * (z - algebraMap k E f) -
      algebraMap k E B * z ^ 2
    R ≠ 0 ∧ w O R = 0 := by
  have h₀ {r : k} (hr : r ≠ 0) : algebraMap k E r ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr hr
  have h₁ {r : k} (hr : r ≠ 0) :
      z - algebraMap k E r ≠ 0 ∧ w O (z - algebraMap k E r) = 0 := by
    have hh : w O z < w O (algebraMap k E r) := by rw [w_const O hk]; exact ht
    exact ⟨sub_ne_zero_of_w_ne O hh.ne, (w_sub_eq_of_lt O (h₀ hr) hh).trans (w_const O hk r)⟩
  obtain ⟨h₁c,h₂c⟩ := h₁ hc
  obtain ⟨h₁f,h₂f⟩ := h₁ hf
  have hn := mul_ne_zero (mul_ne_zero (h₀ ha) h₁c) h₁f
  have hw : w O (algebraMap k E A * (z - algebraMap k E c) * (z - algebraMap k E f)) = 0 := by
    rw [w_mul O (mul_ne_zero (h₀ ha) h₁c) h₁f, w_mul O (h₀ ha) h₁c,
      w_const O hk, h₂c, h₂f, add_zero, add_zero]
  have hl : w O (algebraMap k E B * z ^ 2) < 0 := by
    rw [w_mul O (h₀ hb) (pow_ne_zero _ hz), w_const O hk, w_pow]
    norm_num
    omega
  have hlt := hl.trans_eq hw.symm
  exact ⟨sub_ne_zero_of_w_ne O hlt.ne', (w_sub_eq_of_gt O hn hlt).trans hw⟩

variable [CharZero k]

theorem Data.partials (h : Data a b d m n c f) (hi : AlgebraicIndependent k x) :
    let p := (d : ℤ) - b
    let z := ratio b d x
    let M := aeval x (multiplier a b d m n c f)
    aeval x (pderiv 0 (initial a b d m n c f)) =
      M * x 1 * (algebraMap k E ((m:k)+n) * z) ∧
    aeval x (pderiv 1 (initial a b d m n c f)) =
      M * x 1 ^ p * (algebraMap k E (((a+(m+n)*d:ℕ):k)) * (z - algebraMap k E c) *
        (z - algebraMap k E f) - algebraMap k E ((p:k) * ((m:k)+n)) * z ^ 2) := by
  simpa only [aeval_multiplier, ratio, neg_sub] using h.partials_raw hi

private theorem Data.sum_ne_zero (h : Data a b d m n c f) : (m : k) + n ≠ 0 := by
  rw [← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (Nat.add_pos_left h.hm n).ne'

theorem Data.w_partial_x (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hi : AlgebraicIndependent k x) :
    aeval x (pderiv 0 (initial a b d m n c f)) ≠ 0 ∧
      w O (aeval x (pderiv 0 (initial a b d m n c f))) =
        w O (aeval x (multiplier a b d m n c f)) + w O (x 1) + w O (ratio b d x) := by
  rw [(h.partials hi).1]
  have hs := (map_ne_zero_iff _ (algebraMap k E).injective).mpr h.sum_ne_zero
  have hm := Program.eval_ne_of_indep hi h.multiplier_ne_zero
  have hz := ratio_ne_zero b d hi
  have hn := mul_ne_zero hm (hi.ne_zero 1)
  refine ⟨mul_ne_zero hn (mul_ne_zero hs hz), ?_⟩
  rw [w_mul O hn (mul_ne_zero hs hz), w_mul O hm (hi.ne_zero 1), w_mul O hs hz,
    w_const O hk, zero_add]

theorem Data.w_partial_y_of_neg (h : Data a b d m n c f)
    (hk : ∀ t : k, algebraMap k E t ∈ O) (hi : AlgebraicIndependent k x)
    (ht : w O (ratio b d x) < 0) :
    aeval x (pderiv 1 (initial a b d m n c f)) ≠ 0 ∧
      w O (aeval x (pderiv 1 (initial a b d m n c f))) =
        w O (aeval x (multiplier a b d m n c f)) + ((d:ℤ)-b) * w O (x 1) := by
  rw [(h.partials hi).2]
  have ha : (((a+(m+n)*d:ℕ):k)) ≠ 0 := Nat.cast_ne_zero.mpr h.hD.ne'
  have hp : (((d:ℤ) - b : ℤ):k) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast h.hbd.symm))
  obtain ⟨hr,hw⟩ := unit_quadratic hk ha (mul_ne_zero hp h.sum_ne_zero) h.hc h.hf
    (ratio_ne_zero b d hi) ht
  have hm := Program.eval_ne_of_indep hi h.multiplier_ne_zero
  have hy := zpow_ne_zero ((d:ℤ)-b) (hi.ne_zero 1)
  refine ⟨mul_ne_zero (mul_ne_zero hm hy) hr, ?_⟩
  rw [w_mul O (mul_ne_zero hm hy) hr, hw, add_zero, w_mul O hm hy, w_zpow]

/-- Each sign of the monomial weight selects one coordinate as a test. -/
theorem Data.log_ratio (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hi : AlgebraicIndependent k x) :
    ∃ P : MvPolynomial (Fin 2) k,
      let r := (aeval x (pderiv 0 P) * aeval x (pderiv 1 (initial a b d m n c f)) -
        aeval x (pderiv 1 P) * aeval x (pderiv 0 (initial a b d m n c f))) / aeval x P
      r ≠ 0 ∧ w O (aeval x (multiplier a b d m n c f)) + |w O (ratio b d x)| ≤ w O r := by
  rcases lt_or_ge (w O (ratio b d x)) 0 with ht | ht
  · obtain ⟨hn,hw⟩ := h.w_partial_y_of_neg hk hi ht
    refine ⟨X 0, ?_⟩
    simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      map_one, map_zero, aeval_X, one_mul, zero_mul, sub_zero]
    refine ⟨div_ne_zero hn (hi.ne_zero 0), ?_⟩
    rw [w_div O hn (hi.ne_zero 0), hw, abs_of_neg ht, w_ratio O b d hi]
    exact le_of_eq (by ring)
  · obtain ⟨hn,hw⟩ := h.w_partial_x hk hi
    refine ⟨X 1, ?_⟩
    simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      map_one, map_zero, aeval_X, one_mul, zero_mul, zero_sub]
    refine ⟨div_ne_zero (neg_ne_zero.mpr hn) (hi.ne_zero 1), ?_⟩
    rw [w_div O (neg_ne_zero.mpr hn) (hi.ne_zero 1), w_neg, hw, abs_of_nonneg ht]
    omega

variable {u v : Program.Rate}

theorem Data.excess_le (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hx : Program.FullRate O (initial a b d m n c f) x u) (ht : w O (ratio b d x) = 0) :
    depth O b d (algebraMap k E c) (algebraMap k E f) x ≤
      u.β + u.A - w O (aeval x (multiplier a b d m n c f)) := by
  have h₁ := h.depth_slope hk hx.hi hx.my ht
  have h₂ := hx.wx.symm.trans (h.w_partial_x hk hx.hi).2
  omega

/-- If the two ratios have zero weight, the crossed sweeps account for
the sum of all four root depths. -/
theorem Data.charge_le (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hx : Program.FullRate O (initial a b d m n c f) x u)
    (hy : Program.FullRate O (initial a b d m n c f) y v)
    (ht : w O (ratio b d x) = 0) (ht' : w O (ratio b d y) = 0) :
    depth O b d (algebraMap k E c) (algebraMap k E f) x +
      depth O b d (algebraMap k E c) (algebraMap k E f) y ≤
        Program.charge O (multiplier a b d m n c f) 1 x y u v := by
  have h₁ := h.excess_le hk hx ht
  have h₂ := h.excess_le hk hy ht'
  unfold Program.charge Program.Rate.cost Program.Rate.forward
  norm_num
  omega

theorem Data.gridCharge_le (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    {l r N : ℕ} {g : Program l r N} {z : Fin (Program.size l r N) → E}
    {U : Fin N → Bool → Program.Rate}
    (hu : ∀ i t, Program.FullRate O (initial a b d m n c f) (g.pairAt z i t) (U i t))
    (i : Fin N) (ht : w O (ratio b d (g.pairAt z i true)) = 0)
    (ht' : w O (ratio b d (g.pairAt z i false)) = 0) :
    depth O b d (algebraMap k E c) (algebraMap k E f) (g.pairAt z i true) +
      depth O b d (algebraMap k E c) (algebraMap k E f) (g.pairAt z i false) ≤
        g.gridCharge O (multiplier a b d m n c f) 1 z U i :=
  h.charge_le hk (hu i true) (hu i false) ht ht'

/-- A unit vertical coordinate, ratio, and two root differences imply a
unit first partial. -/
theorem Data.partial_unit (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hx : Program.FullRate O (initial a b d m n c f) x u)
    (ht : w O (ratio b d x) = 0) (hv : w O (x 1) = 0)
    (hc : w O (ratio b d x - algebraMap k E c) = 0)
    (hf : w O (ratio b d x - algebraMap k E f) = 0) : u.A = 0 := by
  have hy := hx.hi.ne_zero 1
  have hd := pow_ne_zero d hy
  obtain ⟨hc',hf'⟩ := h.diff_ne_zero hx.hi
  have h₁ := pow_ne_zero (a+b+d-1) hy
  have h₂ := pow_ne_zero (m-1) (mul_ne_zero hc' hd)
  have h₃ := pow_ne_zero (n-1) (mul_ne_zero hf' hd)
  rw [← hx.wx, (h.w_partial_x hk hx.hi).2, aeval_multiplier,
    factor_eq b d _ hy, factor_eq b d _ hy, w_mul O (mul_ne_zero h₁ h₂) h₃,
    w_mul O h₁ h₂, w_pow, w_pow, w_pow, w_mul O hc' hd, w_mul O hf' hd, w_pow]
  simp only [ht, hv, hc, hf, mul_zero, add_zero]

end ER.TwoRoot
