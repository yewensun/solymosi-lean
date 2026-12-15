import ER.VertexGT
import ER.UnivariatePole
import Solymosi.Models

/-!
# Logarithmic observables for product gates

Use translates of the horizontal coordinate by two distinct zeros.
They cannot both vanish in the residue field. The vertical derivative is
included in the multiplier, so the other polynomial can be arbitrary.
-/

noncomputable section
namespace Solymosi.ProductGeom

open ER ER.Program ER.DiscreteOrder MvPolynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem eval_model (u v : Polynomial k) (z : Fin 2 → E) :
    aeval z (mulPoly u v) = Polynomial.aeval (z 0) u * Polynomial.aeval (z 1) v := by
  rw [mulPoly, map_mul, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X]

theorem vertical_model (u v : Polynomial k) :
    pderiv 1 (mulPoly u v) =
      Polynomial.aeval (X 0) u * Polynomial.aeval (X 1) (Polynomial.derivative v) := by
  simp [mulPoly, pderiv_X]

theorem eval_vertical (u v : Polynomial k) (z : Fin 2 → E) :
    aeval z (pderiv 1 (mulPoly u v)) =
      Polynomial.aeval (z 0) u * Polynomial.aeval (z 1) (Polynomial.derivative v) := by
  rw [vertical_model, map_mul, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X]

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
    {u v : Polynomial k} {α β : k} {x : E}

theorem eval_ne (ht : Transcendental k x) (hu : 0 < u.natDegree) :
    Polynomial.aeval x u ≠ 0 := by
  intro he
  rw [transcendental_iff.mp ht u he, Polynomial.natDegree_zero] at hu
  exact lt_irrefl _ hu

theorem deriv_ne [CharZero k] (ht : Transcendental k x) (hu : 0 < u.natDegree) :
    Polynomial.aeval x (Polynomial.derivative u) ≠ 0 :=
  fun he => (Polynomial.derivative_ne_zero.mpr hu.ne') (transcendental_iff.mp ht _ he)

theorem value_pole (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hd : 0 < u.natDegree) :
    0 < w O (Polynomial.aeval x u) ↔ 0 < w O x := by
  have hn : u ≠ 0 := by
    intro he
    simp [he] at hd
  constructor
  · intro hp
    let := SlotResidue.constants hk
    let : IsScalarTower k O E := SlotResidue.tower hk
    exact (w_pos_iff O x).mpr (fun hx =>
      (w_pos_iff O _).mp hp (SlotResidue.poly_mem hx u))
  · intro hp
    rw [Polynomial.aeval_def]
    exact pole_eval₂_of_leading_unit _ hk hd
      ((map_ne_zero_iff _ (algebraMap k E).injective).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hn)) (w_const O hk _) hp

theorem translated_ne (ha : u.eval α = 0) (hu : Polynomial.aeval x u ≠ 0) :
    x - algebraMap k E α ≠ 0 := by
  intro he
  apply hu
  rw [sub_eq_zero.mp he, Polynomial.aeval_algebraMap_apply]
  change algebraMap k E (u.eval α) = 0
  rw [ha, map_zero]

theorem translated_unit (hk : ∀ c : k, algebraMap k E c ∈ O) (ha : u.eval α = 0)
    (hd : 0 < u.natDegree) (hu : Polynomial.aeval x u ≠ 0)
    (hw : w O (Polynomial.aeval x u) = 0) :
    w O (x - algebraMap k E α) = 0 := by
  have hx : w O x ≤ 0 := le_of_not_gt (fun h => hw.not_gt ((value_pole hk hd).mpr h))
  have hmem := (w_nonpos_iff O _).mp hx
  have hl := (w_nonpos_iff O _).mpr (sub_mem hmem (hk α))
  obtain ⟨p,hp⟩ := Polynomial.dvd_iff_isRoot.mpr (show u.IsRoot α from ha)
  let := SlotResidue.constants hk
  let : IsScalarTower k O E := SlotResidue.tower hk
  have hle := (w_nonpos_iff O _).mpr (SlotResidue.poly_mem hmem p)
  rw [hp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hu hw
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hu
  rw [w_mul O h₁ h₂] at hw
  omega

def factor (u v : Polynomial k) (α β : k) (z : Fin 2 → E) : E :=
  aeval z (pderiv 1 (mulPoly u v)) /
    ((z 0 - algebraMap k E α) * (z 0 - algebraMap k E β))

theorem factor_ne {z : Fin 2 → E} (ha : u.eval α = 0) (hb : u.eval β = 0)
    (hu : Polynomial.aeval (z 0) u ≠ 0)
    (hv : Polynomial.aeval (z 1) (Polynomial.derivative v) ≠ 0) :
    factor u v α β z ≠ 0 := by
  rw [factor, eval_vertical]
  exact div_ne_zero (mul_ne_zero hu hv)
    (mul_ne_zero (translated_ne ha hu) (translated_ne hb hu))

theorem factor_regular {z : Fin 2 → E} (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (hd : 0 < u.natDegree)
    (hu : Polynomial.aeval (z 0) u ≠ 0)
    (hv : Polynomial.aeval (z 1) (Polynomial.derivative v) ≠ 0)
    (hw : w O (Polynomial.aeval (z 0) u) = 0) :
    w O (factor u v α β z) = w O (Polynomial.aeval (z 1) (Polynomial.derivative v)) := by
  have h₁ := translated_ne ha hu
  have h₂ := translated_ne hb hu
  rw [factor, eval_vertical, w_div O (mul_ne_zero hu hv) (mul_ne_zero h₁ h₂),
    w_mul O hu hv, w_mul O h₁ h₂, translated_unit hk ha hd hu hw, translated_unit hk hb hd hu hw,
    hw, zero_add, zero_add, sub_zero]

/-- At least one translate has nonnegative weight. At a pole both have
the same positive weight as the original coordinate. -/
theorem choose_center (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (hne : α ≠ β)
    (hu : Polynomial.aeval x u ≠ 0) :
    ∃ c : k, x - algebraMap k E c ≠ 0 ∧
      w O (x - algebraMap k E c) + max (w O x) 0 ≤
      w O (x - algebraMap k E α) + w O (x - algebraMap k E β) := by
  have hα := translated_ne ha hu
  have hβ := translated_ne hb hu
  by_cases hp : 0 < w O x
  · have hx : x ≠ 0 := by
      intro he
      simp [he] at hp
    refine ⟨α,hα,?_⟩
    rw [w_sub_eq_of_gt O hx ((w_const O hk β).trans_lt hp), max_eq_left hp.le]
  have hdiff : (x - algebraMap k E α) - (x - algebraMap k E β) =
      algebraMap k E (β - α) := by rw [map_sub]; ring
  have ht := w_sub_le O (a := x - algebraMap k E α) (b := x - algebraMap k E β)
    (by
      rw [hdiff]
      exact (map_ne_zero_iff _ (algebraMap k E).injective).mpr (sub_ne_zero.mpr hne.symm))
  rw [hdiff, w_const O hk] at ht
  by_cases h : 0 ≤ w O (x - algebraMap k E β)
  · exact ⟨α,hα,by omega⟩
  · exact ⟨β,hβ,by omega⟩

variable {a b m : ℕ} (g : Program a b m) {z : Fin (size a b m) → E}

theorem slot_gain (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ha : u.eval α = 0) (hb : u.eval β = 0) (hne : α ≠ β)
    (i : Fin m) (t : Bool) (hu : Polynomial.aeval (g.pairAt z i t 0) u ≠ 0)
    (hv : Polynomial.aeval (g.pairAt z i t 1) (Polynomial.derivative v) ≠ 0) :
    ∃ n : ℤ, g.ChronoAttained (mulPoly u v) z O t i n ∧
      w O (factor u v α β (g.pairAt z i t)) + max (w O (g.pairAt z i t 0)) 0 ≤ n := by
  obtain ⟨c,hc,hl⟩ := choose_center hk ha hb hne hu
  have he : g.chronoFactor (mulPoly u v) z t i (X 0 - C c) =
      aeval (g.pairAt z i t) (pderiv 1 (mulPoly u v)) /
        (g.pairAt z i t 0 - algebraMap k E c) := by
    simp [chronoFactor, pderiv_X]
  have h : aeval (g.pairAt z i t) (pderiv 1 (mulPoly u v)) ≠ 0 := by
    rw [eval_vertical]
    exact mul_ne_zero hu hv
  refine ⟨_, ⟨X 0 - C c, by rw [he]; exact div_ne_zero h hc, rfl⟩, ?_⟩
  have h₁ := translated_ne ha hu
  have h₂ := translated_ne hb hu
  rw [factor, w_div O h (mul_ne_zero h₁ h₂), w_mul O h₁ h₂, he, w_div O h hc]
  omega

end Solymosi.ProductGeom
