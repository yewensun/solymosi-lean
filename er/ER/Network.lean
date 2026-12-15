import ER.Paths
import ER.Boundary
import ER.Asymptotic
import ER.Key
import ER.Polynomial

/-!
A finite, explicit alternative to the entropy limit in Section 3.
The only arithmetic input is the statement of Uniform Bombieri--Lang.
The geometry needed from the paper is isolated in FiberData and NetworkData.
-/

namespace ER

open Finset UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

noncomputable def imageSize (F : Poly) (A B : Finset ℤ) : ℕ :=
  ((A ×ˢ B).image (fun p => table F p.1 p.2)).card

/-- A description of the boundary fibers and the exceptional sets.
'avoid' is a statement about all allowed histories, not a cardinality bound on them.
The bound on the number of possible boundary values comes from the type of 'boundary'. -/
structure FiberData {H : Type} (U : Set H) (n p σ : ℕ) where
  N : ℕ
  hσ : 1 ≤ σ
  hN : N ≤ σ
  boundary : H → Fin (n ^ (2 * p))
  coord : H → Fin N → ℂ
  X : Fin (n ^ (2 * p)) → Set (Fin N → ℂ)
  E : Fin (n ^ (2 * p)) → Set (Fin N → ℂ)
  equations : ∀ b, CutOutInWeight σ (X b)
  exceptional : ∀ b Z, Irred (X b) Z → CutOutInWeight (ack 23 (σ+1)) Z →
    (∀ e, ¬ Dominates e Z) → Z.Subsingleton ∨ Z ⊆ E b
  inject : Set.InjOn (fun t => (boundary t, coord t)) U
  avoid : ∀ t ∈ U, coord t ∈ X (boundary t) ∧ coord t ∉ E (boundary t) ∧
    ∀ i, ∃ a : ℤ, coord t i = (a : ℂ)

def FiberData.restrict {H : Type} {U V : Set H} {n p σ : ℕ} (g : FiberData U n p σ)
    (h : V ⊆ U) : FiberData V n p σ :=
  { g with inject := g.inject.mono h, avoid := fun t ht => g.avoid t (h ht) }

theorem FiberData.bound (u : UniformBombieriLang.Statement) {H : Type}
    {U : Finset H} {n p σ : ℕ} (g : FiberData (U : Set H) n p σ) :
    U.card ≤ n ^ (2 * p) * ack 23 (σ+1) := by
  have hc := count_boundary u g.hσ g.hN g.X g.E g.equations g.exceptional U
    g.boundary g.coord g.inject g.avoid
  exact hc.trans (Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp)))

/-- A schedule of pair replacements, with the untouched coordinates coded in W.
Each forbidden set may depend on the past and the current state. -/
structure NetworkData (F : Poly) (A B : Finset ℤ) (p m D σ : ℕ) where
  S : Type
  W : Type
  [fS : Fintype S]
  [dS : DecidableEq S]
  [fW : Fintype W]
  [dW : DecidableEq W]
  states : Fintype.card S = A.card ^ p
  initial : Finset S
  initial_loss : (Fintype.card S : ℝ) - initial.card ≤
    Fintype.card S * ((D : ℝ) / A.card)
  steps : List (Gate S (W × ℝ))
  count : steps.length = m
  pair : ∀ g ∈ steps, ∃ e : S ≃ W × (↥A × ↥B), g.key = gateKey e (table F)
  drop : ∀ g ∈ steps, ∀ h s, (g.banned h s).card ≤ D
  fibers : FiberData (paths steps initial : Set (List S)) A.card p σ



/- The finite inequality. It makes no assumption of independence across different times. -/
set_option maxHeartbeats 800000 in
theorem NetworkData.inequality (u : UniformBombieriLang.Statement)
    {F : Poly} {A B : Finset ℤ} {p m D σ : ℕ} (g : NetworkData F A B p m D σ)
    (hs : A.card = B.card) (hn : 0 < A.card) (α : ℝ) (ha : 0 < α) :
    1 ≤ (D : ℝ)/A.card + (m : ℝ) *
      ((imageSize F A B : ℝ) / ((A.card : ℝ)^2 * α) + (D : ℝ)*α) +
        (ack 23 (σ+1) : ℝ) * (A.card : ℝ)^p * α^m := by
  let := g.fS
  let := g.dS
  let := g.fW
  let := g.dW
  let n : ℝ := A.card
  let I : ℝ := imageSize F A B
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hs' : (Fintype.card g.S : ℝ) = n^p := by simp [n,g.states]
  have key : ∀ a ∈ g.steps, ((univ.image a.key).card : ℝ) ≤ n^p * I / n^2 := by
    intro a ha'
    obtain ⟨e, he⟩ := g.pair a ha'
    rw [he, le_div_iff₀ (by positivity : 0 < n^2), ← hs', sq]
    have h := gateKey_card e (table F)
    rw [← hs] at h
    dsimp [n, I, imageSize]
    exact_mod_cast h
  have hl := path_count g.steps D (n^p * I / n^2) α ha g.initial key g.drop
  rw [g.count, hs'] at hl
  have hi := g.initial_loss
  rw [hs'] at hi
  have hb : ((paths g.steps g.initial).card : ℝ) ≤ n^(2*p) * (ack 23 (σ+1) : ℝ) := by
    dsimp [n]
    exact_mod_cast g.fibers.bound u
  have h' := mul_le_mul_of_nonneg_right hb (pow_nonneg ha.le m)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n^p)
  rw [mul_one]
  calc
    n^p ≤ n^p * ((D : ℝ)/n) +
        m * (n^p * I / n^2 / α + n^p * ((D : ℝ)*α)) +
        n^(2*p) * (ack 23 (σ+1) : ℝ) * α ^ m := by
          change n^p - (g.initial.card : ℝ) ≤ n^p * ((D : ℝ)/n) at hi
          linarith only [hi, hl, h']
    _ = _ := by
      change _ = n^p * ((D : ℝ)/n + (m : ℝ) * (I / (n^2 * α) + (D : ℝ)*α) +
        (ack 23 (σ+1) : ℝ) * n^p * α^m)
      rw [two_mul, pow_add]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem network_threshold (u : UniformBombieriLang.Statement)
    (ε : ℝ) (hε : 0 < ε) (p m D σ : ℕ) (hpm : 2 * (p : ℝ) < m * ε) :
    ∃ n₀ : ℕ, ∀ (F : Poly) (A B : Finset ℤ), n₀ ≤ A.card → A.card = B.card →
      NetworkData F A B p m D σ →
      (A.card : ℝ) ^ (2 - ε) ≤ (imageSize F A B : ℝ) := by
  obtain ⟨n₀, h₀⟩ := threshold ε hε p m D (ack 23 (σ+1)) hpm
  refine ⟨n₀+1, ?_⟩
  intro F A B hn hs g
  by_contra! hI
  obtain ⟨α, ha, hlt⟩ := h₀ A.card (by omega) (imageSize F A B) hI
  exact (not_lt_of_ge (g.inequality u hs (by omega) α ha)) hlt

end ER
