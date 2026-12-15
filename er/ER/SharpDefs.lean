import ER.Network

/-! The exact quadratic endpoint for the polynomial X² + XY. -/
namespace ER.Sharp

open Finset MvPolynomial

noncomputable def poly : Poly := X 0 * (X 0 + X 1)

def interval (N : ℕ) : Finset ℤ := (range N).image fun x : ℕ => (x : ℤ)

def products (L : ℕ) : Finset ℕ :=
  ((range L) ×ˢ (range L)).image fun p => p.1 * p.2

noncomputable def hit (p x : ℕ) : ℝ := if p ∣ x then 1 else 0

noncomputable def weight (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p : ℝ)⁻¹

noncomputable def score (S : Finset ℕ) (x : ℕ) : ℝ := ∑ p ∈ S, hit p x

noncomputable def shared (S : Finset ℕ) (x y : ℕ) : ℝ := ∑ p ∈ S, hit p x * hit p y

structure Sample (S : Finset ℕ) (K L : ℕ) : Prop where
  pos : 0 < K
  large : (K : ℝ) ≤ weight S
  prime : ∀ p ∈ S, Nat.Prime p
  lower : ∀ p ∈ S, K ≤ p
  divides : ∀ p ∈ S, p ∣ L

end ER.Sharp
