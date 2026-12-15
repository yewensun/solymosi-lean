import ER.AltCenters
import ER.AltTaylor

/-!
# A single normalized family for an alternating chain

The changes of coordinate at a vertex must agree in the two adjacent
gates. We use the common scales and weights from the backward recursion
before choosing the individual polynomial deformations.
-/

namespace ER.Separated

open MvPolynomial

theorem alternating_family {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {F : Biv k} (h : MovingFactor F) (h' : MovingFactor (flip F)) (L : ℕ) :
    ∃ (c s : ℕ → k) (w r : ℕ → ℕ) (P : ℕ → MvPolynomial (Fin 2) (Polynomial k)),
      (∀ i, s i ≠ 0) ∧ ∀ i < L, 2 ≤ r i ∧
      MvPolynomial.map (Polynomial.evalRingHom (0:k)) (P i) = X 0 + X 1 ^ r i ∧
      ∀ (E : Type) [Field E] [Algebra k E] (t A U B V : E), t ≠ 0 →
        eval ![A,U] ((P i).map (Polynomial.aeval t).toRingHom) =
          eval ![B,V] ((P i).map (Polynomial.aeval t).toRingHom) →
        aeval ![algebraMap k E (c i) + algebraMap k E (s i)*t^(w i)*A,
          algebraMap k E (c (i+1)) + algebraMap k E (s (i+1))*t^(w (i+1))*U]
          (if i % 2 = 0 then F else flip F) =
        aeval ![algebraMap k E (c i) + algebraMap k E (s i)*t^(w i)*B,
          algebraMap k E (c (i+1)) + algebraMap k E (s (i+1))*t^(w (i+1))*V]
          (if i % 2 = 0 then F else flip F) := by
  classical
  obtain ⟨c,s,w,r,hs,hw,hr⟩ := alternating_scales h h' L
  have hp (i : ℕ) (hi : i < L) :=
    alt_taylor (hr i hi).1 (hw (i+1)) (hs i) (hs (i+1))
      (hr i hi).2.2.1 (hr i hi).2.2.2.1 (hr i hi).2.2.2.2
  choose! P hp using hp
  refine ⟨c,s,w,r,P,hs,?_⟩
  intro i hi
  rw [(hr i hi).2.1]
  exact ⟨(hr i hi).1,hp i hi⟩

end ER.Separated
