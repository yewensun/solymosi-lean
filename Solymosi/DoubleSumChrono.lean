import ER.VertexGT

/-! At a slot of a separated sum, either shifted coordinate may be used
as a logarithmic parameter.  Choose the better of the two minors. -/

namespace Solymosi.DoubleSum
open ER ER.Program ER.DiscreteOrder MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m : ℕ}

theorem chronoAdd (g : Program a b m) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    {P : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E} {i : Fin m} {t : Bool}
    {x y A B : E} {wx wy : ℤ}
    (hpair : g.pairAt z i t = ![x,y]) (hx : Transcendental k x) (hy : Transcendental k y)
    (h₀ : aeval ![x,y] (pderiv 0 P) = A) (h₁ : aeval ![x,y] (pderiv 1 P) = B)
    (ha : A ≠ 0) (hb : B ≠ 0)
    (hcx : ∃ c : k, wx = w O (x - algebraMap k E c))
    (hcy : ∃ c : k, wy = w O (y - algebraMap k E c)) :
    g.ChronoAttained P z O t i (max (wx + w O A) (wy + w O B) - wx - wy) := by
  obtain ⟨c,rfl⟩ := hcx
  obtain ⟨d,rfl⟩ := hcy
  have hn : x - algebraMap k E c ≠ 0 :=
    sub_ne_zero.mpr (fun e => hx (e.symm ▸ isAlgebraic_algebraMap c))
  have hm : y - algebraMap k E d ≠ 0 :=
    sub_ne_zero.mpr (fun e => hy (e.symm ▸ isAlgebraic_algebraMap d))
  rcases le_total (w O (x - algebraMap k E c) + w O A)
      (w O (y - algebraMap k E d) + w O B) with h | h
  · refine ⟨X 0 - C c, ?_⟩
    simp only [chronoFactor,hpair,map_sub,pderiv_C,sub_zero,pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),map_zero,map_one,zero_mul,
      one_mul,aeval_X,aeval_C,Matrix.cons_val_zero,h₁]
    exact ⟨div_ne_zero hb hn,by rw [w_div O hb hn, max_eq_right h]; omega⟩
  · refine ⟨X 1 - C d, ?_⟩
    simp only [chronoFactor,hpair,map_sub,pderiv_C,sub_zero,pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),map_zero,map_one,zero_mul,
      one_mul,aeval_X,aeval_C,Matrix.cons_val_one,Matrix.cons_val_zero,h₀,zero_sub]
    exact ⟨div_ne_zero (neg_ne_zero.mpr ha) hm,by
      rw [w_div O (neg_ne_zero.mpr ha) hm, w_neg, max_eq_left h]
      omega⟩

end Solymosi.DoubleSum
