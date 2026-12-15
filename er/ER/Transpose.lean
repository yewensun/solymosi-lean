import ER.Network
import ER.Outer

namespace ER

noncomputable def swapPoly (F : Poly) : Poly :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F

theorem swapPoly_swapPoly (F : Poly) : swapPoly (swapPoly F) = F := by
  have h : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id :=
    funext (Equiv.swap_apply_self _ _)
  unfold swapPoly
  rw [MvPolynomial.rename_rename, h, MvPolynomial.rename_id]
  rfl

theorem degree_swap (F : Poly) : (swapPoly F).totalDegree = F.totalDegree := by
  exact MvPolynomial.totalDegree_renameEquiv (Equiv.swap (0 : Fin 2) 1) F

theorem eval_swap (F : Poly) (x y : ℝ) :
    MvPolynomial.eval ![x,y] (swapPoly F) = MvPolynomial.eval ![y,x] F := by
  have h : ![x,y] ∘ (Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  rw [swapPoly, MvPolynomial.eval_rename, h]

theorem table_swap (F : Poly) (x y : ℤ) : table (swapPoly F) x y = table F y x :=
  eval_swap F x y

theorem imageSize_swap (F : Poly) (A B : Finset ℤ) :
    imageSize (swapPoly F) B A = imageSize F A B := by
  unfold imageSize
  apply congrArg Finset.card
  ext z
  simp only [Finset.mem_image, Finset.mem_product, table_swap]
  constructor
  · rintro ⟨⟨y,x⟩, ⟨hy,hx⟩, he⟩
    exact ⟨(x,y), ⟨hx,hy⟩, he⟩
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, he⟩
    exact ⟨(y,x), ⟨hy,hx⟩, he⟩

private theorem swap_special_of_special {F : Poly} (h : Special F) : Special (swapPoly F) := by
  rcases h with ⟨P, U, V, hp⟩ | ⟨P, U, V, hp⟩
  · exact Or.inl ⟨P, V, U, fun x y => by rw [eval_swap, hp, add_comm]⟩
  · exact Or.inr ⟨P, V, U, fun x y => by rw [eval_swap, hp, mul_comm]⟩

theorem special_swap (F : Poly) : Special (swapPoly F) ↔ Special F := by
  refine ⟨?_, swap_special_of_special⟩
  intro h
  simpa only [swapPoly_swapPoly] using swap_special_of_special h

private theorem swap_indecomp_of_indecomp {F : Poly} (h : Indecomp F) :
    Indecomp (swapPoly F) := by
  rintro ⟨G, P, hp, he⟩
  apply h
  refine ⟨swapPoly G, P, hp, ?_⟩
  have h' := congrArg swapPoly he
  rw [swapPoly_swapPoly] at h'
  exact h'.trans (Polynomial.aeval_algHom_apply
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) G P).symm

theorem indecomp_swap (F : Poly) : Indecomp (swapPoly F) ↔ Indecomp F := by
  refine ⟨?_, swap_indecomp_of_indecomp⟩
  intro h
  simpa only [swapPoly_swapPoly] using swap_indecomp_of_indecomp h

end ER
