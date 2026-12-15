import ER.NF.Outer

/-!
# Exchanging the two coordinates of a complex polynomial
-/

namespace ER.NF

theorem swapPoly_swapPoly (F : Poly) : swapPoly (swapPoly F) = F :=
  flipOver_flipOver F

theorem degree_swap (F : Poly) : (swapPoly F).totalDegree = F.totalDegree :=
  flipOver_totalDegree F

theorem eval_swap (F : Poly) (x y : ℂ) :
    MvPolynomial.eval ![x,y] (swapPoly F) = MvPolynomial.eval ![y,x] F :=
  eval_flipOver F x y

theorem table_swap (F : Poly) (x y : ℂ) : table (swapPoly F) x y = table F y x :=
  eval_swap F x y

theorem imageSize_swap (F : Poly) (A B : Finset ℂ) :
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

theorem special_swap (F : Poly) : Special (swapPoly F) ↔ Special F := by
  constructor
  · intro h
    rw [← swapPoly_swapPoly F]
    exact SpecialOver.flip h
  · exact SpecialOver.flip

theorem indecomp_swap (F : Poly) : Indecomp (swapPoly F) ↔ Indecomp F := by
  constructor
  · intro h
    rw [← swapPoly_swapPoly F]
    exact IndecompOver.flip h
  · exact IndecompOver.flip

end ER.NF
