import Theoretical.Inverse.Rectangular.CornerTrace

/-! # Restricting the support and its cuts to the domain of a rectangular matrix -/

noncomputable section
namespace BoundaryDomains.RankRing

open scoped Classical

open Matrix Finset Tracial

variable {I J R : Type} [Ring R] [StarRing R] [Fintype I] [Fintype J]

theorem corner_supports (X : Matrix I J R) {S : Matrix (I ⊕ J) (I ⊕ J) R}
    (hs : IsStarProjection S)
    (hx : fromBlocks 0 X 0 0 * S = fromBlocks 0 X 0 0)
    (hk : ∀ Y : Matrix (I ⊕ J) (I ⊕ J) R, fromBlocks 0 X 0 0 * Y = 0 → S*Y = 0) :
    ∃ P : Matrix J J R, Supports X P ∧ S = fromBlocks 0 0 0 P := by
  obtain ⟨P,hP,hS⟩ := lower_corner hs (hk _ (by simp [fromBlocks_multiply]))
  subst S
  rw [fromBlocks_multiply,fromBlocks_inj] at hx
  refine ⟨P,⟨hP,by simpa using hx.2.1,?_⟩,rfl⟩
  intro Y hY
  have hm := hk (fromBlocks 0 0 0 Y) (by simp [fromBlocks_multiply,hY])
  rw [fromBlocks_multiply] at hm
  simpa using (fromBlocks_inj.mp (hm.trans fromBlocks_zero.symm)).2.2.2

theorem corner_cut (X : Matrix I J R) {Z : Matrix (I ⊕ J) (I ⊕ J) R}
    (h : IsStarProjection (Z * fromBlocks 0 X 0 0)) :
    ∃ Y : Matrix J I R, Proj (Y*X) ∧
      Z * fromBlocks 0 X 0 0 = fromBlocks 0 0 0 (Y*X) := by
  obtain ⟨P,hP,hz⟩ := lower_corner h (by rw [Matrix.mul_assoc];simp [fromBlocks_multiply])
  obtain ⟨A,B,C,D,rfl⟩ := blocks_exist Z
  have he := hz
  rw [fromBlocks_multiply,fromBlocks_inj] at he
  have hc : C*X = P := by simpa using he.2.2.2
  subst P
  exact ⟨C,hP,hz⟩

end BoundaryDomains.RankRing
