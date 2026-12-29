import Theoretical.Bounds.KernelPacking.ResidualBounds

/-! # The edge test restricted to the retained input space -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem part_cross [Fintype V] {Z : Cells V b k s} (hL : IsProjection L)
    (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η) {i j : V} (he : G i j) (a c : Slot b k) :
    ‖(part Z L i a)ᴴ * part Z L j c‖ ≤ Real.sqrt η := by
  rw [part,part,conjTranspose_mul,hL.hermitian,mul_assoc,← mul_assoc (Z i a)ᴴ]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL.norm_le_one).trans
    (cross_norm hL ht h ⟨(i,j),he⟩ a c))

end BoundaryDomains.Bounds.Capacity
