import Theoretical.Bounds.KernelPacking.RowCut
import Theoretical.Bounds.KernelPacking.GramTotal

/-! # The cut is injective on all copies of the spectral subspace -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem rows_injective [Fintype V] {Z : Cells V b k s} {x : Fin k → Vec s} {R : Table V s}
    (hL : IsProjection L) (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η)
    (hr : 0 ≤ r) (he : (Fintype.card V : ℝ)*b*r < 1-k*Real.sqrt η)
    (hR : ∀ i, IsProjection (R i))
    (hc : ∀ i, ‖(1-R i)*spread (part Z L i)*(1-R i)‖ ≤ r)
    (hx : ∀ i, toEuclideanLin L (x i) = x i)
    (hy : ∀ i j, toEuclideanLin (R i) (row Z x i j) = 0) (l : Fin k) : x l = 0 := by
  have hg := (gram_total hL ht h hx).trans (sum_le_sum fun i _ =>
    sum_le_sum fun j _ => cut_row hr hx i j (hR i) (hc i) (hy i j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
  apply energy_zero _ l
  by_contra! hx0
  linarith [mul_lt_mul_of_pos_right he hx0]

theorem fixed_range (hL : IsProjection L) (x : LinearMap.range (toEuclideanLin L)) :
    toEuclideanLin L x.val = x.val := by
  obtain ⟨z,hz⟩ := x.property
  rw [← hz,← Cycle.apply_twice,hL.idem]

end BoundaryDomains.Bounds.Capacity
