import Theoretical.Bounds.KernelPacking.SquareBudget

/-! # Separate bounds on the Gram and edge errors -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem gram_norm [Fintype V] {Z : Cells V b k s} (hL : IsProjection L)
    (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η) (i j : Fin k) :
    ‖residue Z i j * L‖ ≤ Real.sqrt η := by
  refine residual_bound (fun u => ?_) hL ht h
  rw [budget]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  exact single_le_sum (f := fun l => ‖toEuclideanLin (residue Z i l) u‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ j)

theorem cross_norm [Fintype V] {Z : Cells V b k s} (hL : IsProjection L)
    (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η) (e : Edge G) (i j : Slot b k) :
    ‖cross Z e i j * L‖ ≤ Real.sqrt η := by
  refine residual_bound (fun u => ?_) hL ht h
  rw [budget]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ e))
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  exact single_le_sum (f := fun l => ‖toEuclideanLin (cross Z e i l) u‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ j)

end BoundaryDomains.Bounds.Capacity
