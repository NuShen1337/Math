import Theoretical.Bounds.KernelPacking.EnergyRows

/-! # The part removed by the spectral cut in each row -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem cut_row {Z : Cells V b k s} {x : Fin k → Vec s} (hr : 0 ≤ r)
    (hx : ∀ i, toEuclideanLin L (x i) = x i) (i : V) (j : Fin b) (hp : IsProjection P)
    (hc : ‖(1-P)*spread (part Z L i)*(1-P)‖ ≤ r)
    (hu : toEuclideanLin P (row Z x i j) = 0) :
    ‖row Z x i j‖ ^ 2 ≤ r * energy x := by
  let y := row Z x i j
  have hy : y = ∑ h, toEuclideanLin (part Z L i (j,h)) (x h) := by
    simp only [y,row,part,Cycle.apply_twice,hx]
  have h := (row_dual (fun h => part Z L i (j,h)) x hy).trans
    (mul_le_mul_of_nonneg_right ((row_subset _ y j).trans (compressed hp hc hu)) (energy_nonneg x))
  change ‖y‖ ^ 2 ≤ _
  by_cases h0 : ‖y‖ ^ 2 = 0
  · rw [h0]
    exact mul_nonneg hr (energy_nonneg _)
  · exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne (sq_nonneg ‖y‖) (Ne.symm h0))

end BoundaryDomains.Bounds.Capacity
