import Theoretical.Bounds.KernelPacking.Operators
import Theoretical.Foundations.Tables.Compactness

/-! # A bound on the sum of squares controls each residual -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem budget [Fintype V] (G : V → V → Prop) (Z : Cells V b k s) (u : Vec s) :
    ⟪u,toEuclideanLin (defect G Z) u⟫_ℝ =
    (∑ h, ∑ l, ‖toEuclideanLin (residue Z h l) u‖ ^ 2) +
    ∑ e : Edge G, ∑ i, ∑ j, ‖toEuclideanLin (cross Z e i j) u‖ ^ 2 := by
  simp only [defect,map_add,LinearMap.add_apply,inner_add_right,act_sum,inner_sum,squares]

theorem residual_bound (hA : ∀ u : Vec s, ‖toEuclideanLin A u‖ ^ 2 ≤
    ⟪u,toEuclideanLin B u⟫_ℝ) (hL : IsProjection L) (ht : 0 ≤ η)
    (h : ‖B * L‖ ≤ η) : ‖A * L‖ ≤ Real.sqrt η := by
  apply bound (Real.sqrt_nonneg _)
  intro u
  have he := hA (toEuclideanLin L u)
  rw [← Cycle.apply_twice,← Cycle.apply_twice] at he
  have hb : ‖toEuclideanLin L u‖ ≤ ‖u‖ :=
    (act _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hL.norm_le_one)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht,pow_two ‖u‖,mul_left_comm]
  exact he.trans ((quadratic _ _ _).trans (mul_le_mul hb
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by positivity) (by positivity)))

end BoundaryDomains.Bounds.Capacity
