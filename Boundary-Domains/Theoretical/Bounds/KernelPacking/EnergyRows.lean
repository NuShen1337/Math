import Theoretical.Bounds.KernelPacking.Covariance

/-! # Restriction to a single copy cannot increase the row energy -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem row_subset (C : Slot b k → Square s) (u : Vec s) (j : Fin b) :
    (∑ h, ‖toEuclideanLin (C (j,h))ᴴ u‖ ^ 2) ≤ ⟪u,toEuclideanLin (spread C) u⟫_ℝ := by
  rw [spread_self,Fintype.sum_prod_type]
  exact single_le_sum (f := fun i => ∑ h, ‖toEuclideanLin (C (i,h))ᴴ u‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ j)

theorem energy_nonneg [Fintype I] (x : I → Vec s) : 0 ≤ energy x := by
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero [Fintype I] {x : I → Vec s} (he : energy x ≤ 0) (i : I) : x i = 0 := by
  have h := (single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans he
  exact norm_le_zero_iff.mp (by nlinarith)

theorem row_dual [Fintype I] (C : I → Square s) (x : I → Vec s)
    (hu : u = ∑ h, toEuclideanLin (C h) (x h)) :
    (‖u‖ ^ 2) ^ 2 ≤ (∑ h, ‖toEuclideanLin (C h)ᴴ u‖ ^ 2) * energy x := by
  have he : ‖u‖ ^ 2 ≤ ∑ h, ‖toEuclideanLin (C h)ᴴ u‖ * ‖x h‖ := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = ⟪∑ h, toEuclideanLin (C h) (x h),u⟫_ℝ := congrArg (fun z => ⟪z,u⟫_ℝ) hu
      _ ≤ _ := by
        rw [sum_inner]
        exact sum_le_sum fun i _ => by rw [move,real_inner_comm];exact real_inner_le_norm _ _
  exact (pow_le_pow_left₀ (sq_nonneg _) he 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun h => ‖toEuclideanLin (C h)ᴴ u‖) (fun h => ‖x h‖))

end BoundaryDomains.Bounds.Capacity
