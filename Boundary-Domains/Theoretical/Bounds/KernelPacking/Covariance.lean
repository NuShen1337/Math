import Theoretical.Bounds.KernelPacking.Operators
import Theoretical.Foundations.Tables.Compactness

/-! # Row covariance and its quadratic form -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem spread_positive [Fintype I] (C : I → Square s) : (spread C).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun i _ => posSemidef_self_mul_conjTranspose _

theorem spread_self [Fintype I] (C : I → Square s) (u : Vec s) :
    ⟪u,toEuclideanLin (spread C) u⟫_ℝ = ∑ i, ‖toEuclideanLin (C i)ᴴ u‖ ^ 2 := by
  rw [spread,act_sum,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  simpa using squares (C i)ᴴ u

theorem contract (hp : IsProjection P) (u : Vec s) : ‖toEuclideanLin P u‖ ≤ ‖u‖ := by
  exact (act _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le_one)

theorem compressed (hp : IsProjection P) (hc : ‖(1-P)*A*(1-P)‖ ≤ r)
    (hu : toEuclideanLin P u = 0) :
    ⟪u,toEuclideanLin A u⟫_ℝ ≤ r * ‖u‖ ^ 2 := by
  have hm : toEuclideanLin (1-P) u = u := by
    rw [map_sub,LinearMap.sub_apply,act_one,hu,sub_zero]
  have h := quadratic ((1-P)*A*(1-P)) u u
  rw [Cycle.apply_twice,hm,Cycle.apply_twice,real_inner_comm, move,
    conjTranspose_sub,conjTranspose_one,hp.hermitian,hm,real_inner_comm] at h
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)]

end BoundaryDomains.Bounds.Capacity
