import Statement.Bounds.KernelPacking.PackingData
import Theoretical.Foundations.Packing.ProjectionAngle

/-! # Moving adjoints and operator norm bounds on Euclidean columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem move (A : Square s) (u v : Vec s) :
    ⟪toEuclideanLin A u,v⟫_ℝ = ⟪u,toEuclideanLin Aᴴ v⟫_ℝ := by
  have hr (a b : Vec s) : ⟪a,b⟫_ℝ = RCLike.re ⟪a,b⟫_ℂ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  rw [hr,hr,← LinearMap.adjoint_inner_left,← toEuclideanLin_conjTranspose_eq_adjoint,conjTranspose_conjTranspose]

theorem act (A : Square s) (u : Vec s) : ‖toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := by
  exact A.l2_opNorm_mulVec u

theorem bound (hr : 0 ≤ r) (h : ∀ u : Vec s, ‖toEuclideanLin A u‖ ≤ r * ‖u‖) :
    ‖A‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  exact (toEuclideanLin A).toContinuousLinearMap.opNorm_le_bound hr h

theorem quadratic (A : Square s) (u v : Vec s) :
    ⟪u,toEuclideanLin A v⟫_ℝ ≤ ‖u‖ * (‖A‖ * ‖v‖) := by
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (act _ _) (norm_nonneg _))

theorem squares (A : Square s) (u : Vec s) :
    ⟪u,toEuclideanLin (Aᴴ*A) u⟫_ℝ = ‖toEuclideanLin A u‖ ^ 2 := by
  rw [Cycle.apply_twice,← move,real_inner_self_eq_norm_sq]

theorem act_sum [Fintype I] (C : I → Square s) (u : Vec s) :
    toEuclideanLin (∑ i, C i) u = ∑ i, toEuclideanLin (C i) u := by
  rw [map_sum,LinearMap.sum_apply]

theorem act_one (u : Vec s) : toEuclideanLin (1 : Square s) u = u := by
  exact DFunLike.congr_fun (toLpLin_one 2) u

theorem rank_image (A : Square s) : finrank ℂ (LinearMap.range (toEuclideanLin A)) = A.rank := by
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.rank_eq_finrank_range_toLin A _ _).symm

end BoundaryDomains.Bounds.Capacity
