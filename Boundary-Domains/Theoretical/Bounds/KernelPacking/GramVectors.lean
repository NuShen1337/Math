import Theoretical.Bounds.KernelPacking.ResidualBounds

/-! # Expansion of the stacked column norm -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem interchange [Fintype V] [Fintype I] [Fintype J] (f : V → I → J → ℝ) :
    (∑ i, ∑ j, ∑ h, f i j h) = ∑ h, ∑ i, ∑ j, f i j h := by
  rw [sum_comm (f := fun h i => ∑ j, f i j h)]
  exact sum_congr rfl fun i _ => sum_comm

theorem interchange_four [Fintype V] [Fintype I] [Fintype J] (f : V → I → J → J → ℝ) :
    (∑ i, ∑ j, ∑ h, ∑ l, f i j h l) = ∑ h, ∑ l, ∑ i, ∑ j, f i j h l := by
  rw [interchange]
  exact sum_congr rfl fun h _ => interchange (fun i j l => f i j h l)

theorem gram_vectors [Fintype V] (Z : Cells V b k s) (x : Fin k → Vec s) :
    (∑ i, ∑ j, ‖row Z x i j‖ ^ 2) =
    ∑ h, ∑ l, ⟪x h,toEuclideanLin (gram Z h l) (x l)⟫_ℝ := by
  simp only [row,← real_inner_self_eq_norm_sq,sum_inner,inner_sum,move,
    gram,act_sum,Cycle.apply_twice]
  conv_rhs => rw [sum_comm]
  exact interchange_four (fun i j h l => ⟪x l,toEuclideanLin (Z i (j,l))ᴴ
    (toEuclideanLin (Z i (j,h)) (x h))⟫_ℝ)

theorem gram_error [Fintype V] {Z : Cells V b k s} {x : Fin k → Vec s} (hL : IsProjection L)
    (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η) (hx : ∀ i, toEuclideanLin L (x i) = x i)
    (i j : Fin k) :
    (if i = j then ‖x i‖ ^ 2 else 0) - ⟪x i,toEuclideanLin (gram Z i j) (x j)⟫_ℝ ≤
      ‖x i‖ * (Real.sqrt η * ‖x j‖) := by
  have he := (neg_le_abs _).trans ((abs_real_inner_le_norm (x i)
    (toEuclideanLin (residue Z i j * L) (x j))).trans (mul_le_mul_of_nonneg_left
      ((act _ _).trans (mul_le_mul_of_nonneg_right (gram_norm hL ht h i j) (norm_nonneg _)))
        (norm_nonneg _)))
  rw [Cycle.apply_twice,hx,residue,map_sub,LinearMap.sub_apply,inner_sub_right,neg_sub] at he
  by_cases hij : i = j
  · subst j
    simpa only [ite_true,act_one,real_inner_self_eq_norm_sq] using he
  · simpa [hij] using he

end BoundaryDomains.Bounds.Capacity
