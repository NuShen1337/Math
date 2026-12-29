import Theoretical.Bounds.KernelPacking.GramVectors

/-! # A dimension-free estimate on the stacked map -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem scalar_sum_sq [Fintype I] (f : I → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f

theorem gram_total [Fintype V] {Z : Cells V b k s} {x : Fin k → Vec s} (hL : IsProjection L)
    (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η) (hx : ∀ i, toEuclideanLin L (x i) = x i) :
    (1-k*Real.sqrt η)*energy x ≤ ∑ i, ∑ j, ‖row Z x i j‖ ^ 2 := by
  have he := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => gram_error hL ht h hx i j))
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul] at he
  have hc := scalar_sum_sq (fun i => ‖x i‖)
  rw [Fintype.card_fin] at hc
  rw [gram_vectors,energy]
  linarith [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg η)]

end BoundaryDomains.Bounds.Capacity
