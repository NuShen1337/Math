import Theoretical.Inverse.Repair.Synthesis
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Filling the missing rank at a fixed answer -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

theorem complement_proj (h : Clique P) : IsProjection (1 - ∑ i, P i) := by
  exact (projection_one d).diff h.projection (Matrix.one_mul _)

theorem complement_size (h : Clique P) : (1 - ∑ i, P i).rank + totalRank P = d := by
  rw [← h.rank_total,add_comm]
  exact Residual.complement_rank h.projection

theorem complement_left (h : Clique P) (i : Axis) : (1 - ∑ j, P j)*P i = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,h.left,sub_self]

theorem complement_right (h : Clique P) (i : Axis) : P i*(1 - ∑ j, P j) = 0 := by
  have he := congrArg Matrix.conjTranspose (complement_left h i)
  rwa [conjTranspose_mul,(h.proj _).hermitian,(complement_proj h).hermitian,
    conjTranspose_zero] at he

theorem complete_clique (h : Clique P) (k : Axis) : Clique (completeAt P k) := by
  constructor
  · intro i
    rw [completeAt]
    split
    · constructor
      · rw [conjTranspose_add,(h.proj _).hermitian,(complement_proj h).hermitian]
      · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,(h.proj _).idem,
          (complement_proj h).idem,complement_left h,complement_right h,add_zero,zero_add]
    · exact h.proj _
  · intro i j hij
    rw [completeAt,completeAt]
    split <;> split
    · exact (hij (by subst i j; rfl)).elim
    · rw [Matrix.add_mul,complement_left h,h.orth _ _ hij,add_zero]
    · rw [Matrix.mul_add,complement_right h,h.orth _ _ hij,add_zero]
    · exact h.orth _ _ hij

theorem complete_sum (P : Table Axis d) (k : Axis) : ∑ i, completeAt P k i = 1 := by
  have he (i : Axis) : completeAt P k i = P i + if i = k then (1 - ∑ j, P j) else 0 := by
    rw [completeAt]
    split <;> simp
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_sub_cancel]

end BoundaryDomains.Compiler
