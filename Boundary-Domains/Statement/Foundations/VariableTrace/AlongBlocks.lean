import Statement.Foundations.VariableTrace.AlongOrders
import Statement.Inverse.Compiler.AxisData

/-! # Matrix blocks on the eleven recovered axes -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Matrix Compiler
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ}

abbrev expanded (m : ℕ → ℕ) (i : ℕ) := 11*m i

/-- entry a b sends axis b to axis a and annihilates the other ten axes. -/
def entry {Z : ∀ i, Axes (expanded m i) (m i)} (hz : ∀ i, Orthogonal (Z i))
    (a b : Axis) (A : Family m) : Family (expanded m) := by
  refine ⟨fun i => axisMap (Z i) b a (A.val i),?_⟩
  obtain ⟨c,hc⟩ := A.property
  refine ⟨c,fun i => ?_⟩
  have hu : ‖(1 : Square (m i))‖ ≤ 1 := by
    by_cases h : m i = 0
    · rw [h,Subsingleton.elim (1 : Square 0) 0,norm_zero]
      exact zero_le_one
    · let : NeZero (m i) := ⟨h⟩
      exact le_of_eq norm_one
  have hb (j : Axis) : ‖Z i j‖ ≤ 1 := by
    have he := l2_opNorm_conjTranspose_mul_self (Z i j)
    rw [(hz i).gram,ite_eq_left rfl] at he
    nlinarith
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (by rw [l2_opNorm_conjTranspose]; exact hb b)).trans ?_)
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hb a)).trans (hc i))

/-- The quotient-block identity proves independence of the chosen representative. -/
def insert {Z : ∀ i, Axes (expanded m i) (m i)} (hz : ∀ i, Orthogonal (Z i))
    (a b : Axis) {ω : Filter ℕ} (X : Product m ω) : Product (expanded m) ω :=
  quotient ω (entry hz a b (Quotient.out X))

end BoundaryDomains.Along
