import Statement.Bounds.KernelPacking.CapacityData
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # The coordinate projection over every coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem mask_proj (T : Finset (Fin s)) : IsProjection (mask T) := by
  constructor
  · ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ T <;> simp [mask,hi]
    · simp [mask,h,Ne.symm h]
  · rw [mask,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem mask_entries (F : Coeff) (T : Finset (Fin s)) : Entries F (mask T) := by
  intro i j
  rw [mask,diagonal_apply]
  split_ifs <;> first | exact F.one | exact F.zero

theorem mask_rank (T : Finset (Fin s)) : (mask T).rank = T.card := by
  rw [mask,Matrix.rank_diagonal]
  simp

end BoundaryDomains.Bounds.Capacity
