import Theoretical.Inverse.MatrixSlots.CompareSlots
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Every block of a slot witness is contractive -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open scoped MatrixOrder

theorem slot_contraction {X : SlotBox k d} (h : Xᴴ*X=zone (Square d) k l)
    (i j : Fin k) : ‖X i j‖ ≤ 1 := by
  have he : (X i j)ᴴ * X i j ≤ (1 : Square d) := by
    calc
      _ ≤ ∑ a, (X a j)ᴴ * X a j := single_le_sum
        (f:=fun a => (X a j)ᴴ * X a j)
        (fun a _ => (posSemidef_conjTranspose_mul_self _).nonneg) (mem_univ i)
      _ = (Xᴴ*X) j j := by simp only [mul_apply,conjTranspose_apply,star_eq_conjTranspose]
      _ ≤ 1 := by rw [h,zone,diagonal_apply_eq]; split <;> simp
  have ha := (CStarAlgebra.norm_le_iff_le_algebraMap _ (show (0:ℝ) ≤ 1 by norm_num)
    (posSemidef_conjTranspose_mul_self (X i j)).nonneg).mpr (by rw [map_one]; exact he)
  rw [l2_opNorm_conjTranspose_mul_self] at ha
  nlinarith

end BoundaryDomains.RankRing
