import Statement.Bounds.Flow.LiftData
import Theoretical.Foundations.Scales.ColumnPairs
import Theoretical.Foundations.Corners.CornerRead
import Theoretical.Bounds.Weights.GramLower

/-! # Orthogonal ambient inclusions and projections onto padded frames -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

theorem high_bottom (d : ℕ) (C : Block ℂ n k) : highRows (bottom d C) = 0 := by
  ext i j
  simp [bottom,highRows]

theorem low_bottom (d : ℕ) (C : Block ℂ n k) : lowRows (bottom d C) = C := by
  ext i j
  simp [bottom,lowRows]

theorem up_gram (n : ℕ) (A : Block ℂ d k) (B : Block ℂ d m) :
    (padRows n A)ᴴ * padRows n B = Aᴴ*B := by
  rw [split_gram,high_pad,high_pad,low_pad,low_pad,Matrix.mul_zero,add_zero]

theorem down_gram (d : ℕ) (C : Block ℂ n k) (D : Block ℂ n m) :
    (bottom d C)ᴴ * bottom d D = Cᴴ*D := by
  rw [split_gram,high_bottom,high_bottom,low_bottom,low_bottom,Matrix.mul_zero,zero_add]

theorem up_down (A : Block ℂ d k) (D : Block ℂ n m) :
    (padRows n A)ᴴ * bottom d D = 0 := by
  rw [split_gram,high_pad,high_bottom,low_pad,low_bottom]
  simp

theorem down_up (C : Block ℂ n k) (B : Block ℂ d m) :
    (bottom d C)ᴴ * padRows n B = 0 := by
  rw [split_gram,high_bottom,high_pad,low_bottom,low_pad]
  simp

theorem inc_iso (d n : ℕ) : (inc d n)ᴴ * inc d n = 1 := by
  rw [inc,up_gram,conjTranspose_one,Matrix.one_mul]

theorem inc_mul (n : ℕ) (A : Block ℂ d k) : inc d n * A = padRows n A := by
  ext i j
  cases i using Fin.addCases <;> simp [inc,padRows,Matrix.mul_apply,Matrix.one_apply]

theorem up_projection (n : ℕ) (A : Block ℂ d k) :
    padRows n A * (padRows n A)ᴴ = extend n (A*Aᴴ) := by
  rw [← inc_mul,conjTranspose_mul,extend,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

end BoundaryDomains.Bounds.Flow
