import Statement.Foundations.VariableTrace.AlongBlocks
import Theoretical.Inverse.Axes.AxisFrame

/-! # Matrix units and their normalized square errors -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Matrix Compiler Program
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {Z : Axes (11*d) d}

theorem axis_star (Z : Axes (11*d) d) (a b : Axis) (X : Square d) :
    (axisMap Z b a X)ᴴ = axisMap Z a b Xᴴ := by
  simp only [axisMap,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem axis_multiply (hz : Orthogonal Z) (a b c : Axis) (X Y : Square d) :
    axisMap Z b a X * axisMap Z c b Y = axisMap Z c a (X*Y) := by
  simp only [axisMap,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Z b)ᴴ,hz.iso,Matrix.one_mul]

theorem axis_trace (hz : Orthogonal Z) (a : Axis) (X : Square d) :
    (axisMap Z a a X).trace = X.trace := by
  rw [axisMap,trace_mul_comm,← Matrix.mul_assoc,hz.iso,Matrix.one_mul]

theorem axis_error (hz : Orthogonal Z) (a b : Axis) (X : Square d) :
    hsSquare (axisMap Z b a X) = hsSquare X / 11 := by
  rw [hsSquare,axis_star,axis_multiply hz,axis_trace hz,hsSquare,
    Nat.cast_mul,Nat.cast_ofNat,div_div,mul_comm (d:ℝ)]

variable {m : ℕ → ℕ} {Y : ∀ i, Axes (expanded m i) (m i)}

theorem entry_at (hz : ∀ i, Orthogonal (Y i)) (a b : Axis) (A : Family m) (i : ℕ) :
    (entry hz a b A).val i = axisMap (Y i) b a (A.val i) := by
  rfl

theorem entry_sub (hz : ∀ i, Orthogonal (Y i)) (a b : Axis) (A B : Family m) :
    entry hz a b (A-B) = entry hz a b A - entry hz a b B := by
  apply Subtype.ext
  funext i
  change axisMap (Y i) b a (A.val i - B.val i) =
    axisMap (Y i) b a (A.val i) - axisMap (Y i) b a (B.val i)
  rw [axisMap,Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem entry_star (hz : ∀ i, Orthogonal (Y i)) (a b : Axis) (A : Family m) :
    star (entry hz a b A) = entry hz b a (star A) := by
  exact Subtype.ext (funext fun i => axis_star (Y i) a b (A.val i))

theorem entry_multiply (hz : ∀ i, Orthogonal (Y i)) (a b c : Axis) (A B : Family m) :
    entry hz a b A * entry hz b c B = entry hz a c (A*B) := by
  exact Subtype.ext (funext fun i => axis_multiply (hz i) a b c (A.val i) (B.val i))

theorem entry_off (hz : ∀ i, Orthogonal (Y i)) (a b c d : Axis) (h : b ≠ c) (A B : Family m) :
    entry hz a b A * entry hz c d B = 0 := by
  apply Subtype.ext
  funext i
  change axisMap (Y i) b a (A.val i) * axisMap (Y i) d c (B.val i) = 0
  simp only [axisMap,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Y i b)ᴴ,(hz i).gram,ite_eq_right h,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.mul_zero]

end BoundaryDomains.Along
