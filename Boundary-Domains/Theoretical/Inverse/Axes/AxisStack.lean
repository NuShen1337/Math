import Theoretical.Inverse.Axes.AxisFrame

/-! # Block expansion and the matrix of inner products -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem Orthogonal.coord_stack (h : Orthogonal Z) (X : Axis → Block ℂ m n) (i : Axis) :
    coord Z (stack Z X) i = X i := by
  rw [coord,stack,Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,h.iso,Matrix.one_mul]
  · intro j _ hn
    rw [← Matrix.mul_assoc,h.gram,ite_eq_right (Ne.symm hn),Matrix.zero_mul]
  · simp

theorem stack_coord {Z : Axes (11*m) m} (h : Orthogonal Z) (X : Block ℂ (11*m) n) :
    stack Z (coord Z X) = X := by
  simp only [stack,coord,← Matrix.mul_assoc,← Matrix.sum_mul]
  change (∑ i, spaces Z i)*X = X
  rw [h.cover,Matrix.one_mul]

theorem stack_product (h : Orthogonal Z) (X : Axis → Block ℂ m n) (Y : Axis → Block ℂ m k) :
    (stack Z X)ᴴ * stack Z Y = ∑ i, (X i)ᴴ * Y i := by
  have h' (i) : (Z i * X i)ᴴ * stack Z Y = (X i)ᴴ * Y i := by
    rw [conjTranspose_mul,Matrix.mul_assoc]
    exact congrArg ((X i)ᴴ * ·) (h.coord_stack Y i)
  calc
    _ = (∑ i, Z i * X i)ᴴ * stack Z Y := rfl
    _ = _ := by rw [conjTranspose_sum,Matrix.sum_mul]; exact Finset.sum_congr rfl fun i _ => h' i

theorem coord_product {Z : Axes (11*m) m} (h : Orthogonal Z)
    (X : Block ℂ (11*m) n) (Y : Block ℂ (11*m) k) :
    ∑ i, (coord Z X i)ᴴ * coord Z Y i = Xᴴ * Y := by
  rw [← stack_product h,stack_coord h,stack_coord h]

theorem Orthogonal.axis_unitary (h : Orthogonal Z) (i j : Axis) (U : Forms.Frame m) :
    AxisMap (spaces Z i) (spaces Z j) (axisMap Z i j U.val) := by
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have hv : U.val * U.valᴴ = 1 := U.property.2
  simp only [axisMap,spaces,plane]
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Z j)ᴴ,h.iso,Matrix.one_mul,← Matrix.mul_assoc U.valᴴ,hu,Matrix.one_mul]
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Z i)ᴴ,h.iso,Matrix.one_mul,← Matrix.mul_assoc U.val,hv,Matrix.one_mul]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (Z i)ᴴ,h.iso,Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Z j)ᴴ,h.iso,Matrix.one_mul]

end BoundaryDomains.Compiler
