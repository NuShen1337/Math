import Statement.Inverse.ReaderWriter.QuadData
import Theoretical.Inverse.MatrixDimension.MatrixRange

/-! # A one-dimensional model for each of the four axes -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

open Matrix
open scoped Matrix ComplexOrder

theorem unit4_mul (i j k : Answer) : unit4 i j * unit4 j k = unit4 i k := by
  simp [unit4]

theorem unit4_zero (i j k l : Answer) (h : j ≠ k) : unit4 i j * unit4 k l = 0 := by
  apply Matrix.single_mul_single_of_ne
  exact index4.injective.ne h

theorem unit4_adj (i j : Answer) : (unit4 i j)ᴴ = unit4 j i := by
  simp [unit4]

theorem axis4_proj (i : Answer) : IsProjection (axis4 i) :=
  ⟨unit4_adj i i,unit4_mul i i i⟩

theorem axis4_rank (i : Answer) : (axis4 i).rank = 1 := by
  apply Nat.cast_injective (R:=ℂ)
  rw [← (axis4_proj i).trace_eq_rank,axis4,unit4,trace_single_eq_same,Nat.cast_one]

theorem axis4_map (i j : Answer) : AxisMap (axis4 i) (axis4 j) (unit4 j i) :=
  ⟨by rw [unit4_adj,unit4_mul]; rfl,by rw [unit4_adj,unit4_mul]; rfl,
    unit4_mul j i i,unit4_mul j j i⟩

theorem axis4_row : Resolution (total axis4) axis4 :=
  ⟨axis4_proj,fun i j => unit4_zero i i j j,rfl⟩

end BoundaryDomains.Free
