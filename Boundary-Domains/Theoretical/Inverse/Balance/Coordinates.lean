import Theoretical.Inverse.Axes.AxisFrame
import Theoretical.Foundations.Reader.AxisBases

/-! # Orthonormal bases for a frame of equal ranks -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem coordinates_of_frame {T : Table Axis d} (h : Clique T)
    (hr : ∀ i, (T i).rank = m) : ∃ Z : Axes d m, Orthogonal Z ∧ spaces Z = T := by
  choose Z hz he using fun i => axis_basis (h.proj i) (hr i)
  refine ⟨Z,⟨fun i j => ?_⟩,funext he⟩
  split
  · subst j
    exact hz _
  · rename_i hn
    have hi : (Z i)ᴴ * T i = (Z i)ᴴ := by
      rw [← he,← Matrix.mul_assoc,hz,Matrix.one_mul]
    have hj : T j * Z j = Z j := by
      rw [← he,Matrix.mul_assoc,hz,Matrix.mul_one]
    calc
      _ = (Z i)ᴴ * (T i * T j) * Z j := by
        rw [← Matrix.mul_assoc,hi,Matrix.mul_assoc,hj]
      _ = 0 := by rw [h.orth i j hn,Matrix.mul_zero,Matrix.zero_mul]

end BoundaryDomains.Compiler
