import Theoretical.Inverse.FieldFrames.FieldAxes
import Theoretical.Inverse.Forms.AmplifiedTables

/-! # Compatible coordinates after the common field amplification -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Factor

theorem field_coordinates {T : Table Axis d} (h : Clique T)
    (hf : ∀ i, Entries F (T i)) (hr : ∀ i, (T i).rank = m) :
    ∃ Z : Axes (d*copies F) (m*copies F), Orthogonal Z ∧ (∀ i, Entries F (Z i)) ∧
      ∀ i, spaces Z i = amplify (copies F) (T i) := by
  choose Z hZ hz he using fun i => basis_at_rank (h.proj i) (hf i) (hr i)
  refine ⟨Z,⟨fun i j => ?_⟩,hZ,he⟩
  split
  · subst j
    exact hz _
  · rename_i hn
    have hi : (Z i)ᴴ * amplify (copies F) (T i) = (Z i)ᴴ := by
      rw [← he,← Matrix.mul_assoc,hz,Matrix.one_mul]
    have hj : amplify (copies F) (T j) * Z j = Z j := by
      rw [← he,Matrix.mul_assoc,hz,Matrix.mul_one]
    calc
      _ = (Z i)ᴴ * (amplify (copies F) (T i) * amplify (copies F) (T j)) * Z j := by
        rw [← Matrix.mul_assoc,hi,Matrix.mul_assoc,hj]
      _ = 0 := by rw [← amplify_mul,h.orth i j hn,map_zero,Matrix.mul_zero,Matrix.zero_mul]

end BoundaryDomains.Compiler
