import Theoretical.Inverse.TestGraphs.ReferenceSigns
import Theoretical.Inverse.Paths.FinalSigns

/-! # Relative signs on the output axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem signs_obey (j : J) (w : Core L × Bool) (hw : w ∈ contactsAt L (Tsite L j)) :
    obey L U ((L j).signs m) w := by
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hw
  exact cross_sign L U ((L j).sign_link (L j).start a) ha

end BoundaryDomains.Compiler
