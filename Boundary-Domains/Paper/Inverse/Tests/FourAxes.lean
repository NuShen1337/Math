import Theoretical.Inverse.TestGraphs.ReferenceSigns
import Theoretical.Inverse.TestGraphs.ColumnGram

/-! # A single assignment serves every transported occurrence -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem copy_obey (x : Copies L) (w : Core L × Bool) (hw : w ∈ copyPorts L x) :
    obey L U (four (L x.1) x.2 U) w := by
  rcases x with ⟨j,x⟩
  obtain ⟨h₁,h₂,hs,ht⟩ := four_values U (L j) x
  simp only [copyPorts,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with ((rfl|rfl)|h)|h
  · rw [variable_port,h₁,h₂,Matrix.mul_one]
  · rw [copy_port,hs,ht,Matrix.mul_one]
  · exact cross_pos L U (hs.trans h₁.symm) h
  · exact cross_pos L U (ht.trans h₂.symm) h

end BoundaryDomains.Compiler
