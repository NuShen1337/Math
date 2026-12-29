import Theoretical.Inverse.TestGraphs.ReferenceSigns

/-! # All three relations in a reference triangle -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem triangle_obey (u : Triangle) (w : Core L × Bool)
    (hw : w ∈ contactsAt L (.inl u)) :
    obey L U (three u m) w := by
  rw [contactsAt] at hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  rw [reference_positive]
  simp only [Triangle.refs,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;>
    simp [three,Triangle.support,Triangle.rootA,Triangle.rootB,Triangle.first,Triangle.second]

end BoundaryDomains.Compiler
