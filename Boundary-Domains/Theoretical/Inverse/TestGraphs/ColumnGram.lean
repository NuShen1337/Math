import Statement.Inverse.TestGraphs.ColumnData
import Theoretical.Inverse.TestGraphs.Distinguished
import Theoretical.Inverse.Paths.FinalSigns

/-! # Each occupied coordinate is unitary and all other coordinates vanish -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem four_values (p : Row V) (x : Use p) :
    four p x U 1 = 1 ∧ four p x U 2 = (U (p.var x)).val ∧
    four p x U (p.copy x).src = 1 ∧ four p x U (p.copy x).dst = (U (p.var x)).val := by
  obtain ⟨_,h₂,h₁,_⟩ := p.free x
  have hn : (1 : Axis) ≠ 2 := by decide
  simp [four,Row.copySupport,h₁.symm,h₂,hn,(p.copy x).distinct]

theorem supports_nonempty (u : Trial L) : (trialSupport L u).Nonempty := by
  rcases u with u|x|⟨j,_|_⟩
  · exact ⟨0,by simp [trialSupport,Triangle.support]⟩
  · exact ⟨1,by simp [trialSupport,Row.copySupport]⟩
  · exact (L j).path_nonempty
  · exact (L j).ends_nonempty

theorem supports_unitary (u : Trial L) (i : Axis) (hi : i ∈ trialSupport L u) :
    script L U u i ∈ unitary (Square m) := by
  rcases u with u|x|⟨j,_|_⟩
  · rw [trialSupport] at hi
    rw [script,three,ite_eq_left hi]
    exact one_mem _
  · rw [trialSupport] at hi
    rw [script,four,ite_eq_left hi]
    split
    · exact (U _).property
    · exact one_mem _
  · exact (L j).trail_unitary (F := .complex)
      (X := tuple U) (fun v => ⟨(U v).property,fun _ _ => trivial⟩) hi
  · exact (L j).signs_unitary hi

theorem supports_zero (u : Trial L) (i : Axis) (hi : i ∉ trialSupport L u) :
    script L U u i = 0 := by
  rcases u with u|x|⟨j,_|_⟩
  · rw [trialSupport] at hi
    rw [script,three,ite_eq_right hi]
  · rw [trialSupport] at hi
    rw [script,four,ite_eq_right hi]
  · exact (L j).trail_off _ i hi
  · exact (L j).signs_off i hi

end BoundaryDomains.Compiler
