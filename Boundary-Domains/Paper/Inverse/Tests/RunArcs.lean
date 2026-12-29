import Theoretical.Inverse.TestGraphs.ReferenceSigns
import Theoretical.Inverse.TestGraphs.Distinguished
import Theoretical.Inverse.Paths.Trajectory

/-! # The directed steps include constants and adjoints -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem transported_step (p : Row V) (x : Use p) :
    p.trail (tuple U) (p.copy x).dst = (U (p.var x)).val *
      p.trail (tuple U) (p.copy x).src := by
  have he := p.trail_step (tuple U) x.1
  rw [bare,p.source_var x] at he
  rw [Row.copy,Row.directed]
  split
  · rename_i h
    simp only [h,ite_true,tuple] at he
    change p.trail (tuple U) (p.before x.1) =
      (U (p.var x)).val * p.trail (tuple U) (p.axis x.1)
    have hv : (U (p.var x)).val * (U (p.var x)).valᴴ = 1 := (U (p.var x)).property.2
    rw [he,← Matrix.mul_assoc,hv,Matrix.one_mul]
  · rename_i h
    simp only [h] at he
    exact he

theorem fixed_step (p : Row V) (x : Step p) (h : ¬(source (p.letter x)).isSome) :
    p.trail (tuple U) (p.axis x) = p.trail (tuple U) (p.before x) := by
  have hn : source (p.letter x) = none := by simpa using h
  rw [p.trail_step,bare,hn]
  exact Matrix.one_mul _

theorem arc_obey (j : J) (x : Step (L j)) (w : Core L × Bool) (hw : w ∈ stepPorts L j x) :
    obey L U ((L j).trail (tuple U)) w := by
  rw [stepPorts] at hw
  split at hw
  · rename_i h
    rw [Finset.mem_singleton] at hw
    subst w
    rw [copy_port]
    exact transported_step U (L j) ⟨x,h⟩
  · rename_i hn
    exact cross_pos L U (fixed_step U _ _ hn) hw

theorem path_obey (j : J) (w : Core L × Bool) (hw : w ∈ contactsAt L (Wsite L j)) :
    obey L U ((L j).trail (tuple U)) w := by
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hw
  exact arc_obey L U j x w hx

end BoundaryDomains.Compiler
