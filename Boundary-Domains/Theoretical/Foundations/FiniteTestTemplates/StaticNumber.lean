import Statement.Foundations.FiniteTestTemplates.RenameRows

/-! # Only the lengths of the words determine the axis numbers -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem same_order (a b : Fin k → ℕ) (h : ∀ i, a i = b i)
    (x : Σ i, Fin (a i)) :
    orderIn b ((Equiv.sigmaCongrRight (fun i => finCongr (h i))) x) = orderIn a x := by
  have he := funext h
  subst b
  rfl

theorem same_number (r : Row V) (f : V → W) (x : Step r) :
    (renamed r f).number (steps r f x) = r.number x := by
  apply Fin.ext
  exact same_order (fun i => (r.word i).length)
    (fun i => ((renamed r f).word i).length) (fun i => (List.length_map (as := r.word i) (Atom.rename f)).symm) x

theorem same_axis (r : Row V) (f : V → W) (x : Step r) :
    (renamed r f).axis (steps r f x) = r.axis x := by
  rw [Row.axis,same_number,Row.axis]

theorem same_prev (r : Row V) (f : V → W) (x : Step r) :
    (renamed r f).prev (steps r f x) = (r.prev x).map (steps r f) := by
  obtain ⟨a,b⟩ := x
  have ht : (steps r f ⟨a,b⟩).2.val = b.val := rfl
  have hs : ((renamed r f).word (steps r f ⟨a,b⟩).1).length = (r.word a).length :=
    List.length_map (Atom.rename f)
  by_cases h : b.val + 1 < (r.word a).length
  · have hu : (steps r f ⟨a,b⟩).2.val+1 <
        ((renamed r f).word (steps r f ⟨a,b⟩).1).length := by rw [ht,hs]; exact h
    rw [Row.prev,dite_eq_left hu,Row.prev,dite_eq_left h]
    rfl
  · have hu : ¬(steps r f ⟨a,b⟩).2.val+1 <
        ((renamed r f).word (steps r f ⟨a,b⟩).1).length := by rw [ht,hs]; exact h
    rw [Row.prev,dite_eq_right hu,Row.prev,dite_eq_right h]
    rfl

end BoundaryDomains.Template
