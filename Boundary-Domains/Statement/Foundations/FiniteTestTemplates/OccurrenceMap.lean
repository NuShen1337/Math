import Statement.Foundations.FiniteTestTemplates.RenameRows

/-! # Bijection of nonconstant occurrences under a renaming -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def uses (r : Row V) (f : V → W) : Use r ≃ Use (renamed r f) := by
  refine (steps r f).subtypeEquiv ?_
  intro x
  have h : (renamed r f).letter (steps r f x) = (r.letter x).rename f := by
    obtain ⟨a,b⟩ := x
    simp [Row.letter,steps,renamed]
    rfl
  have he (a : Atom V) : source (a.rename f) = (source a).map f := by
    induction a <;> simp_all only [source,Atom.rename,Option.map_none,Option.map_some]
  simp only [h,he,Option.isSome_map]

end BoundaryDomains.Template
