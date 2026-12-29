import Statement.Foundations.FiniteTestTemplates.RenameRows

/-! # The source, direction and sign of a renamed letter -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem letter_at (r : Row V) (f : V → W) (x : Step r) :
    (renamed r f).letter (steps r f x) = (r.letter x).rename f := by
  obtain ⟨a,b⟩ := x
  simp [Row.letter,steps,renamed]
  rfl

theorem source_at (a : Atom V) (f : V → W) :
    source (a.rename f) = (source a).map f := by
  induction a <;> simp_all [source,Atom.rename]

theorem reverse_at (a : Atom V) (f : V → W) :
    Compiler.reverse (a.rename f) = Compiler.reverse a := by
  induction a <;> simp_all [Compiler.reverse,Atom.rename]

theorem negative_at (a : Atom V) (f : V → W) :
    negative (a.rename f) = negative a := by
  induction a <;> simp_all [negative,Atom.rename]

theorem sign_at (w : List (Atom V)) (f : V → W) :
    parity (w.map (Atom.rename f)) = parity w := by
  induction w with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,parity,negative_at,ih,parity]

theorem active_iff (r : Row V) (f : V → W) (x : Step r) :
    (source (r.letter x)).isSome ↔
      (source ((renamed r f).letter (steps r f x))).isSome := by
  simp [letter_at,source_at]

end BoundaryDomains.Template
