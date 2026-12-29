import Statement.Foundations.FiniteTestTemplates.UnitBlock

/-! # Renaming row letters while preserving all lengths -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def renamed (r : Row V) (f : V → W) : Row W where
  terms := r.terms
  positive := r.positive
  word a := (r.word a).map (Atom.rename f)
  active a := by simpa only [List.length_map] using r.active a
  budget := by simpa only [List.length_map] using r.budget

def columns (q : J → Clause V) (r : I → Row (Port ⊕ U)) :
    Index V J × I → Row (Registers V J U) :=
  fun x => renamed (r x.2) (attach q x.1)

def steps (r : Row V) (f : V → W) : Step r ≃ Step (renamed r f) :=
  Equiv.sigmaCongrRight fun i => finCongr (List.length_map (as := r.word i) (Atom.rename f)).symm

def orderIn {k : ℕ} (s : Fin k → ℕ) (x : Σ i, Fin (s i)) : ℕ :=
  (orderedIndex (Σ i, Fin (s i)) x).val

end BoundaryDomains.Template
