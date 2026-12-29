import Statement.Foundations.FiniteTestIncidence.Stencil
import Statement.Foundations.FiniteTestTemplates.OccurrenceMap

/-! # The image of a single copy of the template -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

def liftCopy (x : Copies r) : Copies (batch q r) :=
  ⟨(j,x.1), uses (r x.1) (q.wire j) x.2⟩

def liftCore : Core r → Core (batch q r)
  | .inl a => .inl a
  | .inr (.inl w) => .inr (.inl (q.wire j w))
  | .inr (.inr x) => .inr (.inr (liftCopy q r j x))

def liftTrial : Trial r → Trial (batch q r)
  | .inl u => .inl u
  | .inr (.inl x) => .inr (.inl (liftCopy q r j x))
  | .inr (.inr (i,b)) => .inr (.inr ((j,i),b))

def liftPort (a : Core r × Bool) : Core (batch q r) × Bool :=
  (liftCore q r j a.1,a.2)

end BoundaryDomains.Template
