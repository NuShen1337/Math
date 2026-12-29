import Statement.Foundations.FiniteTestIncidence.LocalIndex

/-! # The reader and axis names shared by the local copies -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

abbrev Held (L : I → Row U) := Hold (Core L) (Trial L)

def liftHold : Held r → Held (batch q r)
  | .inl a => .inl (liftCore q r j a)
  | .inr (u,b) => .inr (liftTrial q r j u,b)

def liftHost (u : Option (Trial r)) : Option (Trial (batch q r)) :=
  u.map (liftTrial q r j)

def liftSite : Node r → Node (batch q r)
  | .inl (u,a) => .inl (liftHost q r j u,a)
  | .inr (v,b) => .inr (liftHold q r j v,b)

def liftLabel : Label r → Label (batch q r)
  | .inl u => .inl (liftHost q r j u)
  | .inr (v,e) => .inr (liftHold q r j v,e)

def liftSingle (x : SingleControl r) : SingleControl (batch q r) :=
  (liftLabel q r j x.1,x.2)

def liftName : NamedSharp r → NamedSharp (batch q r)
  | .inl x => .inl (liftSite q r j x)
  | .inr i => .inr (j,i)

end BoundaryDomains.Template
