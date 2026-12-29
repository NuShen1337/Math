import Statement.Inverse.MixedMoments.ImaginaryData

/-! # A common imaginary unit for all real and imaginary components -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ}

abbrev JointVars (ι κ : Type) := Option ι ⊕ (κ × Bool × Bool)

abbrev JointChecks (ι κ : Type) := (κ × Bool) ⊕ Unit ⊕ JointVars ι κ

def imaginaryUnit : JointVars ι κ := .inl none

def original (v : ι) : JointVars ι κ := .inl (some v)

def route (k : κ) (b : Bool) : Option ι ⊕ Bool → JointVars ι κ :=
  Sum.map id (fun w => (k,b,w))

def realComponent (h : Expr ι) : Expr (Option ι) :=
  .mul (.const (1/2)) (.add (rename some h) (.adj (rename some h)))

def component (h : Expr ι) (b : Bool) : Expr (Option ι) :=
  if b then imaginary h else realComponent h

def part (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

def jointTests (N : κ → Bool → ℕ) (t : κ → Bool → ℚ) (ε : ℚ)
    (h : κ → Expr ι) : JointChecks ι κ → Expr (JointVars ι κ)
  | .inl (k,b) => rename (route k b) (test (N k b) (t k b) ε (component (h k) b))
  | .inr (.inl _) => .add (.mul (.var imaginaryUnit) (.var imaginaryUnit)) (.const 1)
  | .inr (.inr i) => difference (.mul (.var imaginaryUnit) (.var i))
      (.mul (.var i) (.var imaginaryUnit))

end BoundaryDomains.Moment
