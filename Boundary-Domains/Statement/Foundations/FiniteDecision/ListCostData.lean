import Statement.Foundations.FiniteDecision.InvPresentation

/-! # Lengths and signed rational weights of expanded monomials -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def lengths (e : Expr V) := (expand e).map fun a => (a.1,a.2.length)

def listCost (L : List (ℚ × ℕ)) :=
  let D := (L.map (fun a => a.1.den)).prod
  let w := (L.map fun a => (((D / a.1.den : ℕ) : ℤ) * a.1.num).natAbs).sum
  1 + 2 * (Nat.clog 2 w * L.length) + (L.map Prod.snd).sum

end BoundaryDomains.FiniteTest
