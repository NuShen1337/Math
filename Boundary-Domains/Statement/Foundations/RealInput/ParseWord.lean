import Statement.Foundations.RealInput.BinaryDecision

/-! # The word obtained from a total natural-number input code -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

def row (n : ℕ) (tab : List Bits) : Bits :=
  let m := n-1
  let t := m.unpair.1
  let u := m.unpair.2
  if n = 0 then text (.rational 0)
  else if t = 0 then [false,false] ++ fieldCode (keyCode (read u))
  else if t = 1 then [false,true] ++ ratCode (read u)
  else (if t = 2 then [true,false] else [true,true]) ++
    tab.getD u.unpair.1 [] ++ tab.getD u.unpair.2 []

def translate (n : ℕ) := text (rewrite (parse n))

end BoundaryDomains.RealInput
