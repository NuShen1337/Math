import Statement.Foundations.Attained.OrderedCopy

/-! # Numbering the clock, marker and test coordinates -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def length (n : ℕ) := width n + (n+n)

def slotCode (n : ℕ) : Slot n ≃ Fin (length n) :=
  ofLex.trans ((Equiv.sumCongr (Equiv.refl _) (ofLex.trans finSumFinEquiv)).trans finSumFinEquiv)

end BoundaryDomains.Attained
