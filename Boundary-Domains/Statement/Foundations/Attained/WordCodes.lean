import Statement.Foundations.Alternation.GameTable
import Statement.Foundations.EffectiveGraphs.GraphEdge
import Mathlib.Data.Nat.Bitwise

/-! # Transcript codes in lexicographic order -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def digits (q x : ℕ) : Word (Fin q) := fun i => x.testBit (q-1-i.val)

def indexWords (q : ℕ) : Fin (2^q) ≃o Lex (Word (Fin q)) :=
  Fintype.orderIsoFinOfCardEq _ (by simp [Word])

def indexOf (x : Word (Fin n)) : ℕ := ((indexWords n).symm (toLex x)).val

end BoundaryDomains.Attained
