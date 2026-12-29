import Statement.Foundations.Attained.ClockData

/-! # Finite bit matrices and signed dependence instances -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def Mask (m n : ℕ) (r : ℕ → ℕ → Prop) (b : ℕ) : Prop :=
  ∀ i < m, ∀ j < n, b.testBit (Nat.pair i j) ↔ r i j

def compiled (T : Graph) (p r b k : ℕ) : Board :=
  (length T.n,(p,r),(0,0,T.n,0,b),k)

structure Pattern (T : Graph) (p r b : ℕ) : Prop where
  pos : Mask (length T.n) (length T.n) (forwardArc T.n) p
  neg : Mask (length T.n) (length T.n) (reverseArc T.n) r
  rows : Mask T.n (length T.n) (startBit T) b

end BoundaryDomains.Attained
