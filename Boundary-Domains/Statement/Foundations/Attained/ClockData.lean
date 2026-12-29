import Statement.Foundations.Attained.InstanceMap

/-! # Explicit predicates for the masks of the clock construction -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def forwardArc (n i j : ℕ) : Prop :=
  width n ≤ i ∧ i < width n + n ∧ j = i + n

def reverseArc (n i j : ℕ) : Prop :=
  forwardArc n i j ∨ (i < width n ∧ i < j ∧ j < width n + n)

def recordBit (T : Graph) (i j : ℕ) : Prop :=
  let w := width T.n
  (j < w ∧ (2*i+1).testBit (w-1-j)) ∨
  (w ≤ j ∧ j < w+T.n ∧ j-w ≠ i ∧ ¬T.edge i (j-w)) ∨
  j = w + (T.n+i)

def startBit (T : Graph) (i j : ℕ) : Prop :=
  recordBit T i (length T.n-1-j)

end BoundaryDomains.Attained
