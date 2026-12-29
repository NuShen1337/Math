import Statement.Foundations.Attained.WordCodes

/-! # Straight-line NOR gates followed by a disjunction of masked word tests -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

/-- Gate count, fan-in masks, row count, ignored positions and required bits.
Each new wire is the NOR of the indicated earlier wires. A result can be
read from one wire, or specified by a disjunction of partial assignments. -/
abbrev Net := ℕ × ℕ × ℕ × ℕ × ℕ

def zeroInputs (g u a t : ℕ) : Prop :=
  ∀ j < t, g.testBit (Nat.pair u j) → ¬a.testBit j

def wires (q g x : ℕ) : ℕ → ℕ
  | 0 => x % 2^q
  | i+1 => let a := wires q g x i
    if zeroInputs g i a (q+i) then a + 2^(q+i) else a

def accepts (q : ℕ) (p : Net) (x : ℕ) : Prop :=
  ∃ i < p.2.2.1, ∀ j < q+p.1,
    p.2.2.2.1.testBit (Nat.pair i j) ∨
      (wires q p.2.1 x p.1).testBit j = p.2.2.2.2.testBit (Nat.pair i j)

end BoundaryDomains.Attained
