import Statement.Foundations.Attained.CircuitCode

/-! # Signed systems, output networks and attained thresholds -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

/-- Width, positive and negative arc matrices, output network and threshold.
Arcs are read above the diagonal in the given topological order. -/
abbrev Board := ℕ × (ℕ × ℕ) × Net × ℕ

def arc (g i j : ℕ) : Prop := i < j ∧ g.testBit (Nat.pair i j)

def signed (a : Board) : Signs (Fin a.1) where
  pos i j := arc a.2.1.1 i.val j.val
  neg i j := arc a.2.1.2 i.val j.val

def response (a : Board) (x : Word (Fin a.1)) : Bool :=
  decide (accepts a.1 a.2.2.1 (indexOf x))

def reaches (a : Board) (d : ℕ) : Prop :=
  0 < d ∧ (a.2.2.2 : ℝ) ≤ projective .complex (signed a) (response a) d

def attained (a : Board) : Prop := ∃ d, reaches a d

end BoundaryDomains.Attained
