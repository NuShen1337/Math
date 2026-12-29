import Statement.Foundations.FiniteTestLoops.LoopCode

/-! # Renaming stack slots under bounded sums -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

def under (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => r i + 1

def Code.rename (r : ℕ → ℕ) : Code → Code
  | .literal n => .literal n
  | .length => .length
  | .slot j => .slot (r j)
  | .read x => .read (x.rename r)
  | .gate o x y => .gate o (x.rename r) (y.rename r)
  | .total n p => .total (n.rename r) (p.rename (under r))
  | .carry n m z p => .carry (n.rename r) (m.rename r) (z.rename r)
      (p.rename (under (under r)))

end BoundaryDomains.Bounded
