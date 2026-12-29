import Statement.Foundations.Attained.SignCode

/-! # An integer threshold encoded by the difference of two natural numbers -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {T : Graph} {m n i j p r b d : ℕ}

def integerReaches (x : Board × ℕ) (d : ℕ) : Prop :=
  0 < d ∧ (((x.1.2.2.2 : ℤ) - x.2 : ℤ) : ℝ) ≤
    projective .complex (signed x.1) (response x.1) d

def integerAttained (x : Board × ℕ) : Prop :=
  ∃ d, integerReaches x d

def truncate (x : Board × ℕ) : Board :=
  (x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2-x.2)

end BoundaryDomains.Attained
