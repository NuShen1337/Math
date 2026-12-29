import Statement.Foundations.GameCoding.DigitAssignment

/-! # Checking a coded isomorphism -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def edgeBijection (T U : Graph) (k : ℕ) : Prop :=
  ∀ i < T.n, ∀ j < T.n,
    (colour U.n k i = colour U.n k j → i = j) ∧
    (T.edge i j ↔ U.edge (colour U.n k i) (colour U.n k j))

end BoundaryDomains.Effective
