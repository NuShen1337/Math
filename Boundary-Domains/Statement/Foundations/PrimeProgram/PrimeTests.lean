import Statement.Foundations.PrimeProgram.PrimeSymbols

/-! # Independent copies of each residual use the same variables -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

abbrev PrimeIndex (p : ℕ) :=
  (Fin (2 * wordConstant 720) × Fin 3 × LocalTable p × LocalTable p) ⊕ Fin 2 ⊕ Unit

def primeList (p : ℕ) : PrimeIndex p → Expr (PrimeKey p)
  | .inl (_,i,g,h) =>
    difference (.mul (primeItem i g) (primeItem i h)) (primeItem i (g*h))
  | .inr (.inl _) => difference (primeTarget p) (primeProduct (mainWord p))
  | .inr (.inr _) => quarticTest (primeTarget p)

def primeCost [NeZero p] (T : PrimeEntry p d) (Z : Sq d) :=
  2 * wordConstant 720 * (mass (T 0) + mass (T 1) + mass (T 2)) +
    2*(Z - primePhase T).rank + (quartic Z).rank

end BoundaryDomains.RootTable
