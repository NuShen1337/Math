import Statement.Inverse.BlockRanks.RankTower

/-! # Finite linear combinations of words in variables and their adjoints -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

abbrev StarWord (I : Type) := List (I × Bool)

abbrev WordSum (I : Type) := List (ℂ × StarWord I)

def wordValue (X : I → R) : StarWord I → R
  | [] => 1
  | (i,b)::w => (if b then star (X i) else X i) * wordValue X w

def sumValue (X : I → R) : WordSum I → R
  | [] => 0
  | (c,w)::p => c • wordValue X w + sumValue X p

def AlgebraicWords (p : WordSum I) : Prop :=
  ∀ t ∈ p, IsAlgebraic ℚ t.1

def rectangularValue (X : I → R) (p : Matrix J K (WordSum I)) : Matrix J K R :=
  p.map (sumValue X)

end BoundaryDomains.RankRing
