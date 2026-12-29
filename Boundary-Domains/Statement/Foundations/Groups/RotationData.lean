import Statement.Foundations.Groups.RootData
import Statement.Foundations.Experiments.Definitions

/-! # A rotation on two equal summands and the action trivial on the second -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix RankCost

variable {d : ℕ}

def paired (A B C D : Sq d) : Sq (d+d) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)

def flat (d : ℕ) (z : ℂ) : Sq d := z • (1 : Sq d)

def rotation (d : ℕ) (x y : ℝ) : Sq (d+d) :=
  paired (flat d x) (flat d y) (flat d (-y)) (flat d x)

def signPair (d : ℕ) : Sq (d+d) := paired (-1) 0 0 1

def halfAction (d : ℕ) : Sq d →* Sq (d+d) where
  toFun A := diagonalPair (A,(1 : Sq d))
  map_one' := by
    change reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Sq d) 0 0 (1 : Sq d)) = 1
    rw [fromBlocks_one]
    simp
  map_mul' A B := by
    rw [← map_mul]
    simp

def withTrivial (T : Table d) : Table (d+d) :=
  fun g => Units.map (halfAction d) (T g)

end BoundaryDomains.RootTable
