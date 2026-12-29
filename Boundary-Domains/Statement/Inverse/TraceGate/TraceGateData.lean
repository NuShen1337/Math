import Statement.Inverse.BlockRanks.BlockData

/-! # Projection tests on a finite number of trace slots -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

abbrev SlotBox (k d : ℕ) := Grid (Fin k) (Fin k) d

def zone (R : Type) [Zero R] [One R] (k l : ℕ) : Matrix (Fin k) (Fin k) R :=
  diagonal fun i => if i.val < l then 1 else 0

def repeatSlot (k : ℕ) [Zero R] (P : R) : Matrix (Fin k) (Fin k) R :=
  diagonal fun _ => P

def meanSign (S : Square d) : Square d := (2:ℂ)⁻¹ • (1+S)

def OneSpace (S Q : Square d) : Prop :=
  IsProjection Q ∧ S*Q=Q ∧ ∀ v : Fin d → ℂ, S *ᵥ v = v → Q *ᵥ v = v

def lowerError (l : ℕ) (P : Square d) (X : SlotBox k d) : ℕ :=
  entryCost (Xᴴ*X-zone (Square d) k l) +
    entryCost (repeatSlot k P * X-X)

def upperError (u : ℕ) (P : Square d) (Y : SlotBox k d) : ℕ :=
  entryCost (Yᴴ*Y-repeatSlot k P) +
    entryCost (zone (Square d) k u * Y-Y)

end BoundaryDomains.RankRing
