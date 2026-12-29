import Statement.Inverse.FiniteTrace.FactorDataII
import Statement.Inverse.BlockRanks.BlockData

/-! # Rectangular support and unnormalized trace on matrix amplifications -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R]

def mtrace [Fintype J] (τ : R → ℂ) (P : Matrix J J R) : ℝ :=
  ∑ i, (τ (P i i)).re

def Proj [Fintype J] (P : Matrix J J R) : Prop := Pᴴ = P ∧ P*P = P

def Supports [Fintype J] (X : Matrix I J R) (P : Matrix J J R) : Prop :=
  Proj P ∧ X*P = X ∧ ∀ Y : Matrix J J R, X*Y = 0 → P*Y = 0

def Comparable (τ : R → ℂ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (P : Matrix I I R) (Q : Matrix J J R),
    Proj P → Proj Q → mtrace τ P ≤ mtrace τ Q →
      ∃ U : Matrix J I R, Uᴴ*U = P ∧ Q*U = U

def SupportCuts (τ : R → ℂ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (X : Matrix I J R),
    ∃ P : Matrix J J R, Supports X P ∧
      ∀ ε : ℝ, 0 < ε → ∃ Y : Matrix J I R, Proj (Y*X) ∧ mtrace τ P < mtrace τ (Y*X) + ε

end BoundaryDomains.RankRing
