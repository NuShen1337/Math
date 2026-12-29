import Statement.Inverse.Programs.RankModelData
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Universal assertions on finite graphs and on rational lists -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def EqualEndpoints : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), strict .complex G.Adj = soft .complex G.Adj

def ModelsTransfer : Prop :=
  ∀ (V J : Type) [Fintype V] [Fintype J] (L : J → Expr V),
    Nonempty (HSModel .complex L) → Nonempty (RankModel .complex L)

end BoundaryDomains.RankRing
