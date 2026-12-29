import Paper.Inverse.Obstruction.TraceObstruction
import Paper.Inverse.Programs.RankModels
import Statement.Inverse.Transfer.UniversalData

/-! # Taking the contrapositive gives the graph assertion -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem transfer_graphs (h : ModelsTransfer) : EqualEndpoints := by
  intro V _ G
  apply (strict_le_soft _ _).antisymm
  by_contra! he
  obtain ⟨k,q,_,hm,hq⟩ := list_from_gap G.Adj he
  obtain ⟨M⟩ := h _ _ _ hm
  exact hq.ne M.zero_cost.symm

end BoundaryDomains.RankRing
