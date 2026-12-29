import Paper.Foundations.GroupGraphs.FullComparison
import Statement.Inverse.Transfer.UniversalData

/-! # The universal graph assertion fails on the three-domain example -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem graphs_fail : ¬EqualEndpoints := by
  intro h
  obtain ⟨p,H,_,hs,_,_,hc,_⟩ := RootTable.three_values
  have hv := h _ H
  rw [hc,(hs .complex).1] at hv
  linarith

end BoundaryDomains.RankRing
