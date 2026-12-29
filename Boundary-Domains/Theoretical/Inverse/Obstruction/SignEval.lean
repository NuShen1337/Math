import Theoretical.Inverse.Obstruction.GateEvalAt

/-! # Pointwise forms of the remaining two tests -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem sign_test (T : Table (GateVar I k) d) (v : I) :
    eval T (difference (signTerm v) (.adj (signTerm v))) = signs T v-(signs T v)ᴴ := by
  rw [difference_eval,eval,sign_value]

theorem edge_test (T : Table (GateVar I k) d) (G : I → I → Prop) (u v : I) :
    eval T (gateEdge G u v) = if G u v then selection T u * selection T v else 0 := by
  rw [gateEdge]
  split
  · rw [eval,mean_value,mean_value]
  · simp [eval]

end BoundaryDomains.RankRing
