import Theoretical.Inverse.TraceGate.CostScalar

/-! # Both endpoints of the trace gate at every physical order -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem interval_gate (hk : 0 < k) (hl : l ≤ k) (hu : u ≤ k) (hd : 0 < d)
    {S : Square d} (hs : S ∈ unitary (Square d)) (X Y : SlotBox k d) :
    ∃ Q : Square d, OneSpace S Q ∧ (meanSign S-Q).rank ≤ (S-Sᴴ).rank ∧
      (l:ℝ)/k - ((lowerError l (meanSign S) X:ℝ)/d)/k - ((S-Sᴴ).rank:ℝ)/d ≤ (Q.rank:ℝ)/d ∧
      (Q.rank:ℝ)/d ≤ (u:ℝ)/k + ((upperError u (meanSign S) Y:ℝ)/d)/k + ((S-Sᴴ).rank:ℝ)/d := by
  obtain ⟨Q,hq,he⟩ := drop_bound hs
  exact ⟨Q,hq,he,lower_scalar hk hd (lower_comparison hl he X),
    upper_scalar hk hd (upper_comparison hu he Y)⟩

end BoundaryDomains.RankRing
