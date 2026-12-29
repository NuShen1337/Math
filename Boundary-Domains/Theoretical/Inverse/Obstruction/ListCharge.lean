import Theoretical.Inverse.Obstruction.EdgeLoss

/-! # Summing the quota comparisons before repairing the graph -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem total_coverage [Fintype I] (G : I → I → Prop) (q : I → ℕ)
    (hk : 0 < k) (hl : ∀ v, q v ≤ k) {T : Table (GateVar I k) d}
    (ht : Feasible .complex T) :
    ∃ Q : Table I d, (∀ v, IsProjection (Q v)) ∧
      (∑ v, q v)*d + k*violations G Q 0 ≤ k*(totalRank Q + numerator (gateChecks G q k) 0 T) := by
  obtain ⟨Q,hq,hr⟩ := rounded_slots q hk hl ht
  have hs := Finset.sum_le_sum (s:=univ) fun v _ => hr v
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib] at hs
  refine ⟨Q,fun v => (hq v).1,?_⟩
  rw [gate_numerator,← add_assoc,Nat.mul_add]
  exact Nat.add_le_add hs (Nat.mul_le_mul_left k (compressed_cost G ht hq))

end BoundaryDomains.RankRing
