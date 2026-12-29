import Theoretical.Inverse.Obstruction.RankCoverage

/-! # Compression to fixed spaces cannot increase an edge rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem compressed_cost [Fintype I] (G : I → I → Prop)
    {T : Table (GateVar I k) d} (ht : Feasible .complex T)
    {Q : Table I d} (hq : ∀ v, OneSpace (signs T v) (Q v)) :
    violations G Q 0 ≤ violations G (selection T) 0 := by
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro u _
  split
  · have h := badCount_contract (selection T u * selection T v)
      (hq u).1.norm_le_one (hq v).1.norm_le_one (le_refl (0:ℝ))
    unfold selection at h
    rw [← Matrix.mul_assoc (Q u), (hq u).left (ht (.inl u)).1,
      Matrix.mul_assoc,(hq v).right] at h
    exact h
  · exact le_rfl

end BoundaryDomains.RankRing
