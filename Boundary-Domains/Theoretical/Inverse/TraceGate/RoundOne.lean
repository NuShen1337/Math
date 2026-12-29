import Theoretical.Inverse.TraceGate.OneSpace
import Theoretical.Inverse.BlockRanks.FiniteRows

/-! # The rank lost when passing from a mean to a true projection -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem rank_reverse [Fintype I] [Fintype J] (A B : Matrix I J ℂ) :
    (A-B).rank ≤ (B-A).rank := by
  have h := rank_mul_le_right (-1 : Matrix I I ℂ) (B-A)
  rwa [Matrix.neg_mul,Matrix.one_mul,neg_sub] at h

theorem drop_bound {S : Square d} (hs : S ∈ unitary (Square d)) :
    ∃ Q : Square d, OneSpace S Q ∧ (meanSign S-Q).rank ≤ (S-Sᴴ).rank := by
  obtain ⟨Q,B,hq,he⟩ := one_space S
  refine ⟨Q,hq,?_⟩
  have hu : (1-S)*meanSign S = ((2:ℂ)⁻¹ • S)*(Sᴴ-S) := by
    rw [meanSign,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.mul_sub,show S*Sᴴ=1 from hs.2]
    congr 1
    abel
  have hv : meanSign S - Q = B*((1-S)*meanSign S) := by
    rw [← Matrix.mul_assoc,← he,Matrix.sub_mul,Matrix.one_mul,hq.left hs]
  rw [hv,hu]
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_right _ _).trans (rank_reverse _ _))

end BoundaryDomains.RankRing
