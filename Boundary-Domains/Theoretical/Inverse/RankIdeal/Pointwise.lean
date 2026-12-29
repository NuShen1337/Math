import Statement.Inverse.BlockRanks.RankTower
import Theoretical.Inverse.BlockRanks.FiniteRows

/-! # Products and adjoints preserve the ideal of zero limiting rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower} {A B : D.Rows}

theorem Tower.null_zero (D : Tower) : D.null 0 := by
  change Tendsto (fun i => ((0 : Square (D.ord i)).rank : ℝ)/D.ord i) _ _
  simp

theorem Tower.null.add (ha : D.null A) (hb : D.null B) : D.null (A+B) := by
  unfold Tower.null at *
  have hl := ha.add hb
  rw [zero_add] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => by positivity)
  intro i
  simp only [Pi.add_apply,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast rows_add (A i) (B i)) (by positivity)

theorem Tower.null.adjoint (ha : D.null A) : D.null (star A) := by
  unfold Tower.null at *
  apply ha.congr
  intro i
  change ((A i).rank:ℝ)/D.ord i = ((A i)ᴴ.rank:ℝ)/D.ord i
  rw [rank_conjTranspose]

theorem Tower.null.left (ha : D.null A) (B : D.Rows) : D.null (B*A) := by
  unfold Tower.null
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => ((A i).rank:ℝ)/D.ord i) (D.ω : Filter D.index) (𝓝 0) from ha)
    (fun _ => by positivity) ?_
  intro i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_mul_le_right (B i) (A i))) (by positivity)

theorem Tower.null.right (ha : D.null A) (B : D.Rows) : D.null (A*B) := by
  simpa only [star_mul,star_star] using (ha.adjoint.left (star B)).adjoint

end BoundaryDomains.RankRing
