import Paper.Inverse.Obstruction.TableCharge
import Paper.Foundations.Resources.Queries

/-! # A uniform lower bound on exact rank cost from excess quota -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem gate_lower [Fintype I] (G : I → I → Prop) (hk : 0 < k)
    (q : I → Fin (k+1)) (he : strict .complex G < ∑ v, ((q v).val:ℝ)/k) :
    0 < best .complex (gateChecks G (fun v => (q v).val) k) 0 := by
  apply lt_of_lt_of_le (sub_pos.mpr he)
  apply le_best
  intro d hd
  rw [sub_le_comm]
  exact (price_bound G _ hk (fun v => Nat.le_of_lt_succ (q v).isLt) hd).trans
    (optimum_le_envelope .complex G hd le_rfl)

end BoundaryDomains.RankRing
