import Theoretical.Inverse.Transfer.UniformResidual

/-! # The total list cost tends to zero along the same ultrafilter -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem rank_limit_zero [Fintype J] {D : Tower} (L : J → Expr I)
    (T : ∀ i, Table I (D.ord i)) (he : ∀ j, D.null (fun i => eval (T i) (L j))) :
    Tendsto (fun i => rankCost L (T i)) (D.ω : Filter D.index) (𝓝 0) := by
  unfold Tower.null at he
  have h := tendsto_finsetSum univ fun j _ => he j
  simpa only [sum_const_zero,rankCost,Nat.cast_sum,Finset.sum_div] using h

end BoundaryDomains.RankRing
