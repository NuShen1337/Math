import Theoretical.Inverse.Obstruction.PriceLead
import Paper.Foundations.Costs.FieldRepair

/-! # A unit coefficient for the total rank price -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem price_bound [Fintype I] (G : I → I → Prop) (q : I → ℕ)
    (hk : 0 < k) (hl : ∀ v, q v ≤ k) (hd : 0 < d) :
    (∑ v, (q v:ℝ)/k) - price .complex (gateChecks G q k) d 0 ≤ optimum .complex G d 0 := by
  obtain ⟨T,ht,he⟩ := price_attained .complex (gateChecks G q k) d 0
  obtain ⟨Q,hq,hc⟩ := total_coverage G q hk hl ht
  rw [← he]
  apply (coverage_ratio q hk hd hc).trans
  exact (strict_rank_penalty .complex G d).2 ⟨Q,hq,fun _ _ _ => trivial,rfl⟩

end BoundaryDomains.RankRing
