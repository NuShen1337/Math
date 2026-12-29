import Paper.Inverse.Transfer.FiveAssertions

/-! # Failure of all five equivalent assertions by the explicit three-table construction -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem universal_transfer {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    (EqualEndpoints ↔ ModelsTransfer) ∧
    (ModelsTransfer ↔ MapsToRank (Tracial.Product w)) ∧
    (ModelsTransfer ↔ SeparableFactors) ∧ (ModelsTransfer ↔ EmbeddableFactors) ∧
    ¬EqualEndpoints ∧ ¬ModelsTransfer ∧ ¬MapsToRank (Tracial.Product w) ∧
    ¬SeparableFactors ∧ ¬EmbeddableFactors := by
  obtain ⟨a,b,c,d⟩ := five_equivalent hw
  obtain ⟨u,v,t⟩ := three_obstructions hw
  exact ⟨a,b,c,d,u,v,t,separable_fails hw,all_fail hw⟩

end BoundaryDomains.RankRing
