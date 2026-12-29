import Theoretical.Foundations.Tables.Edge
import Theoretical.Foundations.Costs.CountRules
import Theoretical.Foundations.Costs.Penalty

/-! # The sharp price on an edge and the equality threshold -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ}

theorem sharp_edge {c : ℝ} (hc : c < 1) :
    let P : Table Bool 1 := fun _ => 1
    let edge : Bool → Bool → Prop := fun x y => x = false ∧ y = true
    (∀ v, IsProjection (P v)) ∧
    optimum .complex (fun x y : Bool => x ≠ y) 1 0 <
      score P - c * (violations edge P 0 : ℝ) / 1 ∧
    Fits .complex edge 1 P ∧ score P = 2 ∧ violations edge P 1 = 0 := by
  let P : Table Bool 1 := fun _ => 1
  let edge : Bool → Bool → Prop := fun x y => x = false ∧ y = true
  have h : Fits .complex edge 1 P := by
    refine ⟨fun _ => projection_one _,fun _ => admits_one_matrix .complex,fun _ _ _ => ?_⟩
    rw [show P = (fun _ => 1) from rfl,one_mul]
    exact (projection_one 1).norm_le_one
  have hs : score P = 2 := by simp [P,score,totalRank]
  have hp : violations edge P 0 = 1 := by
    simp only [violations,Fintype.sum_bool]
    simp [edge,P,badCount_at_zero]
  refine ⟨h.proj,?_,h,hs,?_⟩
  · change optimum _ _ _ _ < score P - c * (violations edge P 0 : ℝ)/1
    rw [single_edge _ (by decide) le_rfl zero_lt_one,hs,hp,Nat.cast_one]
    linarith
  · exact violations_zero h

end BoundaryDomains.Pricing
