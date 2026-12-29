import Theoretical.Inverse.Obstruction.SignEval
import Theoretical.Foundations.Costs.CountRules

/-! # The exact unnormalized total payment for the rational list -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem gate_numerator [Fintype I] (G : I → I → Prop) (q : I → ℕ)
    (T : Table (GateVar I k) d) :
    numerator (gateChecks G q k) 0 T =
      (∑ v, ((signs T v-(signs T v)ᴴ).rank + lowerError (q v) (selection T v) (slotMatrix T v))) +
        violations G (selection T) 0 := by
  rw [numerator,violations,← Finset.sum_add_distrib]
  simp only [GateTest,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_unique,
    gateChecks,sign_test,zone_test,range_test,edge_test,lowerError,entryCost,badCount_at_zero,
    add_assoc]
  congr 1
  funext v
  congr 1
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp

end BoundaryDomains.RankRing
