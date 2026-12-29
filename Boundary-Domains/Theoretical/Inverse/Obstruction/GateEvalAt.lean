import Theoretical.Inverse.Obstruction.SlotEval
import Theoretical.Inverse.Obstruction.SumEval

/-! # The first pair of slot comparisons after evaluation -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem zone_test (T : Table (GateVar I k) d) (v : I) (l : ℕ) (i j : Fin k) :
    eval T (zoneTerm v l i j) =
      ((slotMatrix T v)ᴴ*slotMatrix T v-zone (Square d) k l) i j := by
  rw [zoneTerm,difference_eval,addFamily_eval,zone_value,Matrix.sub_apply,Matrix.mul_apply]
  simp only [eval,slot_value,conjTranspose_apply,star_eq_conjTranspose]

theorem range_test (T : Table (GateVar I k) d) (v : I) (i j : Fin k) :
    eval T (rangeTerm v i j) =
      (repeatSlot k (selection T v)*slotMatrix T v-slotMatrix T v) i j := by
  rw [rangeTerm,difference_eval,eval,mean_value,slot_value,repeatSlot,Matrix.sub_apply,
    diagonal_mul]

end BoundaryDomains.RankRing
