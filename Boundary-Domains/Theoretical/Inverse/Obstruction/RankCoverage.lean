import Theoretical.Inverse.Obstruction.CostEval
import Theoretical.Inverse.TraceGate.CompareLarge
import Theoretical.Inverse.TraceGate.RoundOne

/-! # Rounding each sign and comparing the local quota -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem rounded_slots (q : I → ℕ) (hk : 0 < k) (hl : ∀ v, q v ≤ k)
    {T : Table (GateVar I k) d} (ht : Feasible .complex T) :
    ∃ Q : Table I d, (∀ v, OneSpace (signs T v) (Q v)) ∧
      ∀ v, q v*d ≤ k*((Q v).rank + ((signs T v-(signs T v)ᴴ).rank +
        lowerError (q v) (selection T v) (slotMatrix T v))) := by
  choose Q hq hr using fun v => drop_bound (S:=signs T v) (ht (.inl v)).1
  refine ⟨Q,hq,fun v => ?_⟩
  apply (lower_comparison (hl v) (hr v) (slotMatrix T v)).trans
  conv_rhs => rw [← add_assoc,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hk) _

end BoundaryDomains.RankRing
