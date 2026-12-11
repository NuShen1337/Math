import Theoretical.Machines.Core.QueryEquivalenceModel
import Mathlib.Algebra.Order.Floor.Semiring

namespace NPOracle

namespace QuantumQuery

/-- Number of equal consecutive blocks used at this stage of the interval
hybrid. Use at least one block, including at stages with no queries. -/
noncomputable def intervalParts (r k : Nat) (γ : ℝ) : Nat :=
  max 1 (Nat.ceil (16 * (r : ℝ) ^ 2 * k / γ ^ 2))

end QuantumQuery

end NPOracle
