module

public import Statement.OriginalScalar
import Mathlib.Tactic.IntervalCases
import all Init.Data.Range.Basic
import all Init.Data.Rat.Basic
import all Init.Data.Nat.Sqrt.Basic

@[expose] public section
namespace NuSeal.OriginalScalar

/-- Lower endpoints in millionths at the 48 positive half-integers used by secretWeights. -/
def secretFloor : ℕ → ℕ
  | 0 => 691462
  | 1 => 933192
  | 2 => 993790
  | 3 => 999767
  | 4 => 999996
  | _ => 999999

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem secret_cdf_cells (k : ℕ) (hk : k ≤ 47) :
    let c := cdf ((2*k+1:ℕ)/ (2:ℚ)) 1072
    (secretFloor k:ℚ)/1000000 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ (secretFloor k+1:ℕ)/(1000000:ℚ) := by
  interval_cases k <;> decide +kernel

end NuSeal.OriginalScalar
