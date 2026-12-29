import Statement.Foundations.PrimeProgram.PrimeTests
import Paper.Foundations.Groups.RootWord

/-! # The chosen characteristic and the strict comparison of the two rank weights -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

theorem characteristic_values :
    characteristic.Prime ∧ characteristic = 46080^2 + 29 ∧ characteristic % 8 = 5 ∧
    Nat.sqrt characteristic = 46080 ∧ 720 < 2^10 ∧ wordConstant 720 < 2^82 ∧
    2^4200 < characteristic^140 ∧ 242*wordConstant 720 < characteristic^140 := by
  refine ⟨characteristic_prime,by decide,by decide,?_,by decide,by decide,?_,?_⟩
  · rw [show characteristic = 46080^2 + 29 by decide]
    exact Nat.sqrt_add_eq' _ (by decide)
  · rw [show (4200:ℕ) = 30*140 by decide,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by decide)
  · exact lt_trans (show 242*wordConstant 720 < 2^140 by decide)
      (Nat.pow_lt_pow_left (by decide) (by decide))

end BoundaryDomains.RootTable
