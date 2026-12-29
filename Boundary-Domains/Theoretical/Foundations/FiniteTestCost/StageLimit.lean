import Theoretical.Foundations.FiniteTestCost.StageSizes
import Statement.Foundations.FiniteTestCost.ValueLimits

/-! # Linear growth of the number of digits over all trace iterations -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem stage_bound (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r)
    (hm : Small M (r^10)) (hk : k ≤ d) :
    Budget (stages M k) (k*updateCount d) (r^(k*13)) ∧
      Small (stages M k).result (r^(k*13)) := by
  induction k with
  | zero =>
    rw [zero_mul,zero_mul]
    exact ⟨⟨le_rfl,fun _ h => h.elim⟩,power_identity r d⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    obtain ⟨h₃,h₄⟩ := step_bound hr hd hk hm h₂
    rw [Nat.succ_mul,show (k+1)*13 = 10+k*13+3 by omega,stages]
    exact ⟨(h₁.grow hr (by omega)).next h₃,h₄⟩

end BoundaryDomains.FiniteVerify
