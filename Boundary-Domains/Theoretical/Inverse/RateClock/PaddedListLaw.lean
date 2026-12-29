import Statement.Inverse.RateClock.OrderedPath
import Theoretical.Inverse.Clocks.ClockPair

/-! # Each binary comparison holds at every nonnegative index -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem outer_step (a b : Fin d → ℝ) (ht : 0 ≤ t)
    (he : ∀ j, twiceList a j ≤ fillOnes b j + t ∧ fillOnes b j ≤ twiceList a j + t)
    (j : ℕ) : |outer a (j/2)-outer b j| ≤ t := by
  by_cases hj : j < d+d
  · obtain ⟨h₁,h₂⟩ := he ⟨j,hj⟩
    change |outer a (j/2)-fillOnes b ⟨j,hj⟩| ≤ t
    rw [show outer a (j/2) = twiceList a ⟨j,hj⟩ by rw [outer,dite_eq_left (by omega : j/2 < d)]; rfl]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [outer,outer,dite_eq_right (by omega : ¬ j/2<d),dite_eq_right (by omega : ¬ j<d),
      sub_self,abs_zero]
    exact ht

theorem outer_window (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (j : ℕ) :
    0 ≤ outer a j ∧ outer a j ≤ 1 := by
  unfold outer
  split
  · exact ha _
  · exact ⟨zero_le_one,le_rfl⟩

end BoundaryDomains.Rates
