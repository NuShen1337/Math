import Statement.Inverse.RateLaw.ShapeData
import Theoretical.Inverse.RateWriter.RootSignal
import Theoretical.Inverse.RateClock.CellDepth

/-! # The depth needed for an error bound in the linear case -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem degree_pos (u : Bool) (hp : 0 < p) : 0 < degree u p := by
  have he := radix_large hp
  unfold degree
  split <;> omega

theorem ratio_range (u : Bool) (hp : 0 < p) : 0 < ratio u p ∧ ratio u p ≤ 1/2 := by
  have he : (2:ℚ) ≤ radix p := by exact_mod_cast radix_large hp
  have ha : (0:ℚ) < radix p := by linarith
  cases u
  · exact ⟨by change (0:ℚ) < 1/(radix p:ℚ); positivity,
      one_div_le_one_div_of_le (by norm_num) he⟩
  · norm_num [ratio]

theorem first_signal (hm : 0 < m) (p n : ℕ) :
    signal m (degree false p) (ratio false p) n = 1 / (radix p:ℝ)^n := by
  induction n with
  | zero => simp [signal_zero]
  | succ n ih =>
    rw [signal_next hm,ih]
    simp [ratio,degree,pow_succ,mul_comm]

end BoundaryDomains.Rates
