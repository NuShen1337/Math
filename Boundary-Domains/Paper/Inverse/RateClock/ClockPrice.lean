import Theoretical.Inverse.RateWriter.LadderWriter

/-! # The two upper bounds at every depth over all three fields -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem ladder_price (F : Coeff) (hh : 0 < h) (hk : 0 < k)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    price F (ladder h k r) (8*(radix h)^n) 0 ≤ 1 / (radix h:ℝ)^n ∧
    price F (ladder h k r) (8*(radix h)^n) (signal (radix h) k r n) = 0 := by
  obtain ⟨X,hX,hc,he⟩ := ladder_assignment F hh hk hr hr' n
  have hm := zero_lt_one.trans (radix_large hh)
  have hd : 0 < 8*(radix h)^n := by positivity
  refine ⟨(price_le _ 0 hX).trans ?_,(no_charge _ (signal_range hr hr' _ _ _).1 hd).mpr
    ⟨X,hX,he⟩⟩
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₀ : (numerator (ladder h k r) 0 X : ℝ) ≤ 8 := by exact_mod_cast hc
  simpa using mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (radix h:ℝ)^n)

end BoundaryDomains.Rates
