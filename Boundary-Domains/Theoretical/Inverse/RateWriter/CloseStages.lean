import Theoretical.Inverse.RateWriter.LayerValues
import Theoretical.Inverse.RateWriter.RootSignal
import Theoretical.Inverse.Switchboard.TerminalSite

/-! # The closing discrepancy occupies at most eight ranks -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem close_bounds (hh : 0 < h) (hk : 0 < k) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    let v := layer h k r n
    let E := display (fun j => v (Fin.last h) j - r * (v 0 j)^k)
    E.rank ≤ 8 ∧ ‖E‖ ≤ signal (radix h) k r n := by
  have hy := signal_range hr hr' (radix h) k n
  refine ⟨first_rank _ ?_,display_norm _ hy.1 ?_⟩
  · intro j hj
    by_contra hn
    exact hj (sub_eq_zero.mpr (layer_parent hh j hn))
  · intro j
    by_cases hj : j.val = 0
    · simp only [layer,hj,Nat.zero_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow]
      change |signal (radix h) k r n - (r:ℝ) * signal (radix h) k r n ^ k| ≤ _
      have h₁ : 0 ≤ (r:ℝ) := by exact_mod_cast hr
      have h₂ : (r:ℝ) ≤ 1 := by exact_mod_cast hr'
      have he := mul_le_mul h₂ (pow_le_of_le_one hy.1 hy.2 hk.ne') (pow_nonneg hy.1 k)
        zero_le_one
      rw [abs_of_nonneg (sub_nonneg.mpr (he.trans_eq (one_mul _)))]
      exact sub_le_self _ (mul_nonneg h₁ (pow_nonneg hy.1 k))
    · rw [layer_parent hh j hj,sub_self,Rat.cast_zero,abs_zero]
      exact hy.1

end BoundaryDomains.Rates
