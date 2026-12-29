import Theoretical.Inverse.RateWriter.ParentValue
import Theoretical.Inverse.RateClock.CellDepth

/-! # Binary shifts on the low and high halves -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem layer_low (i : Fin h) (j : Fin ((radix h)^n)) :
    layer h k r n i.castSucc (low j) = layer h k r n i.succ j := by
  simp only [layer,low,Fin.val_castSucc,Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul]

theorem layer_high (i : Fin h) (j : Fin ((radix h)^n)) :
    layer h k r n i.castSucc (high j) = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold layer
    rw [level]
    apply ite_eq_right
    rw [not_lt,Nat.le_div_iff_mul_le (by positivity)]
    have ha : (radix h)^n * 2^i.val * 2 ≤ (radix h)^(n+1) := by
      rw [mul_assoc,← pow_succ,pow_succ (radix h)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt)
    simp only [high,Fin.val_castSucc]
    omega

theorem layer_parent (hh : 0 < h) (j : Fin ((radix h)^n)) (hj : j.val ≠ 0) :
    layer h k r n (Fin.last h) j = r * (layer h k r n 0 j)^k := by
  simp only [layer,Fin.val_last,Fin.val_zero,pow_zero,Nat.div_one]
  exact level_parent (zero_lt_one.trans (radix_large hh)) _ _ (Nat.pos_of_ne_zero hj) j.isLt

end BoundaryDomains.Rates
