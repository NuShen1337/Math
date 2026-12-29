import Statement.Inverse.Estimates.WeightData
import Theoretical.Inverse.LocalEstimates.ErrorSums
import Theoretical.Inverse.Programs.TraceThreshold

/-! # Accounting separately for the original window and the completion -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

theorem local_covers (g : Method) (d : ℕ) (hz : 0 ≤ z) (c : ℕ) :
    Covers (localAllowance g d z hz c) d z c := by
  exact ⟨le_rfl,by cases g <;> exact le_rfl⟩

theorem Covers.reduce (h : Covers a d z k) (hl : l ≤ k) : Covers a d z l := by
  refine ⟨h.1,le_trans ?_ h.2⟩
  cases a.method
  · exact Nat.cast_le.mpr hl
  · exact add_le_add_right (Nat.cast_le.mpr hl) _

theorem Covers.rank (h : Covers a d z k) : (k:ℝ) ≤ a.loss := by
  apply le_trans _ h.2
  cases a.method
  · exact le_rfl
  · exact le_add_of_nonneg_left (by positivity)

theorem Covers.energy (h : Covers a d z k) (he : a.method = .meanSquare) :
    d*z^2 ≤ a.loss := by
  apply le_trans _ h.2
  rw [he]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem square_energy (W : Square d) : Bounds.energy W ≤ d*‖W‖^2 := by
  change (Wᴴ * W).trace.re ≤ _
  rw [← squaredValues_sum]
  exact (Finset.sum_le_sum fun i _ => Program.value_le_sq W i).trans_eq
    (by simp [nsmul_eq_mul])

theorem Covers.op (h : Covers a d z k) {W : Square d} (hw : ‖W‖ ≤ l*z) : small a l W := by
  cases ha : a.method <;> simp only [small,ha]
  · refine ⟨0,?_,?_⟩
    · rw [sub_zero]
      exact hw.trans (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _))
    · rw [rank_zero,Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) a.valid
  · apply (square_energy W).trans
    calc
      _ ≤ d*((l:ℝ)*z)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _)
        (Nat.cast_nonneg _)
      _ = (l:ℝ)^2*(d*z^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.energy ha) (sq_nonneg _)

theorem Covers.edge (h : Covers a d z k) {W : Square d} (hw : ‖W‖ ≤ z) : Near a 1 W 0 := by
  exact (h.op (l := 1) (W := W) (by simpa using hw)).near

theorem Covers.insert (h : Covers a d z k) {W : Square d}
    (hw : IsProjection W) (hr : W.rank ≤ k) : small a 1 W := by
  have hc := (Nat.cast_le (α := ℝ) |>.mpr hr).trans h.rank
  cases ha : a.method <;> simp only [small,ha,Nat.cast_one,one_pow,one_mul]
  · exact ⟨W,by simpa using a.nonnegative,hc⟩
  · rwa [projection_energy hw]

end BoundaryDomains.Gauge
