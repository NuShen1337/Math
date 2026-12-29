import Theoretical.Inverse.TraceGate.CompareSmall

/-! # The two slot tests after rounding a unitary -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem lower_comparison (hl : l ≤ k) {S Q : Square d}
    (he : (meanSign S-Q).rank ≤ (S-Sᴴ).rank) (X : SlotBox k d) :
    l*d ≤ k*(Q.rank+(S-Sᴴ).rank) + lowerError l (meanSign S) X := by
  have h := rows_diff (meanSign S) Q
  apply (slot_lower hl _ X).trans
  exact Nat.add_le_add (Nat.mul_le_mul_left k (by omega)) le_rfl

theorem upper_comparison (hu : u ≤ k) {S Q : Square d}
    (he : (meanSign S-Q).rank ≤ (S-Sᴴ).rank) (Y : SlotBox k d) :
    k*Q.rank ≤ u*d + upperError u (meanSign S) Y + k*(S-Sᴴ).rank := by
  have h : Q.rank ≤ (meanSign S).rank + (S-Sᴴ).rank := by
    have ht := (rank_reverse Q (meanSign S)).trans he
    have hi := rows_diff Q (meanSign S)
    omega
  have he' := Nat.mul_le_mul_left k h
  rw [Nat.mul_add] at he'
  exact he'.trans (Nat.add_le_add (slot_upper hu _ Y) le_rfl)

end BoundaryDomains.RankRing
