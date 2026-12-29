import Paper.Foundations.ScoreRecovery.TrialCount

/-! # Positive control remainder at the original physical order -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n : ℕ} {V J : Type} {F : Coeff} {z : ℝ}

variable [Fintype J] [Fintype V] {L : J → Row V}
variable {P : Table (Node L) d} {X : Table J d}

theorem positive_remainder (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    totalRank (Sum.elim P X ∘ globalName L) +
      (primaryWeight J - 44*Fintype.card J*2^26)*globalLoss L P ≤ globalQuota L * d := by
  have he := global_balance L P (mark_cap (layout_fits (sharp_control h)) (by linarith))
  have hp : 44*Fintype.card J*2^26 ≤ primaryWeight J := by
    have := positive_weight J
    omega
  rw [global_rank]
  calc
    _ ≤ primaryWeight J * totalRank (P ∘ singleOccurrence L) +
        Fintype.card J * (d + 564982 * globalLoss L P) +
        (primaryWeight J - 44*Fintype.card J*2^26)*globalLoss L P := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (trial_charges h hz ht).1 _) _
    _ ≤ primaryWeight J * (totalRank (P ∘ singleOccurrence L) + globalLoss L P) +
        Fintype.card J*d := by
      rw [Nat.sub_mul,Nat.mul_add (primaryWeight J)]
      have hr := Nat.mul_le_mul_right (globalLoss L P) hp
      linarith only [Nat.sub_add_cancel hr,Nat.zero_le (Fintype.card J * globalLoss L P)]
    _ = _ := by rw [he,globalQuota]; ring

theorem missing_payment (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    totalRank (Sum.elim P X ∘ globalName L) + globalLoss L P ≤ globalQuota L * d := by
  have hu := positive_weight J
  have hr : 1 ≤ primaryWeight J - 44*Fintype.card J*2^26 := by omega
  exact le_trans (Nat.add_le_add_left
    (show globalLoss L P ≤ _ from Nat.le_mul_of_pos_left (globalLoss L P) hr) _)
    (positive_remainder h hz ht)

theorem missing_trial (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) (j : J) :
    totalRank (Sum.elim P X ∘ globalName L) + d ≤ globalQuota L * d + 11*(X j).rank := by
  have he := global_balance L P (mark_cap (layout_fits (sharp_control h)) (by linarith))
  have hx := (trial_charges h hz ht).2 j
  rw [global_rank,globalQuota]
  linarith only [hx,congrArg (fun n => primaryWeight J * n) he,
    Nat.mul_le_mul_right (globalLoss L P) (positive_weight J),
    Nat.zero_le (Fintype.card J * globalLoss L P),Nat.zero_le (globalLoss L P)]

end BoundaryDomains.Compiler
