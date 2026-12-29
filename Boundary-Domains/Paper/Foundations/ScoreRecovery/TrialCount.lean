import Theoretical.Foundations.ScoreRecovery.MissingSum
import Paper.Inverse.SharedScore.GlobalCap
import Theoretical.Inverse.FieldCounts.FieldRows
import Theoretical.Foundations.Tables.Amplification

/-! # Data ranks before the eleven-fold repetition -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n : ℕ} {V J : Type} {F : Coeff} {z : ℝ}

variable [Fintype J] [Fintype V] {L : J → Row V}
variable {P : Table (Node L) d} {X : Table J d}

theorem data_bound_raw (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) (j : J) :
    11*(X j).rank ≤ d + 564982*globalLoss L P := by
  have ha {r : ℕ} {Q : Table (Node L) r} {Y : Table J r}
      (hr : 11 ∣ r) (hf : Fits F (sharpEdge L) z (Sum.elim Q Y)) :
      11*(Y j).rank ≤ r + 564982*globalLoss L Q := by
    obtain ⟨m,rfl⟩ := hr
    have he := data_rank hf hz ht j
    have hb := missing_le_global Q j
    omega
  let Q i := amplify 11 (P i)
  let Y i := amplify 11 (X i)
  have he : Sum.elim Q Y = fun i => amplify 11 (Sum.elim P X i) := by
    funext i
    cases i <;> rfl
  have hf : Fits F (sharpEdge L) z (Sum.elim Q Y) := by
    rw [he]
    exact h.amplified _
  have hc := ha (dvd_mul_left _ _) hf
  have hx : (Y j).rank = (X j).rank*11 := amplify_rank 11 (h.proj (.inr j))
  rw [scaled_global_loss (P := P) (k := 11) rfl (fun i => amplify_rank _ (h.proj (.inl i))),
    hx] at hc
  omega

theorem trial_charges (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    11 * totalRank X ≤ Fintype.card J * (d + 564982*globalLoss L P) ∧
    ∀ j, 11 * totalRank X + d ≤ Fintype.card J * (d + 564982*globalLoss L P) +
      11*(X j).rank := by
  exact data_budget (fun j => (X j).rank) d _ (data_bound_raw h hz ht)

end BoundaryDomains.Compiler
