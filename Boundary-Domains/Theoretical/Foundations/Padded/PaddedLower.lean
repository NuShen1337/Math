import Statement.Foundations.Padded.PaddedModel
import Theoretical.Foundations.Corners.JoinTables

/-! # Lifting a table without changing its dimension -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V] [Fintype W]

theorem lift_left (X : SimpleGraph V) (Y : SimpleGraph W) (F : Coeff)
    (d : ℕ) (hz : 0 ≤ z) :
    optimum F X.Adj d z ≤ optimum F (graphJoin X Y).Adj d z := by
  obtain ⟨M,hM,he⟩ := optimum_attained F X.Adj d hz
  rw [← he]
  simpa [score,totalRank,Fintype.sum_sum_type] using (join_zero_right Y hM hz).le_optimum

theorem lift_right (X : SimpleGraph V) (Y : SimpleGraph W) (F : Coeff)
    (d : ℕ) (hz : 0 ≤ z) :
    optimum F Y.Adj d z ≤ optimum F (graphJoin X Y).Adj d z := by
  obtain ⟨M,hM,he⟩ := optimum_attained F Y.Adj d hz
  rw [← he]
  simpa [score,totalRank,Fintype.sum_sum_type] using (join_zero_left X hM hz).le_optimum

theorem extend_padding (X : SimpleGraph V) (m p d : ℕ) (hz : 0 ≤ z) :
    optimum .complex (base X m).Adj d z ≤ optimum .complex (padded X m p).Adj d z :=
  lift_left _ _ _ _ hz

theorem base_independent (X : SimpleGraph V) (m : ℕ) (hd : 0 < d) :
    (↑(8*m-3:ℕ):ℝ) ≤ optimum .complex (base X m).Adj d 0 := by
  refine le_trans ?_ (lift_right _ _ _ _ le_rfl)
  rw [show (⊥ : SimpleGraph (Fin (8*m-3))).Adj = (fun _ _ => False) from
    funext fun u => funext fun v => propext (SimpleGraph.bot_adj u v)]
  simpa using (edgeless (V := Fin (8*m-3)) .complex hd (le_refl (0:ℝ))).ge

end BoundaryDomains.Saturation
