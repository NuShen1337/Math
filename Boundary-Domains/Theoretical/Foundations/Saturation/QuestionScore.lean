import Theoretical.Foundations.Saturation.QuestionRows
import Theoretical.Foundations.Tables.Endpoints

/-! # The threshold on the compiled graph -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem rank_cap (h : Fits F G.graph.Adj z L) (hz : 0 ≤ z)
    (hs : 16*volume m n*z ≤ 1) : totalRank L ≤ (m+1)*d := by
  rw [table_count,add_mul,one_mul,add_comm]
  have hm : (L none).rank ≤ d := by simpa using Matrix.rank_le_card_width (L none)
  exact Nat.add_le_add
    ((sum_le_sum fun x _ => row_cap h hz hs x).trans_eq (by simp)) hm

theorem Arena.cap (G : Arena m n) (hz : 0 ≤ z) (hs : 16*volume m n*z ≤ 1) :
    envelope F G.graph.Adj z ≤ ((m+1:ℕ):ℝ) := by
  refine envelope_le hz fun d hd L h => ?_
  exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by exact_mod_cast rank_cap h hz hs)

theorem Arena.soft_le (G : Arena m n) : soft F G.graph.Adj ≤ ((m+1:ℕ):ℝ) := by
  have hr : 0 < 16 * volume m n := mul_pos (by norm_num) (volume_pos _ _)
  exact (soft_le_envelope _ _ (inv_pos.mpr hr)).trans
    (G.cap (inv_pos.mpr hr).le (mul_inv_cancel₀ hr.ne').le)

theorem Arena.strict_le (G : Arena m n) : strict F G.graph.Adj ≤ ((m+1:ℕ):ℝ) := by
  exact G.cap le_rfl (by simp)

end BoundaryDomains.Saturation
