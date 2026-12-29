import Theoretical.Foundations.Saturation.QuestionEdges
import Theoretical.Foundations.Correction.GeneralCap
import Theoretical.Foundations.Reader.CliqueRank

/-! # Rank constraints inside every answer clique -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem row_fits (h : Fits F G.graph.Adj z L) (x : Fin m) :
    Fits F (fun a b => a ≠ b) z (answers L x) := by
  exact ⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ e => h.edge _ _ (G.row_edge x e)⟩

theorem Arena.row_radius (G : Arena m n) (hz : 0 ≤ z) (hs : 16*volume m n*z ≤ 1) :
    (n:ℝ)*z ≤ 1/2 := by
  linarith [mul_le_mul_of_nonneg_right G.answers_le hz]

theorem row_cap (h : Fits F G.graph.Adj z L) (hz : 0 ≤ z)
    (hs : 16*volume m n*z ≤ 1) (x : Fin m) : totalRank (answers L x) ≤ d := by
  have ht := G.row_radius hz hs
  exact Correction.general_cap hz (by rw [Fintype.card_fin]; linarith) (row_fits h x)

theorem table_count (L : Table (Node m n) d) :
    totalRank L = (L none).rank + ∑ x, totalRank (answers L x) := by
  simp only [totalRank,Fintype.sum_option,Fintype.sum_prod_type,answers]

theorem full_count (h : Measurement M) : totalRank (flat M) = m*d := by
  have he (x) : totalRank (M x) = d := (h.clique x).full_iff.mpr (h.full x)
  have hc : totalRank (flat M) = ∑ x, totalRank (M x) := by
    simp only [totalRank,flat,Fintype.sum_prod_type]
  rw [hc]
  simp [he]

theorem anchored_count (K : Table (Fin m × Fin n) d) :
    totalRank (anchored K) = d + totalRank K := by
  rw [totalRank,Fintype.sum_option]
  simp only [anchored,rank_one,Fintype.card_fin,totalRank]

theorem full_score (h : Measurement M) (hd : 0 < d) :
    score (anchored (flat M)) = ((m+1:ℕ):ℝ) := by
  rw [score,anchored_count,full_count h,div_eq_iff (by positivity : (d:ℝ) ≠ 0)]
  push_cast
  ring

end BoundaryDomains.Saturation
