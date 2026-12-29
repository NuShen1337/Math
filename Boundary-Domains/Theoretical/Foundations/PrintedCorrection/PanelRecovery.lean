import Theoretical.Foundations.PrintedCorrection.FrameInjection
import Theoretical.Foundations.FullWindow.WideRecovery
import Theoretical.Foundations.FullWindow.RetainedRows
import Theoretical.Foundations.Correction.ComplementLines
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Rank-preserving orthogonalization of every variable-width row -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

open Saturation Gauge

theorem panel_recovery {X : Table (Positions k) d} (h : Fits F (fun i j => i ≠ j) z X)
    (hz : 0 ≤ z) (hw : ((k:ℝ)+4)*z < 1) :
    ∃ Y : Table (Positions k) d, Clique Y ∧ (∀ i, (Y i).rank = (X i).rank) ∧
      ∀ i, ‖Y i-X i‖ ≤ 2*((k:ℝ)+4)*z := by
  have hs : Controlled univ X z :=
    ⟨fun i _ => h.proj i,fun i _ j _ hij => h.edge i j hij⟩
  have ht : ((↑(k+4:ℕ):ℝ)-1)*z < 1 := by push_cast;linarith
  obtain ⟨Y,hy⟩ := hs.wide_repair hz (by rw [card_univ,width] : (univ : Finset (Positions k)).card ≤ k+4) ht
  refine ⟨Y,⟨fun i => hy.proj i (mem_univ i),fun i j =>
    hy.orth i (mem_univ i) j (mem_univ j)⟩,fun i => hy.ranks i (mem_univ i),?_⟩
  intro i
  have ht' : 0 ≤ ((↑(k+4:ℕ):ℝ)-1)*z := by
    refine mul_nonneg ?_ hz
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  refine (repaired_distance (h.proj i) (hy.proj i (mem_univ i)) (hy.ranks i (mem_univ i))
    ht' (hy.error i (mem_univ i))).trans ?_
  push_cast
  linarith

theorem rank_remainder {Y X : Table (Positions k) d} (hy : Clique Y)
    (hr : ∀ i, (Y i).rank = (X i).rank) :
    (1-∑ i, Y i).rank = d-totalRank X := by
  have h := Residual.complement_rank hy.projection
  rw [hy.rank_total,show totalRank Y = totalRank X by simp only [totalRank,hr]] at h
  omega

theorem scale_large (k : ℕ) (hz : 0 ≤ z) (c : ℕ) :
    z ≤ (scale k hz c).z ∧ 2*((k:ℝ)+4)*z ≤ 21*(scale k hz c).z ∧
      k*(2*((k:ℝ)+4)*z) ≤ 21*(scale k hz c).z := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  simp only [scale]
  rw [← mul_assoc 21,← mul_assoc (k:ℝ)]
  refine ⟨?_,?_,?_⟩
  · exact (le_mul_of_one_le_left hz (by nlinarith))
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hz
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hz

end BoundaryDomains.PrintedCorrection
