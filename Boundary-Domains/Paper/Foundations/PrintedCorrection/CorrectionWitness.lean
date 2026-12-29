import Paper.Foundations.PrintedCorrection.CorrectionRows

/-! # The rational order witness attains exactly the prescribed deduction -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

theorem full_count {P : Table (Site k) (k+4)}
    (ha : ∀ i, (P (.inl i)).rank = 1)
    (hp : ∀ j p, panelRank P j p = k+4) :
    totalRank (P ∘ (label (n := weight (k+4)))) + 4 = quota (k+4)*(k+4) := by
  have hn : 4 ≤ weight (k+4) := (by decide : 4 ≤ 21797).trans (weight_bound _ (by omega))
  have hm : frameRank P = k+4 := by simp [frameRank,totalRank,ha]
  have he := clone_count P hn
  rw [ha,mul_one,total,hm] at he
  simp only [hp,sum_const,card_univ,extra_count,Fintype.card_fin,smul_eq_mul] at he
  rw [he,quota,show k+4-1 = k+3 by omega]
  ring

theorem order_witness (F : Coeff) (k : ℕ) :
    ∃ T : Table (Copies k (weight (k+4))) (k+4),
      Fits F (graph k (weight (k+4))).Adj 0 T ∧
      score T = (quota (k+4):ℝ) - 4/((k:ℝ)+4) := by
  choose Y hy he hf using fun j : Arm k => coordinate_rows F j
  have h := put_fits hy he
  refine ⟨_,lift_graph h (weight (k+4)),?_⟩
  have ht := congrArg (Nat.cast : ℕ → ℝ) (full_count (P := put Y)
    (fun i => Correction.line_rank i) (put_full he hf))
  push_cast at ht
  unfold score
  push_cast
  rw [div_eq_iff (by positivity)]
  field_simp
  linarith

end BoundaryDomains.PrintedCorrection
