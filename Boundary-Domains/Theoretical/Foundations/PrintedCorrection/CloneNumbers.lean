import Theoretical.Foundations.PrintedCorrection.FrameTests

/-! # Exact accounting for the frame and its five extra rows per reader -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

theorem frame_count (P : Table (Site k) d) (j : Arm k) :
    panelRank P j .r₁ = frameRank P := by
  let e := Equiv.ofBijective _ (slot_bijective j)
  simpa only [panelRank,frameRank,totalRank,Function.comp_apply,row_frame,e,
    Equiv.ofBijective_apply] using e.sum_comp (fun i => (P (.inl i)).rank)

theorem clone_count (P : Table (Site k) d) (hn : 4 ≤ n) :
    totalRank (P ∘ (label (n := n))) + 4 * (P (.inl 0)).rank = n * total P := by
  have he : frameRank P =
      (P (.inl 0)).rank + ∑ j : Arm k, (P (.inl j.succ)).rank := Fin.sum_univ_succ _
  rw [total,he]
  unfold panelRank totalRank
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Function.comp_apply,label,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,← mul_sum]
  have hh : (n-4)*(P (.inl 0)).rank + 4*(P (.inl 0)).rank = n*(P (.inl 0)).rank := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hn]
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem weight_bound (l : ℕ) (hl : 4 ≤ l) : 21797 ≤ weight l := by
  have he : 8 ≤ e l := by unfold e; omega
  unfold weight K u b
  omega

theorem size (k : ℕ) (hn : 4 ≤ n) :
    Fintype.card (Copies k n) + 4 = n * (1+5*(k+3)) * (k+4) := by
  simp only [Copies,Fintype.card_sum,Fintype.card_prod,extra_count,Fintype.card_fin,
    Fintype.card_bool,show 2*2+k = k+4 by omega]
  rw [show n-4 + (k+3)*n + (k+3)*(5*((k+4)*n)) + 4 =
    (n-4+4) + (k+3)*n + (k+3)*(5*((k+4)*n)) by omega,Nat.sub_add_cancel hn]
  ring

end BoundaryDomains.PrintedCorrection
