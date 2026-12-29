import Theoretical.Foundations.GroupProgram.TableLabels
import Theoretical.Foundations.RankObstruction.RankCost

/-! # The discrepancy at the last target is bounded by all the word tests -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem residual_chain (k : ℕ) (X Y L : ℕ → Sq d) (he : X k = Y k)
    (hy : ∀ j < k, Y j = L j * Y (j+1)) :
    (X 0 - Y 0).rank ≤ ∑ j : Fin k, (X j.val - L j.val * X (j.val+1)).rank := by
  induction k generalizing X Y L with
  | zero => simp [he]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    refine (RankCost.triangle _ (L 0 * X 1) _).trans (Nat.add_le_add le_rfl ?_)
    rw [hy 0 (by omega),← mul_sub]
    exact (rank_mul_le_right _ _).trans (ih (fun j => X (j+1)) (fun j => Y (j+1))
      (fun j => L (j+1)) he fun j hj => hy (j+1) (by omega))

variable {X : BoundaryDomains.Table (Register b n) d} {w : Text}

theorem partial_start (w : Text) (i : Fin b) :
    (partialName n w i 0).read X = target X := by
  rw [partialName,ite_eq_left rfl]
  rfl

theorem partial_end (n : ℕ) (w : Text) (i : Fin b) :
    partialName n w i (n+1) = nameRoot b n (atLetter w (n+1)) := by
  rw [partialName,ite_eq_right (by omega),dite_eq_right (by omega)]

theorem recover_word (hw : w.length = n+2) (hx : Feasible F X) (i : Fin b) :
    wordError (readTable hx 0) (readTable hx 1) (readTable hx 2) w (target X) ≤
      wordBill w X i := by
  let Y := tailValue (readTable hx 0) (readTable hx 1) (readTable hx 2) w
  let D (k : ℕ) := (partialName n w i k).read X
  let L (k : ℕ) := (nameRoot b n (atLetter w k)).read X
  have he : D (n+1) = Y (n+1) := by
    rw [show D (n+1) = L (n+1) from congrArg (fun v => Atom.read v X) (partial_end n w i)]
    exact (read_letter hx _).trans (tail_last _ _ _ hw).symm
  have hy (k : ℕ) (hk : k < n+1) : Y k = L k * Y (k+1) := by
    unfold Y L
    rw [read_letter hx,tail_step _ _ _ (show k < w.length by omega)]
  have hr := residual_chain (n+1) D Y L he hy
  rw [show D 0 = target X from partial_start w i] at hr
  simp only [wordBill,wordTest,record_value]
  exact hr

end BoundaryDomains.RootTable
