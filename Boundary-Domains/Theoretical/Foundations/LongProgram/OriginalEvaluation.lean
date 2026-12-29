import Statement.Foundations.LongProgram.OriginalTests
import Theoretical.Foundations.GroupProgram.RankBudget
import Theoretical.Inverse.Averages.GateEval

/-! # Evaluating the 720-letter expression on the original variables -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table OriginalVar d}

theorem original_quartic_eval (X : BoundaryDomains.Table OriginalVar d) :
    eval X originalQuartic = quartic (X none) := by
  simp [originalQuartic,originalDiff,eval,quartic,pow_succ,sub_eq_add_neg,Matrix.mul_assoc]

theorem original_word_eval {Y : BoundaryDomains.Table (Register b n) d}
    (h : ∀ i, X (originalPort i) = Y i) (w : Text) :
    eval X (originalWord b n w) = (w.map fun s => (nameRoot b n s).read Y).prod := by
  induction w with
  | nil => simp [originalWord,eval]
  | cons s w ih =>
    change ((nameRoot b n s).rename originalPort).read X * eval X (originalWord b n w) =
      (nameRoot b n s).read Y * (w.map fun r => (nameRoot b n r).read Y).prod
    rw [rename_atom _ h,ih]

theorem original_word_read (b n : ℕ) (hx : Feasible F X) (w : Text) :
    let h : Feasible F (fun i : Register b n => X (originalPort i)) := fun _ => hx _
    eval X (originalWord b n w) = tailValue (readTable h 0) (readTable h 1) (readTable h 2) w 0 := by
  intro h
  rw [original_word_eval (X := X) (Y := fun i : Register b n => X (originalPort i))
    (fun _ => rfl),tailValue,List.drop_zero]
  simp only [read_letter h]

theorem original_last (a b : ℕ) (X : BoundaryDomains.Table OriginalVar d) :
    eval X (originalTests a b (.inr (.inr ()))) = quartic (X none) := by
  exact original_quartic_eval X

end BoundaryDomains.RootTable
