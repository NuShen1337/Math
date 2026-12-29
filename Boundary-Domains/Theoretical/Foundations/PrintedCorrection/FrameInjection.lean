import Statement.Foundations.PrintedCorrection.FrameSum
import Theoretical.Inverse.GraphScore.SimpleReader

/-! # The four selected lines and the k remaining lines form exactly one frame -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

theorem width (k : ℕ) : Fintype.card (Positions k) = k+4 := by
  simp [Positions,Answer,Nat.add_comm]

theorem extra_count : Fintype.card Extra = 5 := by
  decide

theorem slot_injective (j : Arm k) : Function.Injective (slot j) := by
  rintro (⟨(_|_),(_|_)⟩|i) (⟨(_|_),(_|_)⟩|u) h <;>
    simp only [slot,Fin.succ_inj,Fin.succAbove_right_inj] at h <;>
      simp [Fin.ne_succAbove,Fin.succAbove_ne] at * <;> first | assumption | skip
  all_goals have ht := congrArg Fin.val h; simp at ht

theorem slot_bijective (j : Arm k) : Function.Bijective (slot j) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨slot_injective j,by rw [width,Fintype.card_fin]⟩

theorem pick_injective (j : Arm k) : Function.Injective (pick j) := by
  intro a b h
  exact Sum.inl.inj (slot_injective j h)

theorem row_frame (j : Arm k) (i : Positions k) : row j .r₁ i = .inl (slot j i) := by
  cases i <;> simp [row]

theorem row_injective (j : Arm k) (p : Prompt) : Function.Injective (row j p) := by
  by_cases hp : p = .r₁
  · subst p
    exact fun i t h => slot_injective j (Sum.inl.inj (by simpa only [row_frame] using h))
  rintro (a|i) (b|u) h <;> simp [row,hp,(slot_injective j).eq_iff] at * <;> assumption

theorem cross_ne (j : Arm k) (p q : Prompt) (hne : p ≠ q) (x y : Answer) :
    row j p (.inl x) ≠ row j q (.inl y) := by
  simp only [row]
  split_ifs <;> simp_all

end BoundaryDomains.PrintedCorrection
