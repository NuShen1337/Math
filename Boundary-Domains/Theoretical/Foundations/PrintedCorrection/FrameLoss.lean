import Theoretical.Foundations.PrintedCorrection.CloneNumbers
import Theoretical.Foundations.Correction.GeneralCap

/-! # Missing dimensions count the common first row only once -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

variable {P : Table (Site k) d}

theorem losses (h : Fits F tests z P) (hz : 0 ≤ z) (hw : ((k:ℝ)+4)*z < 1) :
    total P + loss P = (1+5*(k+3))*d := by
  have hm : frameRank P ≤ d :=
    Correction.general_cap hz (by simpa using hw : Fintype.card (Main k) * z < 1) (main_fits h)
  have he (j) (p) : panelRank P j p ≤ d :=
    Correction.general_cap hz (by simpa [add_comm] using hw :
      Fintype.card (Positions k) * z < 1) (row_fits h j p)
  rw [total,loss,add_add_add_comm,Nat.add_sub_of_le hm,← sum_add_distrib]
  simp only [← sum_add_distrib,Nat.add_sub_of_le (he _ _),sum_const,card_univ,
    extra_count,Fintype.card_fin,smul_eq_mul]
  ring

theorem one_panel {I : Type} [Fintype I] (g : I → Prompt → ℕ) (r : ℕ) (j : I) (p : Prompt)
    (h : g j .r₁ = r) :
    g j p ≤ r + ∑ i, ∑ q : Extra, g i q.val := by
  by_cases hp : p = .r₁
  · rw [hp,h]
    exact Nat.le_add_right _ _
  have ha := single_le_sum (f := fun q : Extra => g j q.val)
    (fun _ _ => Nat.zero_le _) (mem_univ (⟨p,hp⟩ : Extra))
  have hb := single_le_sum (f := fun y : I => ∑ q : Extra, g y q.val)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact (ha.trans hb).trans (Nat.le_add_left _ r)

theorem panel_loss (P : Table (Site k) d) (j : Arm k) (p : Prompt) :
    d - panelRank P j p ≤ loss P := by
  exact one_panel (fun y q => d - panelRank P y q) (d - frameRank P) j p
    (congrArg (d - ·) (frame_count P j))

end BoundaryDomains.PrintedCorrection
