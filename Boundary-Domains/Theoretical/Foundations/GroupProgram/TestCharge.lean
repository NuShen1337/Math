import Theoretical.Foundations.GroupProgram.TableLabels
import Theoretical.Foundations.RankObstruction.RankCost
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.Costs.OptimalCut

/-! # Counting multiplication tests with their individual occurrence indices -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table (Register b n) d} {T U V : Table d}

theorem multiplication_value (h : ∀ i g, entry X i g = (tableAt T U V i g).val)
    (i : Fin 3) (g l : K) : eval X (prodTest b n i g l).term =
      (tableAt T U V i (g*l)).val - (tableAt T U V i g).val * (tableAt T U V i l).val := by
  rw [prodTest,record_value]
  exact congrArg₂ (· - ·) (h i _) (congrArg₂ (· * ·) (h i _) (h i _))

theorem multiplication_bill (h : ∀ i g, entry X i g = (tableAt T U V i g).val) :
    tableBill X = errorSum T U V := by
  have hh (i : Fin 3) (g l : K) :
      (eval X (prodTest b n i g l).term).rank = charge (tableAt T U V i) g l := by
    rw [multiplication_value h,← RankCost.neg,neg_sub]
    rfl
  simp only [tableBill,hh,Fin.sum_univ_three]
  rfl

theorem count_occurrences (a : ℕ) (w : Text) (X : BoundaryDomains.Table (Register b n) d) :
    numerator (tests a b n w) 0 X = totalBill a w X := by
  rw [numerator,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,tests,badCount_at_zero,Fintype.card_unit,one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    totalBill,tableBill,wordBill,powerBill]
  omega

end BoundaryDomains.RootTable
