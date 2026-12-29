import Statement.Foundations.FiniteDecision.ElevenData
import Theoretical.Inverse.GraphScore.BillCount
import Theoretical.Inverse.Shortening.ShortEquation
import Theoretical.Inverse.Shortening.ShortList

/-! # A quadratic bound for the eleven-axis graph -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Reader

variable [Fintype J]

theorem auxiliary_size (e : Expr V) :
    Fintype.card (oneEquation e).Aux ≤ equationCost e := by
  have ha := (equation_size (terms e)).2
  rw [Fintype.card_fin] at ha
  unfold equationCost oneEquation
  omega

theorem wire_count (f : J → Expr V) [Fintype V] :
    Fintype.card (Wires f) ≤ Fintype.card V + budget f := by
  unfold Wires Bundle
  rw [Fintype.card_sum,Fintype.card_sigma]
  exact Nat.add_le_add_left (le_trans
    (Finset.sum_le_sum fun j _ => auxiliary_size (f j)) (Nat.le_add_left _ _)) _

theorem support_count (p : J → Row V) : Fintype.card (Copies p) ≤ 8 * Fintype.card J := by
  unfold Copies
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun j _ => (p j).use_bound).trans (by simp [Nat.mul_comm])

variable [Fintype V]

theorem mark_count (p : J → Row V) :
    Fintype.card (Compiler.Label p) ≤ 2600 + 5*Fintype.card V + 550*Fintype.card J := by
  simp only [Compiler.Label,ControlMark,Mark,Hold,Fintype.card_option,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,extra_card]
  simp only [reference_count,triangle_count,
    Fintype.card_bool]
  have := support_count p
  omega

theorem quota_bound (p : J → Row V) (h : Fintype.card V ≤ n + k) (h' : Fintype.card J ≤ k) :
    globalQuota p ≤ quotaBound n k := by
  have hc : Fintype.card (Compiler.Label p) ≤ 2600 + 5*n + 600*k := by
    have := mark_count p
    omega
  unfold globalQuota primaryWeight quotaBound
  gcongr

end BoundaryDomains.FiniteTest
