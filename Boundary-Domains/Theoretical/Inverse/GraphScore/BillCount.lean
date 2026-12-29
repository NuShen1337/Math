import Statement.Inverse.GraphScore.BillData
import Theoretical.Inverse.Axes.LayoutSlot
import Theoretical.Inverse.TestGraphs.Distinguished

/-! # The 55 references, 45 triangles and the bound of 3161 cliques -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

theorem reference_count : Fintype.card Ref = 55 := by
  decide

theorem triangle_count : Fintype.card Triangle = 45 := by
  decide

theorem trial_count (p : Row V) :
    Fintype.card (RowTrial p) = 45 + (Fintype.card (Use p) + 2) := by
  unfold RowTrial
  rw [Fintype.card_sum,Fintype.card_sum,triangle_count,Fintype.card_bool]

theorem core_count (p : Row V) :
    Fintype.card (RowCore p) = 55 + (p.variables.card + Fintype.card (Use p)) := by
  unfold RowCore
  rw [Fintype.card_sum,Fintype.card_sum,reference_count,Fintype.card_coe]

theorem bill_count (p : Row V) :
    Fintype.card (Bill p) = 1 + 5 * Fintype.card (RowCore p) + 51 * Fintype.card (RowTrial p) := by
  simp only [Bill,ControlMark,Mark,Hold,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,extra_card]
  ring

theorem bill_bound (p : Row V) : Fintype.card (Bill p) ≤ 3161 := by
  rw [bill_count,trial_count,core_count]
  have hv := p.variable_bound
  have hx := p.use_bound
  omega

variable [Fintype J] (L : J → Row V)

theorem amount_bound : amount L ≤ 3161 * Fintype.card J := by
  unfold amount Stamp
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun j _ => bill_bound (L j)).trans (by simp [Nat.mul_comm])

theorem light_size : Fintype.card (Light L) = 11 * amount L := by
  unfold Light
  have hk : Fintype.card Slot = 11 := by simp [Slot,Answer,Fintype.card_sum]
  rw [Fintype.card_prod,hk,Nat.mul_comm]
  rfl

end BoundaryDomains.Compiler
