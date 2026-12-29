import Statement.Foundations.FiniteTestTemplates.CopyFrames
import Paper.Foundations.FiniteTestTemplates.TemplatePrices
import Theoretical.Foundations.FiniteTestTemplates.RowRelabel
import Paper.Foundations.FiniteDecision.ReadUnitaries
import Theoretical.Foundations.FiniteDecision.LiftScalar

/-! # From a perfect table to a solution over the same field -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

set_option synthInstance.maxSize 2048

variable [Fintype V] [Fintype J] (q : J → Clause V) {r : FixedRows}

theorem model_from_layout (h : Realizes r)
    (hF : F = .real ∨ F = .complex) (hd : 0 < d)
    (hs : globalQuota (columns q r) ≤ optimum F (globalEdge (columns q r)) d 0) :
    ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (presentation q) m := by
  obtain ⟨m,rfl⟩ := eleven_dvd hd hs
  have hm := Nat.pos_of_mul_pos_left hd
  have ht := global_field_read (F := F) (L := columns q r) (stacked q (shorten laws))
    (fun j X => column_value q h j X) hm
  have hc : Factor.copies F = 1 := by rcases hF with rfl|rfl <;> rfl
  rw [hc,mul_one] at ht
  have hu := read_cost q F m 0 le_rfl
  rw [mul_zero] at hu
  exact ⟨m,hm,rfl,(zero_cost _ hm).mp
    ((hu.trans (ht.trans (sub_nonpos.mpr hs))).antisymm (price_nonneg _ _ _ _))⟩

theorem template_scalar (h : Realizes r) (hs : Solvable q) :
    globalQuota (columns q r) ≤ optimum .complex (globalEdge (columns q r)) 11 0 := by
  have ht := global_exact (L := columns q r) (stacked q (shorten laws))
    (fun j X => column_value q h j X) (by decide : 0 < 1)
  rw [written_cost q (lift_real_solution hs 1)] at ht
  exact (sub_eq_zero.mp ht).le

end BoundaryDomains.Template
