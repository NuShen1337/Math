import Theoretical.Foundations.FiniteTestAssembly.ExpandPrice
import Paper.Foundations.FiniteDecision.ReadUnitaries
import Paper.Foundations.FiniteDecision.ScalarWrite

/-! # Writing and reading exact solutions of a replicated presentation -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

variable [Fintype J] [Fintype V] [Fintype I] {r : SectionRows L}
  (h : ∀ i, ∀ {d : ℕ} (X : Table (Wires L) d), (r i).value X = eval X (shorten L i))

include h

theorem assembled_model (hm : 0 < m) (hs : HasModel .complex (family q L) m) :
    optimum .complex (globalEdge (sectionImage q L r)) (11*m) 0 =
      globalQuota (sectionImage q L r) := by
  have ht := global_exact (L := sectionImage q L r) (sectionLaws q L)
    (fun j X => batch_value (widened q L) h j X) hm
  rw [family_zero q L hs] at ht
  exact (sub_eq_zero.mp ht).symm

theorem model_from_assembly (hF : F = .real ∨ F = .complex) (hd : 0 < d)
    (hs : globalQuota (sectionImage q L r) ≤ optimum F (globalEdge (sectionImage q L r)) d 0) :
    ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (family q L) m := by
  obtain ⟨m,rfl⟩ := eleven_dvd hd hs
  have hm := Nat.pos_of_mul_pos_left hd
  have hr := global_field_read (F := F) (L := sectionImage q L r) (sectionLaws q L)
    (fun j X => batch_value (widened q L) h j X) hm
  have hc : Factor.copies F = 1 := by rcases hF with rfl|rfl <;> rfl
  rw [hc,mul_one] at hr
  have ht := family_price q L F m 0 le_rfl
  rw [mul_zero] at ht
  exact ⟨m,hm,rfl,(zero_cost _ hm).mp
    ((ht.trans (hr.trans (sub_nonpos.mpr hs))).antisymm (price_nonneg _ _ _ _))⟩

end BoundaryDomains.Template
