import Paper.Foundations.FiniteDecision.FullDegree
import Theoretical.Foundations.FiniteDecision.ZeroPrice
import Paper.Inverse.Shortening.Shortening
import Paper.Inverse.FieldCounts.StrictComparison

/-! # Recovering solutions over the original field -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype J] [Fintype V] (f : J → Expr V)
  {p : Fin (rows f).length → Row (Wires f)}

theorem read_model
    (h : ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j))
    (hF : F = .real ∨ F = .complex) (hd : 0 < d)
    (hs : globalQuota p ≤ optimum F (globalEdge p) d 0) :
    ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F f m := by
  obtain ⟨m,rfl⟩ := eleven_dvd hd hs
  have hm := Nat.pos_of_mul_pos_left hd
  have hr := global_field_read (F := F) (L := p) (shorten f) (fun j => h j) hm
  have hc : Factor.copies F = 1 := by rcases hF with rfl|rfl <;> rfl
  rw [hc,mul_one] at hr
  have ht := read_price f F m 0 le_rfl
  rw [mul_zero] at ht
  exact ⟨m,hm,rfl,(zero_cost f hm).mp
    ((ht.trans (hr.trans (sub_nonpos.mpr hs))).antisymm (price_nonneg _ _ _ _))⟩

end BoundaryDomains.FiniteTest
