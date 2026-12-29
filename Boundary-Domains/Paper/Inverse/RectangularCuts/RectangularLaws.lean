import Theoretical.Inverse.RectangularCuts.ThresholdRules
import Theoretical.Inverse.Orders.Cover

/-! # Exact rectangular count rules under addition, multiplication and scaling -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m n k l : ℕ} {s t : ℝ}

theorem rectangular_add (A B : Block ℂ m n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rectangularCount (A+B) (s+t) ≤ rectangularCount A s + rectangularCount B t := by
  obtain ⟨R,hr,hk⟩ := column_cut A hs
  obtain ⟨S,hS,hj⟩ := column_cut B ht
  refine (column_bound (R:=R+S) ?_).trans ((rank_add_bound R S).trans (Nat.add_le_add hk hj))
  rw [show A+B-(R+S)=A-R+(B-S) by abel]
  exact (norm_add_le _ _).trans (add_le_add hr hS)

theorem rectangular_contract {L : Block ℂ k m} {R : Block ℂ n l} (A : Block ℂ m n)
    (hl : ‖L‖ ≤ 1) (hr : ‖R‖ ≤ 1) (ht : 0 ≤ t) :
    rectangularCount (L*A*R) t ≤ rectangularCount A t := by
  exact (column_right _ hr ht).trans (column_left _ hl ht)

theorem rectangular_scale (A : Block ℂ m n) {c : ℂ} (hc : c ≠ 0) (ht : 0 ≤ t) :
    rectangularCount (c • A) (‖c‖*t) = rectangularCount A t := by
  refine le_antisymm (column_scale A hc ht) ?_
  have h := column_scale (c • A) (inv_ne_zero hc) (mul_nonneg (norm_nonneg c) ht)
  rwa [inv_smul_smul₀ hc,norm_inv,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)] at h

end BoundaryDomains.Program
