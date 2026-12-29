import Theoretical.Inverse.Shared.SharedEval

/-! # Adding integer prices and controlling every translated order -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable [Fintype J]

theorem with_units_charge (L : J → Expr V) (k : ℕ) (X : Table V d) :
    numerator (withUnits L k) 0 X = numerator L 0 X + k*d := by
  rw [numerator,Fintype.sum_sum_type]
  simp [withUnits,numerator,eval,badCount_at_zero]

theorem with_units_price (F : Coeff) (L : J → Expr V) (k : ℕ) (hd : 0 < d) :
    price F (withUnits L k) d 0 = price F L d 0 + k := by
  have he (X : Table V d) :
      (numerator (withUnits L k) 0 X : ℝ)/d = (numerator L 0 X : ℝ)/d + k := by
    rw [with_units_charge,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (by positivity)]
  refine le_antisymm ?_ ?_
  · obtain ⟨X,hX,hp⟩ := price_attained F L d 0
    exact (price_le _ _ hX).trans_eq ((he X).trans (by rw [hp]))
  · obtain ⟨X,hX,hp⟩ := price_attained F (withUnits L k) d 0
    rw [← hp,he]
    exact add_le_add (price_le L 0 hX) le_rfl

theorem with_units_best (F : Coeff) (L : J → Expr V) (k : ℕ) :
    best F (withUnits L k) 0 = best F L 0 + k := by
  refine le_antisymm (sub_le_iff_le_add.mp (le_best fun d hd => ?_)) (le_best fun d hd => ?_)
  · rw [sub_le_iff_le_add,← with_units_price F L k hd]
    exact best_le _ _ _ hd
  · rw [with_units_price F L k hd]
    exact add_le_add (best_le _ _ _ hd) le_rfl

theorem zero_price (F : Coeff) (d : ℕ) (V : Type) :
    price F (fun _ : Unit => (Expr.const 0 : Expr V)) d 0 = 0 := by
  refine le_antisymm ((price_le _ _ (feasible_identity _ _)).trans ?_) (price_nonneg _ _ _ _)
  simp [numerator,eval,badCount_at_zero]

end BoundaryDomains.Program
