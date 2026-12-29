import Theoretical.Foundations.Saturation.StrategyCharge
import Theoretical.Foundations.Saturation.AcceptedRows

/-! # A rank loss charged once to each supported rejected answer pair -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem flat_violations (G : Arena m n) (M : Strategy m n d) :
    (violations G.forbidden (flat M) 0 : ℝ) =
      ∑ x, ∑ y, ∑ a, ∑ b, if G.rejects x y a b then ((M x a*M y b).rank : ℝ) else 0 := by
  rw [violations,sum_comm]
  simp only [Fintype.sum_prod_type,flat,Arena.forbidden,badCount_at_zero,Nat.cast_sum,
    apply_ite Nat.cast,Nat.cast_zero]
  exact sum_congr rfl fun _ _ => sum_comm

theorem directed_charge (hM : Measurement M) (hc : G.compatible M)
    (ht : ∀ x y, 0 < G.weight x y → t ≤ (G.weight x y:ℝ)) :
    t * ((violations G.forbidden (flat M) 0 : ℝ)/d) ≤ G.loss M := by
  rw [flat_violations]
  simp only [Arena.loss,Arena.lossAt,← mul_div_assoc,mul_sum,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun a _ =>
    sum_le_sum fun b _ => per_reject hM hc ht x y a b

end BoundaryDomains.Saturation
