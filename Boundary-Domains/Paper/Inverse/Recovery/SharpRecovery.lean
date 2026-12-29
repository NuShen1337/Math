import Paper.Inverse.Recovery.RankRecovery
import Theoretical.Inverse.Recovery.TotalPrice
import Paper.Inverse.Window.CapFormula
import Paper.Inverse.GraphScore.GateForward

/-! # The reverse inequality and the full threshold interval of Volume II -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Program

variable [Fintype J]

theorem sharp_remainder {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/2^102)
    {B : ℕ} (hb : 11*2^53 ≤ B) :
    ∃ U : V → Forms.Frame m, totalRank (Sum.elim P X ∘ sharpName L B) +
      11*shortCount L (tuple U) (2^107*z) + (B-11*2^53)*totalLoss L P ≤
        quota L B * (11*m) := by
  obtain ⟨U,hu⟩ := rank_sum h hz ht
  have he := control_sum (sharp_control h) (by linarith)
  refine ⟨U,?_⟩
  rw [sharp_rank]
  have hv := paid_columns B (totalRank (P ∘ occurrence L)) (totalLoss L P) _ _ _ _ _ hb hu
  rw [he] at hv
  exact hv.trans_eq (by unfold quota;ring)

theorem sharp_reverse (f : J → Expr V) {B : ℕ} (hb : 11*2^53 ≤ B)
    (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    price .complex f m (2^107*z) ≤ (quota L B:ℝ) - optimum F (sharpGraph L B) (11*m) z := by
  obtain ⟨P,X,hp,he⟩ := named_optimum F L B (11*m) hz
  obtain ⟨U,hu⟩ := sharp_remainder hp hz ht hb
  rw [← he]
  have ha := data_price (U := U) (S := Sum.elim P X ∘ sharpName L B) f h hm hu
  apply le_trans _ ha
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

theorem sharp_comparison (f : J → Expr V)
    (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    price .complex f m (2^107*z) ≤ (quota L (2^240):ℝ) -
      optimum .complex (sharpGraph L (2^240)) (11*m) z ∧
    (quota L (2^240):ℝ) - optimum .complex (sharpGraph L (2^240)) (11*m) z ≤
      price .complex f m z := by
  exact ⟨sharp_reverse f (by decide) h hm hz ht,sharp_price L f _ h hm hz⟩

end BoundaryDomains.Compiler
