import Paper.Inverse.Recovery.RankRecovery
import Theoretical.Inverse.Recovery.TotalPrice
import Paper.Inverse.SharedScore.GlobalPrice
import Paper.Inverse.SharedScore.GlobalCap

/-! # Exact recovery for the control weights of Volume I -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

open Program

theorem global_remainder {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    ∃ U : V → Forms.Frame m, totalRank (Sum.elim P X ∘ globalName L) +
      11*shortCount L (tuple U) (2^107*z) +
        (primaryWeight J-11*(2^53*Fintype.card J))*globalLoss L P ≤
      globalQuota L * (11*m) := by
  obtain ⟨U,hu⟩ := rank_sum h hz ht
  have hc := global_balance L P (mark_cap (layout_fits (sharp_control h)) (by linarith))
  have hv := hu.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (2^53) (total_le_global P)) _)
  rw [← Nat.mul_assoc] at hv
  have hb : 11*(2^53*Fintype.card J) ≤ primaryWeight J := by
    rw [primaryWeight]
    linarith [Nat.zero_le (Fintype.card J)]
  refine ⟨U,?_⟩
  rw [global_rank]
  have he := paid_columns _ (totalRank (P ∘ singleOccurrence L)) _ _ _ _ _ _ hb hv
  rw [hc] at he
  exact he.trans_eq (by unfold globalQuota;ring)

theorem global_reverse (f : J → Expr V)
    (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    price .complex f m (2^107*z) ≤ (globalQuota L:ℝ) - optimum F (globalEdge L) (11*m) z := by
  obtain ⟨P,X,hp,he⟩ := global_optimum F L (11*m) hz
  obtain ⟨U,hu⟩ := global_remainder hp hz ht
  rw [← he]
  exact (le_add_of_nonneg_right (by positivity)).trans (data_price f h hm hu)

theorem global_exact (f : J → Expr V)
    (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j)) (hm : 0 < m) :
    (globalQuota L:ℝ) - optimum .complex (globalEdge L) (11*m) 0 =
      price .complex f m 0 := by
  have ht := global_reverse (F := .complex) f h hm (le_refl 0) (by norm_num)
  rw [mul_zero] at ht
  exact (global_price L f h hm le_rfl).antisymm ht

end BoundaryDomains.Compiler
