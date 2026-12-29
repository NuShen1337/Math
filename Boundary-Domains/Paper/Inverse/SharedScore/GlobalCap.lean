import Paper.Inverse.Window.SmallWindow
import Theoretical.Inverse.SharedScore.SharedTable
import Theoretical.Inverse.SharedScore.Dominance
import Theoretical.Inverse.SharedScore.GlobalCount

/-! # Score cap in every physical order for the weights of Volume I -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

theorem global_account {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    totalRank (Sum.elim P X ∘ globalName L) + 2^100*globalLoss L P ≤
      globalQuota L * (11*m) := by
  have hu := data_sum P X m 51362 (data_rank h hz ht)
  have hr := total_le_global P
  have hl := global_balance L P (mark_cap (layout_fits (sharp_control h)) (by linarith))
  rw [global_rank]
  calc
    _ ≤ primaryWeight J * totalRank (P ∘ singleOccurrence L) +
        11*(Fintype.card J*m + 51362*(Fintype.card J * globalLoss L P)) +
        2^100*globalLoss L P := by
      have hv := hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 51362 hr) _)
      gcongr
    _ ≤ primaryWeight J * (totalRank (P ∘ singleOccurrence L) + globalLoss L P) +
        Fintype.card J*(11*m) := by
      rw [primaryWeight]
      linarith only [Nat.zero_le (Fintype.card J * globalLoss L P)]
    _ = _ := by rw [hl,globalQuota];ring

theorem global_order_cap (F : Coeff) (L : J → Row V)
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    optimum F (globalEdge L) (11*m) z ≤ globalQuota L := by
  obtain ⟨P,X,h,he⟩ := global_optimum F L (11*m) hz
  rw [← he]
  exact score_ceiling (by positivity) ((Nat.le_add_right _ _).trans (global_account h hz ht))

theorem global_cap (F : Coeff) (L : J → Row V)
    (hd : 0 < d) (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    optimum F (globalEdge L) d z ≤ globalQuota L := by
  exact (optimum_multiple F _ hz hd (m := 11*d) (by positivity) (dvd_mul_left _ _)).trans
    (global_order_cap F L hd hz ht)

end BoundaryDomains.Compiler
