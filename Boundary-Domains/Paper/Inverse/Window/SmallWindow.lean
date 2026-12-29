import Paper.Inverse.Window.CapFormula
import Theoretical.Foundations.Tables.Amplification

/-! # The uniform cap in every physical order -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J]

theorem sharp_order_cap (F : Coeff) (L : J → Row V) (B : ℕ) (hb : 564982 ≤ B)
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    optimum F (sharpGraph L B) (11*m) z ≤ quota L B := by
  obtain ⟨P,X,h,he⟩ := named_optimum F L B (11*m) hz
  rw [← he]
  exact score_ceiling (by positivity) ((Nat.le_add_right _ _).trans (sharp_account h hz ht B hb))

theorem sharp_cap (F : Coeff) (L : J → Row V) (B : ℕ) (hb : 564982 ≤ B)
    (hd : 0 < d) (hz : 0 ≤ z) (ht : z ≤ 1/32768) :
    optimum F (sharpGraph L B) d z ≤ quota L B := by
  exact (optimum_multiple F _ hz hd (m := 11*d) (by positivity) (dvd_mul_left _ _)).trans
    (sharp_order_cap F L B hb hd hz ht)

theorem light_cap (F : Coeff) (L : J → Row V) (hd : 0 < d) (hz : 0 ≤ z) (ht : 10*z < 1) :
    optimum F (lightGraph L) d z ≤ amount L := by
  obtain ⟨P,h,he⟩ := weighted_optimum F (finish L) (occurrence L) d hz
  change optimum F (byOccurrence (finish L) (occurrence L)) d z ≤ _
  rw [← he,← sub_nonneg,light_account h ht hd]
  positivity

end BoundaryDomains.Compiler
