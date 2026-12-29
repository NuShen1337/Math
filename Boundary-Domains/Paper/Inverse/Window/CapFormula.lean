import Paper.Inverse.Window.PrivateCap
import Theoretical.Inverse.CostGraph.Excess
import Statement.Inverse.GraphScore.LightData

/-! # Charge every missing column before optimizing -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J]

theorem control_sum (h : Fits F (setup L).control z P) (hz : 10*z < 1) :
    totalRank (P ∘ occurrence L) + totalLoss L P = amount L * d := by
  exact lost_columns P (mark_cap (layout_fits h) hz)

theorem light_account (h : Fits F (finish L) z P) (hz : 10*z < 1) (hd : 0 < d) :
    (amount L : ℝ) - score (P ∘ occurrence L) = (totalLoss L P : ℝ)/d := by
  have hc : Fits F (setup L).control z P :=
    ⟨h.proj,h.coeff,fun _ _ he => h.edge _ _ (Or.inl he)⟩
  have he : (totalRank (P ∘ occurrence L) : ℝ) + totalLoss L P = (amount L:ℝ)*d :=
    by exact_mod_cast control_sum hc hz
  rw [score]
  field_simp
  linarith

theorem sharp_account {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/32768)
    (B : ℕ) (hb : 564982 ≤ B) :
    totalRank (Sum.elim P X ∘ sharpName L B) + (B-564982)*totalLoss L P ≤
      quota L B * (11*m) := by
  exact sharp_margin B 51362 hb (data_rank h hz ht)
    (mark_cap (layout_fits (sharp_control h)) (by linarith))

theorem score_ceiling {I : Type} [Fintype I] {P : Table I d} {q : ℕ}
    (hd : 0 < d) (h : totalRank P ≤ q*d) : score P ≤ q := by
  rw [score,div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem score_saturation {I : Type} [Fintype I] {P : Table I d} {q : ℕ}
    (hd : 0 < d) (h : totalRank P = q*d) : score P = q := by
  rw [score,div_eq_iff (by positivity)]
  exact_mod_cast h

end BoundaryDomains.Compiler
