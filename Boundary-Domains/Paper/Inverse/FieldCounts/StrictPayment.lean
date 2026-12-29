import Theoretical.Inverse.FieldCounts.ScaleCost
import Paper.Inverse.FieldRead.StrictRecovery
import Paper.Inverse.Recovery.GlobalRecovery
import Paper.Inverse.Recovery.SharpRecovery

/-! # The unused control weight remains visible after decoding -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Factor Program

variable [Fintype J] {P : Table (Node L) (11*m)} {X : Table J (11*m)}

theorem sharp_field_remainder (h : Fits F (sharpEdge L) 0 (Sum.elim P X))
    {B : ℕ} (hb : 11*2^53 ≤ B) :
    ∃ Y : Table V (m*copies F), Feasible F Y ∧
      totalRank (Sum.elim P X ∘ sharpName L B)*copies F + 11*shortCount L Y 0 +
        ((B-11*2^53)*totalLoss L P)*copies F ≤ quota L B * (11*m)*copies F := by
  obtain ⟨Y,hy,hu⟩ := Compiler.strict_sum h
  have he := control_sum (sharp_control h) (by norm_num)
  refine ⟨Y,hy,?_⟩
  rw [sharp_rank]
  exact scaled_payment _ _ _ _ _ _ _ _ _ _ hb hu he

variable [Fintype V]

theorem remaining_weight (J : Type) [Fintype J] :
    11*(2^53*Fintype.card J) < primaryWeight J := by
  rw [primaryWeight]
  linarith [Nat.zero_le (Fintype.card J)]

theorem global_field_remainder (h : Fits F (sharpEdge L) 0 (Sum.elim P X)) :
    ∃ Y : Table V (m*copies F), Feasible F Y ∧
      totalRank (Sum.elim P X ∘ globalName L)*copies F + 11*shortCount L Y 0 +
        ((primaryWeight J-11*(2^53*Fintype.card J))*globalLoss L P)*copies F ≤
      globalQuota L * (11*m)*copies F := by
  obtain ⟨Y,hy,hu⟩ := Compiler.strict_sum h
  have hc := global_balance L P (mark_cap (layout_fits (sharp_control h)) (by norm_num))
  have hv := hu.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (2^53) (Nat.mul_le_mul_right (copies F) (total_le_global P))) _)
  rw [Nat.mul_assoc (Fintype.card J) (globalLoss L P),← Nat.mul_assoc (2^53)] at hv
  refine ⟨Y,hy,?_⟩
  rw [global_rank]
  exact scaled_payment _ _ _ _ _ _ _ _ _ _ (remaining_weight J).le hv hc

end BoundaryDomains.Compiler
