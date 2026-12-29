import Statement.Inverse.Repair.ChargesData
import Theoretical.Inverse.GraphScore.OccurrenceRanks

/-! # The sum of the per-equation losses counts each occurrence exactly once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem missing_contains (P : Table (Node L) d) (j : J) (b : Bill (L j)) :
    markLost (setup L).layout P (markAt L j b) ≤ missing L P j := by
  exact Finset.single_le_sum (f := fun b => markLost (setup L).layout P (markAt L j b))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem local_total (P : Table (Node L) d)
    (hc : ∀ b, totalRank (P ∘ (setup L).layout.label b) ≤ d) (j : J) :
    (∑ b, totalRank (P ∘ entry L ⟨j,b⟩)) + missing L P j = Fintype.card (Bill (L j)) * d := by
  rw [missing,← Finset.sum_add_distrib]
  have he (b : Bill (L j)) : totalRank (P ∘ entry L ⟨j,b⟩) +
      markLost (setup L).layout P (markAt L j b) = d :=
    Nat.add_sub_of_le (hc _)
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem lost_columns [Fintype J] (P : Table (Node L) d)
    (hc : ∀ b, totalRank (P ∘ (setup L).layout.label b) ≤ d) :
    totalRank (P ∘ occurrence L) + totalLoss L P = amount L * d := by
  rw [occurrence_rank,totalLoss,Fintype.sum_sigma,← Finset.sum_add_distrib]
  simp only [fun j => local_total P hc j,← Finset.sum_mul]
  unfold amount Stamp
  rw [Fintype.card_sigma]

end BoundaryDomains.Compiler
