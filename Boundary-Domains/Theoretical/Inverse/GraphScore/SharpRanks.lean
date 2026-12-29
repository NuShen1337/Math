import Statement.Inverse.GraphScore.SharpData
import Theoretical.Inverse.GraphScore.BillCount
import Theoretical.Inverse.GraphScore.OccurrenceRanks

/-! # The old weights and the factor eleven on the new vertices -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

variable [Fintype J] (B : ℕ)

theorem sharp_size : Fintype.card (Sharp L B) = 11 * quota L B := by
  unfold Sharp quota
  rw [Fintype.card_sum,Fintype.card_prod,light_size,Fintype.card_prod,Fintype.card_fin]
  simp only [Axis,Fintype.card_fin]
  ring

theorem sharp_rank :
    totalRank (Sum.elim P X ∘ sharpName L B) =
      B * totalRank (P ∘ occurrence L) + 11 * totalRank X := by
  unfold totalRank
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Function.comp_apply,sharpName,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,Axis,Finset.mul_sum]

theorem sharp_count {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (a : J → ℕ) (hr : ∀ j, (X j).rank + a j = m)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = 11*m) :
    totalRank (Sum.elim P X ∘ sharpName L B) + 11 * ∑ j, a j = quota L B * (11*m) := by
  have ht : totalRank X + ∑ j, a j = Fintype.card J * m := by
    rw [totalRank,← Finset.sum_add_distrib]
    simp only [hr,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [sharp_rank,occurrence_full L P hf,add_assoc,← mul_add,ht,quota]
  ring

end BoundaryDomains.Compiler
