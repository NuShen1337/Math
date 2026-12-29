import Statement.Inverse.SharedScore.GlobalData

/-! # The multiplicity and score of the control cliques counted once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem global_size : Fintype.card (GlobalGraph L) = 11 * globalQuota L := by
  have hk : Fintype.card Slot = 11 := by simp [Slot,Answer,Fintype.card_sum]
  unfold GlobalGraph SingleControl globalQuota
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,hk]
  simp only [Axis,Fintype.card_fin]
  ring

theorem global_rank :
    totalRank (Sum.elim P X ∘ globalName L) =
      primaryWeight J * totalRank (P ∘ singleOccurrence L) + 11 * totalRank X := by
  unfold totalRank
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Function.comp_apply,globalName,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,Axis,Finset.mul_sum]

theorem single_rank :
    totalRank (P ∘ singleOccurrence L) = ∑ b, totalRank (P ∘ (setup L).layout.label b) := by
  unfold totalRank
  rw [Fintype.sum_prod_type]
  rfl

theorem global_balance (hc : ∀ b, totalRank (P ∘ (setup L).layout.label b) ≤ d) :
    totalRank (P ∘ singleOccurrence L) + globalLoss L P = Fintype.card (Label L)*d := by
  rw [single_rank,globalLoss,← Finset.sum_add_distrib]
  have he (b) : totalRank (P ∘ (setup L).layout.label b) +
      markLost (setup L).layout P b = d := Nat.add_sub_of_le (hc b)
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem global_full (a : J → ℕ) {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hr : ∀ j, (X j).rank + a j = m)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = 11*m) :
    totalRank (Sum.elim P X ∘ globalName L) + 11 * ∑ j, a j = globalQuota L * (11*m) := by
  have ht : totalRank X + ∑ j, a j = Fintype.card J * m := by
    rw [totalRank,← Finset.sum_add_distrib]
    simp only [hr,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [global_rank,single_rank,add_assoc,← mul_add,ht,globalQuota]
  simp only [hf,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  ring

end BoundaryDomains.Compiler
