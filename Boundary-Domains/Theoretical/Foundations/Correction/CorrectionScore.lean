import Theoretical.Foundations.Correction.ExposedEdge

/-! # Independent copies and the four removed copies of the first axis -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem occurrence_count (P : Table (Site k) d) (hn : 4 ≤ n) :
    totalRank (P ∘ (label (n := n))) + 4 * (P (.inl 0)).rank =
      n * (totalRank (P ∘ Sum.inl) + ∑ j, ∑ p, totalRank (P ∘ atPair j ∘ block p)) := by
  have he : totalRank (P ∘ Sum.inl) =
      (P (.inl 0)).rank + ∑ j : Fin k, (P (.inl j.succ)).rank := Fin.sum_univ_succ _
  rw [he]
  unfold totalRank
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Function.comp_apply,label,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,← mul_sum]
  have h : (n-4)*(P (.inl 0)).rank + 4*(P (.inl 0)).rank = n*(P (.inl 0)).rank := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hn]
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem exact_count (P : Table (Site k) (k+1)) (hn : 4 ≤ n)
    (h : ∀ i, (P (.inl i)).rank = 1)
    (ht : ∀ j p, totalRank (P ∘ atPair j ∘ block p) = k+1) :
    totalRank (P ∘ (label (n := n))) + 4 = cap k n * (k+1) := by
  have hm : totalRank (P ∘ Sum.inl) = k+1 := by simp [totalRank,h]
  have he := occurrence_count P hn
  simp only [hm,ht,h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  rw [he,cap]
  ring

end BoundaryDomains.Correction
