import Theoretical.Foundations.GroupWitness.ExactCharges
import Theoretical.Foundations.RankObstruction.Integral

/-! # All but the last residual vanish when the total rank equals its rank -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem outside_last {I W : Type} [Fintype I] (f : I → Expr W)
    (X : BoundaryDomains.Table W d) (i : I)
    (h : numerator f 0 X = (eval X (f i)).rank) (j : I) (hj : j ≠ i) :
    eval X (f j) = 0 := by
  simp only [numerator,badCount_at_zero] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  have hz : (∑ k ∈ Finset.univ.erase i, (eval X (f k)).rank) = 0 :=
    Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)
  have hj' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hz
    j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  by_contra hn
  exact (positive_rank_of_ne_zero hn).ne' hj'

theorem uniform_test_bound {I W : Type} [Fintype I] (f : I → Expr W)
    (X : BoundaryDomains.Table W d) (i : I) (h : numerator f 0 X = (eval X (f i)).rank)
    (ht : ‖eval X (f i)‖ < t) (j : I) : ‖eval X (f j)‖ < t := by
  by_cases hj : j = i
  · exact hj.symm ▸ ht
  rw [outside_last f X i h j hj,norm_zero]
  exact (norm_nonneg _).trans_lt ht

end BoundaryDomains.RootTable
