import Statement.Foundations.AttainedScope.IntegerThreshold
import Theoretical.Foundations.Tables.Optimality
import Theoretical.Foundations.Oracle.NatRules

/-! # Negative thresholds and zero have the same witnesses in each order -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {T : Graph} {m n i j p r b d : ℕ}

theorem projective_nonnegative (a : Board) (d : ℕ) :
    0 ≤ projective .complex (signed a) (response a) d := by
  obtain ⟨P,_,he⟩ := optimum_attained .complex (conflict (signed a) (response a)).Adj d
    (le_refl 0)
  unfold projective
  rw [← he]
  have := score_nonneg P
  split <;> positivity

theorem truncate_run : Run Zero truncate := by
  exact Run.fst.left.pair (Run.fst.right.left.pair
    (Run.fst.right.right.left.pair (Run.fst.right.right.right.nsub Run.snd)))

theorem truncate_at_order (x : Board × ℕ) (d : ℕ) :
    reaches (truncate x) d ↔ integerReaches x d := by
  apply and_congr_right
  intro _
  change ((x.1.2.2.2-x.2:ℕ):ℝ) ≤ projective .complex (signed x.1) (response x.1) d ↔ _
  push_cast
  by_cases h : x.2 ≤ x.1.2.2.2
  · rw [Nat.cast_sub h]
  · have hn := projective_nonnegative x.1 d
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    have h' : (x.1.2.2.2:ℝ) ≤ x.2 := Nat.cast_le.mpr (le_of_not_ge h)
    exact iff_of_true hn ((sub_nonpos.mpr h').trans hn)

theorem truncate_language (x : Board × ℕ) :
    attained (truncate x) ↔ integerAttained x :=
  exists_congr (truncate_at_order x)

theorem natural_order (a : Board) (d : ℕ) :
    integerReaches (a,0) d ↔ reaches a d := by
  simp only [integerReaches,reaches,Nat.cast_zero,sub_zero,Int.cast_natCast]

theorem natural_language (a : Board) : integerAttained (a,0) ↔ attained a :=
  exists_congr (natural_order a)

end BoundaryDomains.Attained
