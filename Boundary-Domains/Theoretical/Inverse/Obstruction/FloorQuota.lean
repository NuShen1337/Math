import Statement.Inverse.Obstruction.GateTerms
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Rounding rank fractions to a common denominator -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem quota_share (hk : 0 < k) (hd : 0 < d) {P : Square d} (hp : IsProjection P) :
    ∃ q : Fin (k+1), q.val*d ≤ k*P.rank ∧ (P.rank:ℝ)/d ≤ q.val/(k:ℝ) + 1/k := by
  have h : P.rank ≤ d := by have := Residual.complement_rank hp; omega
  have hu : k*P.rank/d ≤ k := Nat.div_le_of_le_mul ((Nat.mul_le_mul_left k h).trans_eq (Nat.mul_comm _ _))
  refine ⟨⟨_,Nat.lt_succ_of_le hu⟩,Nat.div_mul_le_self _ _,?_⟩
  have hk' : (0:ℝ) < k := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have he := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (k*P.rank/d))
  have he' : (k:ℝ)*P.rank ≤ ((↑(k*P.rank/d) : ℝ)+1)*d := by exact_mod_cast he.le
  change (P.rank:ℝ)/d ≤ (↑(k*P.rank/d):ℝ)/k + 1/k
  field_simp
  linarith

end BoundaryDomains.RankRing
