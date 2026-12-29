import Theoretical.Foundations.Tables.Edge
import Theoretical.Foundations.RankObstruction.RankCost

/-! # Reading a projection rank in the presence of a small norm error -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {P X R C : Square d}

/-- The Neumann inverse preserves the rank of the projection. -/
theorem IsProjection.rank_of_close (hp : IsProjection P) (h : ‖P-X‖ < 1) :
    P.rank ≤ X.rank := by
  have hu : IsUnit (1 - (P-X)) := (Units.oneSub (P-X) h).isUnit
  have he : (1-(P-X))*P = X*P := by
    rw [sub_mul,one_mul,sub_mul,hp.idem,sub_sub_cancel]
  rw [← rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu),he]
  exact rank_mul_le_left _ _

theorem IsProjection.rank_split (hp : IsProjection P) (he : P-X = R+C) (hc : ‖C‖ < 1) :
    P.rank ≤ X.rank + R.rank := by
  refine le_trans (hp.rank_of_close (X := X+R) ?_) (RankCost.add X R)
  rw [← sub_sub, he,add_sub_cancel_left]
  exact hc

theorem rank_comparison (hp : IsProjection P) {r : ℕ} {a z c : ℝ}
    (hx : X.rank ≤ r)
    (hb : ∃ R C : Square d, P-X = R+C ∧ (R.rank:ℝ) ≤ a*c ∧ ‖C‖ ≤ a*z)
    (hz : a*z < 1) :
    (P.rank:ℝ) ≤ r + a*c := by
  obtain ⟨R,C,he,hr,hc⟩ := hb
  have ht : (P.rank:ℝ) ≤ X.rank + (R.rank:ℝ) := by
    exact_mod_cast hp.rank_split he (hc.trans_lt hz)
  exact ht.trans (add_le_add (by exact_mod_cast hx) hr)

end BoundaryDomains
