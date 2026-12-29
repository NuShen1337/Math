import Theoretical.Foundations.FiniteTest.OrderCompletion
import Theoretical.Foundations.AdaptiveQueries.HalvingIntervals

/-! # Integer ranks as ordered real-feasibility inputs -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset

open Effective

theorem integer_formula (real : Bool) (T : Graph) {d : ℕ} (hd : 0 < d)
    {z : ℚ} (hz : 0 ≤ z) (k : ℕ) :
    ZeroExists (formula real T d z ((k:ℚ)/d)) ↔
    k ≤ peakRank (field real) T.G.Adj z d := by
  rw [formula_iff real T hd hz,
    optimum_eq_peakRank _ _ _ (show 0 ≤ (z:ℝ) by exact_mod_cast hz)]
  push_cast
  rw [div_le_div_iff_of_pos_right (by positivity : 0 < (d:ℝ)),Nat.cast_le]

theorem peak_top (real : Bool) (T : Graph) (d : ℕ) {z : ℚ} (hz : 0 ≤ z) :
    peakRank (field real) T.G.Adj z d ≤ T.n*d := by
  obtain ⟨P,_,he⟩ := peakRank_attained (field real) T.G.Adj d
    (show 0 ≤ (z:ℝ) by exact_mod_cast hz)
  rw [← he]
  simpa only [Fintype.card_fin] using totalRank_le P

end BoundaryDomains.FiniteTest
