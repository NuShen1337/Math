import Statement.Bounds.TriangularGrid.IntegerTrial
import Theoretical.Foundations.FiniteTestRational.VerifiedInteger
import Theoretical.Foundations.FiniteTestRational.CommonClear

/-! # The integer test accepts exactly the valid rational table -/

noncomputable section
namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


variable [Fintype V] {E : V → V → Prop} [DecidableRel E]

theorem accept_iff (c : Digits V d b) (hq : 0 < q) (hd : 0 < d) (hb : 0 < b) :
    accept E p q c = true ↔
      Fits .rational E ((p:ℝ)/q) (rationalTable b (matrices c)) := by
  let : Decidable (verified true E b p q 0 (matrices c)) := by
    unfold verified IntegralSigns integerTest
    infer_instance
  rw [accept,decide_eq_true_eq,verified_iff _ hd hb hq]
  exact and_iff_left (by rw [Rat.cast_zero]; exact score_nonneg _)

theorem accepted_clears (c : Digits V d b) (hq : 0 < q) (hd : 0 < d) (hb : 0 < b)
    (ha : accept E p q c = true) : Clears b (rationalTable b (matrices c)) := by
  exact (common_real ((accept_iff _ hq hd hb).mp ha)).mp (common_of_array _ hb)

end BoundaryDomains.Bounds.TriangleGrid
