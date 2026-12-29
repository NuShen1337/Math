import Theoretical.Inverse.MatrixDimension.MatrixModel
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.Costs.OptimalCut
import Theoretical.Inverse.SimultaneousTests.TestOptimization

/-! # Simultaneous compression in each positive matrix order -/

noncomputable section
namespace BoundaryDomains.Simultaneous

open Finset Filter Topology
open scoped Classical ComplexOrder

open Free Program RankRing
variable {I J V : Type} {d : ℕ}

theorem matrix_eval (X : Table V d) (f : Expr V) :
    ringValue (algebraMap ℂ (Square d)) X f = eval X f := by
  induction f with
  | var => rfl
  | const q => exact Algebra.algebraMap_eq_smul_one (q:ℂ)
  | adj _ h => rw [ringValue,eval,h]; rfl
  | add _ _ h g => rw [ringValue,eval,h,g]
  | mul _ _ h g => rw [ringValue,eval,h,g]

variable [Fintype J]

theorem matrix_min (D : Scale (Square d)) (hr : ∀ X, D.rk X = (X.rank:ℝ)/d)
    (L : J → Expr V) : IsLeast (chargesAt D L) (price .complex L d 0) := by
  have he (X : Table V d) :
      (∑ j, D.rk (ringValue (algebraMap ℂ (Square d)) X (L j))) = (numerator L 0 X:ℝ)/d := by
    simp only [matrix_eval,hr,numerator,badCount_at_zero,Nat.cast_sum,Finset.sum_div]
  constructor
  · obtain ⟨X,hx,h⟩ := price_attained .complex L d 0
    exact ⟨X,(fun v => (hx v).1),(he X).trans h⟩
  · rintro a ⟨X,hx,rfl⟩
    rw [he]
    exact price_le L 0 (fun v => ⟨hx v, fun _ _ => trivial⟩)

theorem order_value [Fintype I] (l r : J → I) (M : J → Expr V) (hd : 0 < d) :
    IsGreatest (rewards (matrixTr d) l r M)
      ((Fintype.card I:ℝ) - price .complex (coupled l r M) d 0) := by
  obtain ⟨D,ht,hr⟩ := matrix_model hd
  rw [← ht]
  exact optimum_tests D (matrix_min D hr _)

end BoundaryDomains.Simultaneous
