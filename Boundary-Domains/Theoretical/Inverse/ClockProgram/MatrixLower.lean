import Theoretical.Inverse.ClockProgram.ClockMetric
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.Costs.OptimalCut

/-! # At zero tolerance the cost counts the normalized ranks of the actual expressions -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem strict_charges [Fintype J] (L : J → Expr V) (F : Coeff)
    (h : ∀ d : ℕ, 0 < d → ∀ S : Scale (Square d), S.tr=matrixTr d →
      ∀ f : Table V d, Feasible F f → r ≤ ∑ j, S.rk (value f (L j))) :
    r ≤ best F L 0 := by
  refine le_best fun d hd => ?_
  obtain ⟨S,ht,hr⟩ := matrix_model hd
  obtain ⟨f,hf,he⟩ := price_attained F L d 0
  rw [← he]
  simpa only [numerator,badCount_at_zero,Nat.cast_sum,sum_div,matrix_value,hr]
    using h d hd S ht f hf

end BoundaryDomains.Controller
