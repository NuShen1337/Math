import Theoretical.Inverse.CounterPath.StateInit
import Theoretical.Inverse.StackClock.ColumnNorm

/-! # All control values belong to the coefficient unit ball -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem scalar_box (F : Coeff) (d : ℕ) {p : ℚ} (h : 0 ≤ p) (h' : p ≤ 1) :
    InBox F (scalar (R:=Square d) p) := by
  rw [scalar,Algebra.algebraMap_eq_smul_one]
  exact (InBox.one _).scalar h h'

theorem lamp_box (F : Coeff) (d : ℕ) (b : Bool) :
    InBox F (scalar (R:=Square d) (lamp b)) := by
  cases b <;> apply scalar_box <;> norm_num [lamp]

variable [DecidableEq Q] [DecidableEq K]

theorem follow_box {F : Coeff} {d : ℕ} (C : Machine Q K) {f : ℕ → Table V d}
    (h : ∀ i, InBox F (f t i)) : ∀ i, InBox F (follow C f t i) := by
  rintro ((q|k)|i|i|i)
  · change InBox F (scalar (R:=Square d) (if q=(C.state t).1 then 1 else 0))
    split <;> apply scalar_box <;> norm_num
  · exact scalar_box _ _ (dyad_pos _).le (dyad_le _)
  · exact lamp_box _ _ _
  · exact scalar_box _ _ (slack_le _).1 (slack_le _).2
  · exact h i

end BoundaryDomains.Controller
