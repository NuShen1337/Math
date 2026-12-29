import Statement.Inverse.CoupledSquares.JointAnswers
import Theoretical.Foundations.Reader.CellEvent
import Theoretical.Inverse.SignRepair.SignBasics

/-! # A norm bound for two readings of one shared sign -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {R S : Question d}

theorem event_bound (s : Bool)
    (h : ∀ t u, ‖R (position c s t) * S (position e (!s) u)‖ ≤ z) :
    ‖event R c s * event S e (!s)‖ ≤ 4*z := by
  have hh (t : Bool) : ‖R (position c s t) * event S e (!s)‖ ≤ z+z := by
    rw [event,Matrix.mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))
  rw [event,Matrix.add_mul]
  exact (norm_add_le _ _).trans ((add_le_add (hh _) (hh _)).trans_eq (by ring))

theorem sign_difference (hr : Resolution 1 R) (hs : Resolution 1 S) (c e : Cell) :
    sign R c - sign S e = (2:ℂ) •
      (event R c false * event S e true - event R c true * event S e false) := by
  have he : event R c false - event S e false =
      event R c false * event S e true - event R c true * event S e false := by
    rw [show event S e true = 1 - event S e false from eq_sub_of_add_eq' (hs.partition e),
      show event R c true = 1 - event R c false from eq_sub_of_add_eq' (hr.partition c),
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    abel
  rw [← he,sign,sign,two_smul,show event S e true = 1 - event S e false from
    eq_sub_of_add_eq' (hs.partition e),show event R c true = 1 - event R c false from
    eq_sub_of_add_eq' (hr.partition c)]
  abel

theorem sign_bound (hr : Resolution 1 R) (hs : Resolution 1 S)
    (h : ∀ s t u, ‖R (position c s t) * S (position e (!s) u)‖ ≤ z) :
    ‖sign R c - sign S e‖ ≤ 16*z := by
  rw [sign_difference hr hs,norm_smul,Complex.norm_ofNat]
  have ht := (norm_sub_le _ _).trans (add_le_add (event_bound false (h false))
    (event_bound true (h true)))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end BoundaryDomains.Coupled
