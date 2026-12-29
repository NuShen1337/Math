import Theoretical.Inverse.Printer.ExecCode
import Theoretical.Inverse.RewardModel.ProbeAverage
import Theoretical.Inverse.CounterPath.StateBox

/-! # The sensor is the average of two contractions -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {g : Core → Square d} {P Z W : Square d}

theorem lens_sensor (X : Square d) : lens X = sensor X := by
  rw [lens,scalar_smul,Controller.scalar,Algebra.algebraMap_eq_smul_one,sensor,defect]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,conjTranspose_neg,sub_neg_eq_add]
  rfl

theorem InBox.pow (h : InBox F X) (j : ℕ) : InBox F (X^j) := by
  induction j with
  | zero => rw [pow_zero]; exact .one _
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem InBox.mid (h : InBox F X) (h' : InBox F Y) : InBox F (Controller.scalar (1/2)*(X+Y)) := by
  rw [scalar_smul]
  refine ⟨(h.field.add h'.field).smul (F.rational_scalar _),?_⟩
  rw [norm_smul,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  push_cast
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le X Y,h.small,h'.small]

theorem InBox.lens (h : InBox F X) : InBox F (Controller.lens X) := by
  have hm := (InBox.one F).mid (h.mid h.adj)
  convert hm using 1
  rw [Controller.lens,scalar_smul,scalar_smul,scalar_smul,Controller.scalar,Algebra.algebraMap_eq_smul_one]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,star_eq_conjTranspose]
  module

theorem InBox.dyadic (F : Coeff) (d n : ℕ) : InBox F (Controller.scalar (R:=Square d) (dyad n)) :=
  scalar_box _ _ (dyad_pos _).le (dyad_le _)

end BoundaryDomains.Controller
