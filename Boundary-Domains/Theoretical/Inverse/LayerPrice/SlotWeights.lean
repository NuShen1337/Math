import Statement.Inverse.LayerPrice.CarryData
import Theoretical.Inverse.Division.Slot
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Diagonal coefficients on the repeated copies -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem weights_slot (a : Fin k → ℚ) (d : ℕ) (i : Fin k) :
    weights d a*Program.slot d i=(a i:ℂ) • Program.slot d i := by
  ext x y
  rw [weights,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases h : x=finProdFinEquiv (y,i)
  · rw [h,Equiv.symm_apply_apply]
  · simp [Program.slot,Ne.symm h]

theorem mark_slot (a : Fin k → ℚ) (X : Square d) (i : Fin k) :
    mark a X * Program.slot d i=(a i:ℂ) • (Program.slot d i * X) := by
  rw [mark,Matrix.mul_assoc,amplified_slot,← Matrix.mul_assoc,weights_slot,Matrix.smul_mul]

theorem weights_norm (d : ℕ) {a : Fin k → ℚ} (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ‖weights d a‖ ≤ 1 := by
  rw [weights,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  let j : Fin k := (finProdFinEquiv.symm i).2
  change ‖(a j:ℂ)‖ ≤ 1
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by exact_mod_cast (h j).1)]
  exact_mod_cast (h j).2

theorem weights_field (d : ℕ) (a : Fin k → ℚ) (F : Coeff) : Entries F (weights d a) := by
  intro i j
  rw [weights,diagonal_apply]
  split
  · exact F.rational_scalar _
  · exact F.zero

end BoundaryDomains.Controller
