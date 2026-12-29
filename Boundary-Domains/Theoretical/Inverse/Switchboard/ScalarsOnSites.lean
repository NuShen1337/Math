import Theoretical.Inverse.Switchboard.PositionDefect
import Theoretical.Inverse.Neutral.ClockEval

/-! # Rational scalar arithmetic on the common sites -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem scalar_diagonal (v : Fin n → ℚ) :
    scalarSites v = Matrix.diagonal (fun i : Sites n => v i.2) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hk : k = l
  · subst l
    simp [scalarSites,blockDiagonal_apply,Matrix.one_apply,diagonal_apply]
  · simp [scalarSites,blockDiagonal_apply,hk]

theorem display_mul (v w : Fin n → ℚ) :
    display v * display w = display (fun i => v i * w i) := by
  simp only [display,← map_mul,scalar_diagonal,diagonal_mul_diagonal]

theorem display_add (v w : Fin n → ℚ) :
    display v + display w = display (fun i => v i + w i) := by
  simp only [display,← map_add,scalar_diagonal,← diagonal_add]

theorem display_sub (v w : Fin n → ℚ) :
    display v - display w = display (fun i => v i - w i) := by
  simp only [display,← map_sub,scalar_diagonal,← diagonal_sub]

theorem display_smul (c : ℚ) (v : Fin n → ℚ) :
    (c:ℂ) • display v = display (fun i => c * v i) := by
  simp only [display,← sites_scalar,scalar_diagonal,← diagonal_smul,Pi.smul_def,smul_eq_mul]

theorem display_one (n : ℕ) : display (fun _ : Fin n => 1) = 1 := by
  simp [display,scalar_diagonal]

theorem display_pow (v : Fin n → ℚ) (k : ℕ) :
    display v ^ k = display (fun i => v i ^ k) := by
  induction k with
  | zero => simp [display_one]
  | succ k ih => simp only [pow_succ,ih,display_mul]

end BoundaryDomains.Clock
