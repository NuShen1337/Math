import Statement.Inverse.EdgePhases.PhaseOffset
import Theoretical.Foundations.FiniteImages.ScalarPhase

/-! # The endpoints and increment of the phase interpolation -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d n : ℕ} {β : ℝ}

theorem start_bump (n : ℕ) (β : ℝ) : bump n β 0 = rotation β := by
  unfold bump
  rw [Nat.sub_zero,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]

theorem end_bump (n : ℕ) (β : ℝ) : bump n β (n+1) = 1 := by
  simp [bump,rotation]

theorem bump_increment {k : ℕ} (h : k < n+1) :
    ‖bump n β k - bump n β (k+1)‖ ≤ |β| / (n+1 : ℝ) := by
  apply (chord_bound _ _).trans
  rw [show n+1-k = n+1-(k+1)+1 by omega,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)+1)]

theorem unitary_smul {A : Square d} {c : ℂ} (hc : c ∈ unitary ℂ)
    (ha : A ∈ unitary (Square d)) : c • A ∈ unitary (Square d) := by
  constructor
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hc.1,one_smul,ha.1]
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hc.2,one_smul,ha.2]

end BoundaryDomains.Phase
