import Statement.Inverse.Phases.PeriodData
import Theoretical.Foundations.FiniteImages.ClockImage

/-! # The two clock relations on a subgroup of exact order m -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable [Fintype K]

theorem clock_size (w : Kˣ) : Fintype.card (Circle w) = orderOf w := by
  rw [← Nat.card_eq_fintype_card,Nat.card_zpowers]

theorem position_count (w : Kˣ) : Fintype.card (Positions w) = 6 * orderOf w := by
  simp only [Positions,Fintype.card_prod,Fintype.card_fin,clock_size]

theorem tone_pair (w : Kˣ) :
    tone w * inverseTone w = 1 ∧ inverseTone w * tone w = 1 := by
  simp [tone,inverseTone,diagonal_mul_diagonal]

theorem shift_product {w : Kˣ} (u v : Circle w) : shift u * shift v = shift (u*v) := by
  ext i j
  simp [Matrix.mul_apply,shift,mul_ite,mul_assoc]

theorem shift_pair {w : Kˣ} (u : Circle w) :
    shift u * shift u⁻¹ = 1 ∧ shift u⁻¹ * shift u = 1 := by
  have h : shift (1 : Circle w) = 1 := by ext; simp [shift,one_apply]
  simp [shift_product,h]

theorem clock_forward (w : Kˣ) :
    tone w * shift (turn w) = algebraMap K (Blocks w) w.val * (shift (turn w) * tone w) := by
  rw [← Algebra.smul_def]
  ext i j
  simp only [tone,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,shift,of_apply]
  split
  · subst i; simp [turn]
  · simp

theorem clock_reverse (w : Kˣ) :
    inverseTone w * shift (turn w)⁻¹ =
      algebraMap K (Blocks w) w.val * (shift (turn w)⁻¹ * inverseTone w) := by
  rw [← Algebra.smul_def]
  ext i j
  simp only [inverseTone,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,shift,of_apply]
  split
  · subst i; simp [turn,mul_comm]
  · simp

end BoundaryDomains.Phase
