import Theoretical.Inverse.ExactClock.ScalarPhase
import Theoretical.Inverse.Neutral.ClockForm

/-! # A one-dimensional complex coin at each position -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem parity_unitary (d : ℕ) : parityCoin d ∈ unitary (Square d) := by
  apply scalar_unitary
  intro i
  by_cases h : i.val % 2 = 0 <;> simp [token,h]

theorem parity_sum (d : ℕ) : sumPart (parityCoin d) = diagonal keep := by
  rw [sumPart,parityCoin,diagonal_conjTranspose,diagonal_add,← diagonal_smul,
    diagonal_eq_diagonal_iff]
  intro i
  by_cases h : i.val % 2 = 0 <;> simp [keep,token,h]
  ring

theorem parity_difference (d : ℕ) : diffPart (parityCoin d) = diagonal cross := by
  rw [diffPart,parityCoin,diagonal_conjTranspose,diagonal_sub,← diagonal_smul,
    diagonal_eq_diagonal_iff]
  intro i
  by_cases h : i.val % 2 = 0 <;> simp [cross,token,h]
  ring

theorem parity_exchange (v : Fin d → ℝ) :
    turn (parityCoin d) * diagonalPair (lines (v ∘ shuffle false),lines (v ∘ shuffle true)) *
      star (turn (parityCoin d)) = diagonalPair (lines (v ∘ high),lines (v ∘ low)) := by
  rw [turn,parity_sum,parity_difference,quad_pair,quad_pair,quad_product,quad_star,
    quad_product]
  simp only [lines,diagonal_conjTranspose,mul_zero,add_zero,zero_add,
    diagonal_mul_diagonal,diagonal_add]
  congr 1 <;> try rw [← diagonal_zero]
  all_goals
    apply diagonal_eq_diagonal_iff.mpr
    intro i
    by_cases h : i.val % 2 = 0 <;> simp [keep,cross,shuffle,h,mul_assoc] <;>
      (ring_nf; simp [Complex.I_sq])

end BoundaryDomains.Clock.Curve
