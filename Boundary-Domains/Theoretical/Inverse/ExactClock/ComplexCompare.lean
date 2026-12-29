import Theoretical.Inverse.ExactClock.ClockPermutation
import Theoretical.Inverse.Switchboard.ExchangeOutput

/-! # The comparison matrix has only one nonzero diagonal block -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

open Program

theorem complex_comparison (d : ℕ) :
    ∃ X : Input d, Feasible .complex X ∧
      tests X L.p L.q = diagonalPair ((0 : Square d),lines (L.errorValues d)) := by
  obtain ⟨X,hX,hy,hf,h₂,h₃,h₆,h₄,h₅⟩ := L.seven_matrices d
  have hu : lines (L.inputValues d ∘ high) = 1 := by
    simp [lines,L.high_one]
  have he := total_comparison X L.p L.q
  rw [hy,hf,rotation,h₂,h₃,h₆,pair_one,Matrix.one_mul,star_mul,
    ← Matrix.mul_assoc _ (star (diagonalPair _)) _,Matrix.mul_assoc (turn _) (diagonalPair _) _,
    Matrix.mul_assoc (turn _) _ (star (diagonalPair _)),
    after_shuffle,h₄,h₅,parity_exchange,hu,quad_pair,quad_pair,quad_sub,
    sub_self,sub_self,lines_sub] at he
  exact ⟨X,hX,he⟩

theorem values_bound (d : ℕ) :
    ‖lines (L.errorValues d)‖ ≤ L.allowance*L.window d := by
  have hb := mul_nonneg (zero_le_one.trans L.allowance_one) (L.window_positive d).le
  rw [lines,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hb]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact L.low_error i

end BoundaryDomains.Clock.Curve
