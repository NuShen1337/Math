import Theoretical.Inverse.Switchboard.ExchangePair
import Theoretical.Inverse.Neutral.ClockForm
import Theoretical.Inverse.Switchboard.OrderShuffle
import Theoretical.Inverse.Switchboard.ScalarsOnSites

/-! # The two shuffles send both large readings to the identity block -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem block_value (U V : Fin n → LocalBlock) (v : Fin n → ℚ) :
    sitesMap n (blockDiagonal U) * display v * (sitesMap n (blockDiagonal V))ᴴ =
      sitesMap n (blockDiagonal (fun i => U i * (v i • (1 : LocalBlock)) * (V i)ᵀ)) := by
  rw [display,scalarSites,← sites_adjoint,← map_mul,← map_mul,blockDiagonal_transpose,
    ← blockDiagonal_mul,← blockDiagonal_mul]

theorem turn_order (v : Fin n → ℚ) :
    turn (coins n) * diagonalPair (display (v ∘ shuffle false),display (v ∘ shuffle true)) *
        star (turn (coins n)) =
      diagonalPair (display (v ∘ high), display (v ∘ low)) := by
  have hr : rotor * rotorᵀ = 1 := mul_eq_one_comm.mp rotor_orthogonal
  rw [turn,coin_sum,coin_diff,quad_pair,quad_pair,quad_star,quad_product,quad_product]
  simp only [Matrix.mul_zero,add_zero,zero_add,block_value,← map_add,← blockDiagonal_add]
  simp only [display,scalarSites]
  have h₀ : (0 : Square (8*n)) = sitesMap n (blockDiagonal (0 : Fin n → LocalBlock)) := by
    rw [blockDiagonal_zero,map_zero]
  conv_rhs =>
    arg 2
    rw [h₀]
  conv_rhs =>
    arg 3
    rw [h₀]
  congr 1 <;> apply congrArg (sitesMap n) <;> apply congrArg blockDiagonal <;>
    funext i <;> by_cases hi : i.val%2 = 0 <;>
    simp [straight_value,crossed_value,shuffle,hi,hr]
  rw [ite_eq_left (show i.val%2 = 1 by omega)]

end BoundaryDomains.Clock
