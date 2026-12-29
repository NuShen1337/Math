import Theoretical.Inverse.Switchboard.ExchangeAction
import Theoretical.Inverse.Switchboard.ChooseCoin
import Theoretical.Inverse.Neutral.ClockResidual

/-! # Three tests vanish and the fourth compares the consecutive levels -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem after_shuffle (M L : Square d) :
    diagonalPair (M,L) * diagonalPair (A,A) * star (diagonalPair (M,L)) =
      diagonalPair (M*A*Mᴴ,L*A*Lᴴ) := by
  rw [← map_star,← map_mul,← map_mul]
  rfl

theorem Trajectory.output (a : Trajectory p q) (F : Coeff) (N : ℕ) :
    ∃ X : Input (8*2^N), Feasible F X ∧ ∀ s,
      eval X (neutral p q s) =
        if s = (true,true) then display (fun i => a.values N (low i) - a.nextValues N i)
        else 0 := by
  obtain ⟨X,hX,hy,hf,h₂,h₃,h₆,h₄,h₅⟩ := a.seven F N
  have hu : a.values N ∘ high = (fun _ => 1) := funext fun i => a.high_value i
  have he := total_comparison X p q
  rw [hy,hf,rotation,h₂,h₃,h₆,pair_one,Matrix.one_mul,star_mul,
    ← Matrix.mul_assoc _ (star (diagonalPair _)) _,Matrix.mul_assoc (turn _) (diagonalPair _) _,
    Matrix.mul_assoc (turn _) _ (star (diagonalPair _)),
    after_shuffle,h₄,h₅,turn_order,hu,display_one,quad_pair,quad_pair,quad_sub,
    sub_self,sub_self,display_sub] at he
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := quad_inj he
  refine ⟨X,hX,?_⟩
  rintro ⟨_|_,_|_⟩
  · exact h₀₀
  · exact h₀₁
  · exact h₁₀
  · exact h₁₁

end BoundaryDomains.Clock
