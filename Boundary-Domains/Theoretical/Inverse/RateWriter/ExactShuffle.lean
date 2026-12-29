import Theoretical.Inverse.Switchboard.ExchangeOutput
import Theoretical.Inverse.Switchboard.PositionDefect
import Statement.Inverse.RateClock.LadderData

/-! # A rational seven-control row for any list of rational sites -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem realize_row (F : Coeff) (v : Fin n → ℚ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∃ X : Input (8*n), Feasible F X ∧ defect (X 0) = display v ∧
      rotation X * diagonalPair (display v,display v) * star (rotation X) =
        diagonalPair (display (v ∘ high),display (v ∘ low)) := by
  obtain ⟨U,hu,he,hy⟩ := position_defect F v hv
  obtain ⟨M,hm,hm',hM⟩ := site_permutation F false n
  obtain ⟨L,hl,hl',hL⟩ := site_permutation F true n
  let X : Input (8*n) := ![U,1,1,1,M,L,coins n]
  refine ⟨X,?_,hy,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hu,he⟩
    · exact feasible_identity F _ (V:=Controls) 1
    · exact feasible_identity F _ (V:=Controls) 2
    · exact feasible_identity F _ (V:=Controls) 3
    · exact ⟨hm,hm'⟩
    · exact ⟨hl,hl'⟩
    · exact coin_admissible F _
  · rw [rotation,show X 2 = 1 by rfl,show X 3 = 1 by rfl,show X 4 = M by rfl,
      show X 5 = L by rfl,show X 6 = coins n by rfl,pair_one,Matrix.one_mul,star_mul,
      ← Matrix.mul_assoc _ (star (diagonalPair _)) _,Matrix.mul_assoc (turn _) (diagonalPair _) _,
      Matrix.mul_assoc (turn _) _ (star (diagonalPair _)),after_shuffle,hM,hL,turn_order]

end BoundaryDomains.Rates
