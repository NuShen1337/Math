import Statement.Inverse.Neutral.Switchboard
import Theoretical.Inverse.Matchings.MatchSites

/-! # A rational skew rotation at every exchange site -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem rotor_skew : rotorᵀ = -rotor := by
  simp [rotor,fromBlocks_transpose,fromBlocks_neg]

theorem rotor_orthogonal : rotorᵀ * rotor = 1 := by
  simp [rotor,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_one]

theorem coin_admissible (F : Coeff) (n : ℕ) :
    coins n ∈ unitary _ ∧ ∀ i j, F.admits (coins n i j) := by
  refine ⟨sites_unitary ?_,sites_coeff F _⟩
  rw [blockDiagonal_transpose,← blockDiagonal_mul]
  have he : (fun i : Fin n => (localTurn i)ᵀ * localTurn i) = 1 := by
    funext i
    unfold localTurn
    split <;> simp [rotor_orthogonal]
  rw [he,blockDiagonal_one]

theorem straight_value (i : Fin n) :
    straight i = if i.val % 2 = 0 then 1 else 0 := by
  unfold straight localTurn
  split
  · rw [transpose_one]
    module
  · rw [rotor_skew,add_neg_cancel,smul_zero]

theorem crossed_value (i : Fin n) :
    crossed i = if i.val % 2 = 0 then 0 else rotor := by
  unfold crossed localTurn
  split
  · rw [transpose_one,sub_self,smul_zero]
  · rw [rotor_skew]
    module

theorem coin_sum (n : ℕ) :
    sumPart (coins n) = sitesMap n (blockDiagonal straight) := by
  unfold coins sumPart straight
  rw [← sites_adjoint,blockDiagonal_transpose,← map_add,← blockDiagonal_add,
    show (1/2:ℂ) = ((1/2:ℚ):ℂ) by norm_num,← sites_scalar,← blockDiagonal_smul]
  rfl

theorem coin_diff (n : ℕ) :
    diffPart (coins n) = sitesMap n (blockDiagonal crossed) := by
  unfold coins diffPart crossed
  rw [← sites_adjoint,blockDiagonal_transpose,← map_sub,← blockDiagonal_sub,
    show (1/2:ℂ) = ((1/2:ℚ):ℂ) by norm_num,← sites_scalar,← blockDiagonal_smul]
  rfl

end BoundaryDomains.Clock
