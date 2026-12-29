import Theoretical.Bounds.Obstruction.UnitResidual
import Theoretical.Bounds.Obstruction.UnitExtension
import Theoretical.Bounds.Obstruction.ResidualLength

/-! # Sharpness at every positive Gram rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem sharp_one_bag (F : Coeff) (n : ℕ) :
    let M := lastGram (0 : Block ℂ n 1) 7
    M.PosSemidef ∧ Entries F M ∧ M.rank = n+1 ∧ IsLeast (sizes F M) (n+1+extra F) := by
  have hd : Entries F (0 : Block ℂ n 1) := fun _ _ => F.zero
  have hx : (0:ℂ) < 7 := by norm_num
  have hf : F.admits 7 := by simpa using F.rational_scalar 7
  obtain ⟨U,hu,hg⟩ := length_witness F
  refine ⟨last_positive _ hx,last_entries hd hf,last_rank _ hx,?_,fun d h => ?_⟩
  · rw [Nat.add_assoc]
    exact extend_identity hd hu hg
  exact forced_length hd h F.one (by simp)

end BoundaryDomains.Bounds.Bag
