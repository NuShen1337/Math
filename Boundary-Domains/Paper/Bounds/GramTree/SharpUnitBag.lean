import Theoretical.Bounds.Obstruction.UnitResidual
import Theoretical.Bounds.Obstruction.UnitExtension
import Theoretical.Bounds.Obstruction.ResidualLength

/-! # Sharpness with unit columns at every rank at least two -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem sharp_unit_bag (F : Coeff) (n : ℕ) :
    let M := lastGram (scalarUnit n) ((7:ℂ)/16)
    M.PosSemidef ∧ Entries F M ∧ M.rank = n+2 ∧ (∀ i, M i i = 1) ∧
      IsLeast (sizes F M) (n+2+extra F) := by
  have hd := scalar_field F n
  have hx : (0:ℂ) < 7/16 := by norm_num
  have hf : F.admits (7/16) := by simpa using F.rational_scalar (7/16)
  have hr : F.admits (1/4) := by simpa using F.rational_scalar (1/4)
  obtain ⟨U,hu,hg⟩ := length_witness F
  refine ⟨last_positive _ hx,last_entries hd hf,last_rank _ hx,?_,?_,fun d h => ?_⟩
  · intro i
    cases i with
    | inl i => exact Matrix.one_apply_eq i
    | inr i =>
      change ((scalarUnit n)ᴴ*scalarUnit n + ((7:ℂ)/16) • (1 : Square 1)) i i = 1
      rw [scalar_gram,Matrix.one_apply_eq]
  · change n+1+1+extra F ∈ _
    rw [Nat.add_assoc (n+1)]
    apply extend_identity (U:=((1:ℂ)/4) • U) hd (fun i j => Coeff.mul hr (hu i j))
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hg,smul_smul,smul_smul]
    norm_num [map_ofNat]
  have h4 : F.admits 4 := by simpa using F.rational_scalar 4
  exact forced_length hd h h4 (by norm_num [map_ofNat])

end BoundaryDomains.Bounds.Bag
