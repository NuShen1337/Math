import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Matching a single pair of columns without taking a square root -/

noncomputable section
namespace BoundaryDomains.Alignment

open Matrix
open scoped Matrix ComplexOrder

variable {d : ℕ} {F : Coeff} {u v w : Fin d → ℂ} {b : ℂ}

theorem denominator (h : star u ⬝ᵥ u = star v ⬝ᵥ v) :
    star (u-v) ⬝ᵥ (u-v) = star (u-v) ⬝ᵥ u + star (star (u-v) ⬝ᵥ u) := by
  rw [← star_dotProduct u (u-v),star_sub,sub_dotProduct,sub_dotProduct,
    dotProduct_sub,dotProduct_sub,h]
  ring

theorem reflection_unitary (hb : b ≠ 0) (hw : star w ⬝ᵥ w = b + star b) :
    (1 : Square d) - b⁻¹ • vecMulVec w (star w) ∈ unitary (Square d) := by
  let M := vecMulVec w (star w)
  have hs : star M = M := by
    rw [star_eq_conjTranspose,show M = vecMulVec w (star w) from rfl,
      conjTranspose_vecMulVec,star_star]
  have he : M * M = (b+star b) • M := by
    unfold M
    rw [vecMulVec_mul_vecMulVec,vecMulVec_smul,hw]
  have hb' : star b ≠ 0 := by simpa using hb
  have hi : b⁻¹ + (star b)⁻¹ = (star b)⁻¹ * b⁻¹ * (b + star b) := by
    field_simp
    exact add_comm _ _
  change (1 : Square d) - b⁻¹ • M ∈ unitary (Square d)
  rw [Unitary.mem_iff]
  refine (fun h => ⟨h,mul_eq_one_comm.mp h⟩) ?_
  rw [star_sub,star_one,star_smul,hs,star_inv₀,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,he,smul_smul,smul_smul,← hi,add_smul]
  abel

theorem reflection_move (w u : Fin d → ℂ) (b : ℂ) :
    ((1 : Square d) - b⁻¹ • vecMulVec w (star w)) *ᵥ u =
      u - (b⁻¹ * (star w ⬝ᵥ u)) • w := by
  rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  ext i
  simp [mul_comm,mul_left_comm]

theorem reflection_field (hw : ∀ i, F.admits (w i)) (hb : F.admits b)
    (i j : Fin d) :
    F.admits (((1 : Square d) - b⁻¹ • vecMulVec w (star w)) i j) := by
  have hi : F.admits ((1 : Square d) i j) := by
    rw [one_apply]
    split
    · exact F.one
    · exact F.zero
  exact Coeff.sub hi (Coeff.mul (Coeff.inv hb) (Coeff.mul (hw i) (Coeff.conj (hw j))))

end BoundaryDomains.Alignment
