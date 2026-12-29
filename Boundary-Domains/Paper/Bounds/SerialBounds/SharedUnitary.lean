import Paper.Bounds.Profiles.InverseCost

/-! # The exact common tolerance for the two opposite unitary equations -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {U : Square d}

theorem opposite_lower (hd : 0 < d) (hu : Uᴴ * U = 1) :
    Real.sqrt 2 ≤ max ‖U-1‖ ‖U+1‖ := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have he : (U-1)ᴴ*(U-1) + (U+1)ᴴ*(U+1) = (4:ℝ) • (1:Square d) := by
    rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one,Matrix.sub_mul,
      Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,hu,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one]
    rw [show (4:ℝ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
    abel
  have ht := norm_add_le ((U-1)ᴴ*(U-1)) ((U+1)ᴴ*(U+1))
  rw [he,norm_smul,norm_one,l2_opNorm_conjTranspose_mul_self,
    l2_opNorm_conjTranspose_mul_self] at ht
  norm_num at ht
  rw [Real.sqrt_le_iff]
  have hx : ‖U-1‖ ≤ max ‖U-1‖ ‖U+1‖ := le_max_left _ _
  have hy : ‖U+1‖ ≤ max ‖U-1‖ ‖U+1‖ := le_max_right _ _
  refine ⟨(norm_nonneg _).trans hx,?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,pow_le_pow_left₀ (norm_nonneg _) hy 2]

theorem opposite_attained (hd : 0 < d) :
    IsLeast {z | ∃ U : Square d, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ max ‖U-1‖ ‖U+1‖ = z} (Real.sqrt 2) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let J := Complex.I • (1:Square d)
  have hh : Jᴴ = -J := by simp [J,conjTranspose_smul]
  have hs : J * J = -1 := by
    rw [show J = Complex.I • (1:Square d) from rfl,Matrix.smul_mul,Matrix.one_mul,smul_smul,
      Complex.I_mul_I,neg_one_smul]
  have h₁ : ‖Complex.I - 1‖ = Real.sqrt 2 := by norm_num [Complex.norm_def,Complex.normSq_apply]
  have h₂ : ‖Complex.I + 1‖ = Real.sqrt 2 := by norm_num [Complex.norm_def,Complex.normSq_apply]
  refine ⟨⟨J,by rw [hh,neg_mul,hs,neg_neg],by rw [hh,mul_neg,hs,neg_neg],?_⟩,?_⟩
  · have he : J - 1 = (Complex.I - 1) • (1:Square d) := by rw [sub_smul,one_smul]
    have hg : J + 1 = (Complex.I + 1) • (1:Square d) := by rw [add_smul,one_smul]
    rw [he,hg,norm_smul,norm_smul,h₁,h₂,norm_one,mul_one,max_self]
  · rintro _ ⟨U,hu,_,rfl⟩
    exact opposite_lower hd hu

end BoundaryDomains.Bounds.Experiment
