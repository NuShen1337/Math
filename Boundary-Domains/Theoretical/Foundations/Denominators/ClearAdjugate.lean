import Theoretical.Foundations.Denominators.GramSize
import Statement.Foundations.Resources.GridBudget
import Theoretical.Foundations.Coefficients.Gram

/-! # Clearing every projection entry with a single integral Gram determinant -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem gram_cast (W : Block ℤ d r) :
    integral (Wᵀ*W) = (integral W)ᴴ * integral W := by
  have hs : integral Wᵀ = (integral W)ᴴ := by ext; simp [integral]
  rw [← hs]
  exact Matrix.map_mul

theorem gram_nat (W : Block ℤ d r) (h : IsUnit ((integral W)ᴴ * integral W).det) :
    ∃ b : ℕ, 0 < b ∧ (b:ℂ) = ((integral W)ᴴ * integral W).det := by
  let M := Wᵀ * W
  have he : (M.det:ℂ) = ((integral W)ᴴ * integral W).det := by
    rw [← gram_cast]
    exact (Int.castRingHom ℂ).map_det M
  have hp : 0 ≤ (M.det:ℂ) := he.symm ▸ (posSemidef_conjTranspose_mul_self (integral W)).det_nonneg
  have hh : 0 ≤ M.det := by exact_mod_cast (Complex.nonneg_iff.mp hp).1
  have hv : (M.det.toNat:ℂ) = ((integral W)ᴴ * integral W).det := by
    rw [← he,← Int.cast_natCast,Int.toNat_of_nonneg hh]
  exact ⟨_,Nat.pos_of_ne_zero (fun e => h.ne_zero (hv.symm.trans (by rw [e,Nat.cast_zero]))),hv⟩

theorem gram_adjugate (W : Block ℤ d r) (h : IsUnit ((integral W)ᴴ * integral W).det) :
    ((integral W)ᴴ * integral W).det • columnProjection (integral W) =
      integral (W * (Wᵀ*W).adjugate * Wᵀ) := by
  have hs : integral Wᵀ = (integral W)ᴴ := by ext; simp [integral]
  have ha : integral (Wᵀ*W).adjugate = ((integral W)ᴴ * integral W).adjugate := by
    rw [← gram_cast]
    exact (Int.castRingHom ℂ).map_adjugate _
  have hm {n : ℕ} (Y : Block ℤ d r) (Z : Block ℤ r n) :
      integral (Y*Z) = integral Y * integral Z := Matrix.map_mul
  rw [hm,hm,ha,hs,columnProjection,Matrix.inv_def,Ring.inverse_eq_inv,
    Matrix.mul_smul,Matrix.smul_mul,smul_inv_smul₀ h.ne_zero]

theorem clear_grid (W : Block ℤ d r) (h : IsUnit ((integral W)ᴴ * integral W).det)
    (hn : ‖integral W‖ ≤ 2*(N:ℝ)) : ∃ b : ℕ, 0 < b ∧ b ≤ (2*N)^(2*r) ∧
      ∀ i j, ∃ a : ℤ, (b:ℂ)*columnProjection (integral W) i j = (a:ℂ) := by
  obtain ⟨b,hb,he⟩ := gram_nat W h
  refine ⟨b,hb,?_,fun i j => ⟨(W * (Wᵀ*W).adjugate * Wᵀ) i j,?_⟩⟩
  · have hv := gram_bound _ hn
    rw [← he,Complex.norm_natCast] at hv
    exact_mod_cast hv
  · rw [he]
    exact congrArg (fun M => M i j) (gram_adjugate W h)

end BoundaryDomains.GridCost
