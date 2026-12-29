import Theoretical.Bounds.GramTree.ResidualFactor

/-! # Strict decrease of rank at a positive pivot -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ} {E : Matrix ι (Fin 1) ℂ}
  {R : Matrix (Fin 1) ι ℂ} {Z : Matrix (Fin d) ι ℂ}

theorem residual_rank (h : M.PosSemidef) (hx : 0 < x) (he : Eᴴ*M = x • R)
    (hr : R*E = 1) : (M - x • (Rᴴ*R)).rank < M.rank := by
  rw [← project_row h hx he]
  have ho : Eᴴ * (M*(1-E*R)) = 0 := by
    rw [← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,hr,Matrix.one_mul,sub_self,smul_zero]
  have hk : LinearMap.range (M*(1-E*R)).mulVecLin ≤ LinearMap.ker Eᴴ.mulVecLin := by
    rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul,ho,mulVecLin_zero]
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨by rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _,fun hp => ?_⟩
  have hz := LinearMap.range_le_ker_iff.mp (hp.trans hk)
  rw [← mulVecLin_mul] at hz
  have ha : Eᴴ*M = 0 := Matrix.toLin'.injective (by rw [map_zero]; exact hz)
  have ht : (Eᴴ*M)*E = 0 := by rw [ha,Matrix.zero_mul]
  rw [he,Matrix.smul_mul,hr] at ht
  exact (smul_ne_zero hx.ne' one_ne_zero) ht

end BoundaryDomains.Bounds.Bag
