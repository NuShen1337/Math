import Theoretical.Bounds.GramTree.GramColumn

/-! # A positive semidefinite remainder over the given field -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ} {E : Matrix ι (Fin 1) ℂ}
  {R : Matrix (Fin 1) ι ℂ} {Z : Matrix (Fin d) ι ℂ}

theorem project_row (h : M.PosSemidef) (hx : 0 < x) (he : Eᴴ*M = x • R) :
    M*(1-E*R) = M - x • (Rᴴ*R) := by
  have hg : star x = x := IsSelfAdjoint.star_eq (IsSelfAdjoint.of_nonneg hx.le)
  have ha : M*E = x • Rᴴ := by
    have hf := congrArg Matrix.conjTranspose he
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,h.isHermitian.eq,
      conjTranspose_smul,hg] at hf
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ha,Matrix.smul_mul]

theorem residual_psd (h : M.PosSemidef) (hx : 0 < x) (he : Eᴴ*M = x • R)
    (hr : R*E = 1) : (M - x • (Rᴴ*R)).PosSemidef := by
  have ho : Eᴴ * (M*(1-E*R)) = 0 := by
    rw [← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,hr,Matrix.one_mul,sub_self,smul_zero]
  have hv := h.conjTranspose_mul_mul_same (1-E*R)
  rw [Matrix.mul_assoc,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_assoc,ho,Matrix.mul_zero,sub_zero,project_row h hx he] at hv
  exact hv

omit [Fintype ι] in
theorem residual_entries (hf : Entries F M) (hr : Entries F R) (hx : F.admits x) :
    Entries F (M - x • (Rᴴ*R)) := by
  exact fun i j => Coeff.sub (hf _ _) (Coeff.mul hx (Coeff.product (A:=Rᴴ)
    (fun a b => Coeff.conj (hr b a)) hr i j))

end BoundaryDomains.Bounds.Bag
