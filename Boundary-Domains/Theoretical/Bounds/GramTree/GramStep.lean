import Theoretical.Bounds.GramTree.ResidualFactor

/-! # Adding a single Gram column to an orthogonal factor -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} {M N : Matrix ι ι ℂ} {E : Matrix ι (Fin 1) ℂ}
  {R : Matrix (Fin 1) ι ℂ} {Z : Matrix (Fin d) ι ℂ}

theorem gram_step (hu : Column F P U x) (hq : Remaining F P Q U)
    (hr : Entries F R) (hz : Entries F Z) (hp : Q*Z = Z)
    (hg : Zᴴ*Z = M - x • (Rᴴ*R)) :
    Entries F (U*R+Z) ∧ P*(U*R+Z) = U*R+Z ∧ (U*R+Z)ᴴ*(U*R+Z) = M := by
  have hv : P*Z = Z := by rw [← hp,← Matrix.mul_assoc,hq.inside]
  have ho : Uᴴ*Z = 0 := by rw [← hp,← Matrix.mul_assoc,hq.orth,Matrix.zero_mul]
  have ho' : Zᴴ*U = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg conjTranspose ho
  refine ⟨fun i j => Coeff.add (Coeff.product hu.field hr i j) (hz i j),?_,?_⟩
  · rw [Matrix.mul_add,← Matrix.mul_assoc,hu.resides,hv]
  rw [conjTranspose_add,conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu.length,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_assoc,ho,Matrix.mul_zero,← Matrix.mul_assoc Zᴴ,ho',
    Matrix.zero_mul,hg,zero_add,add_zero,add_sub_cancel]

end BoundaryDomains.Bounds.Bag
