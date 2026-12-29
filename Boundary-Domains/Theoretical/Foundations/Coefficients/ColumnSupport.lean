import Theoretical.Foundations.Coefficients.Pivot

/-! # Two-sided changes of generators for an arbitrary finite list of columns -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem range_matrix {A : Block ℂ d n} (ha : ∀ i j, F.admits (A i j)) :
    ∃ (P : Square d) (D : Block ℂ n d), IsProjection P ∧ (∀ i j, F.admits (P i j)) ∧
      (∀ i j, F.admits (D i j)) ∧ P*A=A ∧ A*D=P ∧ P.rank=A.rank := by
  classical
  obtain ⟨ι,a,hi,hsp,hli⟩ := exists_linearIndependent' ℂ A.col
  let : Fintype ι := Fintype.ofInjective a hi
  let B := A.submatrix id a
  let S : Matrix (Fin n) ι ℂ := Matrix.of fun i j => (Pi.single (a j) 1 : Fin n → ℂ) i
  have hs (i j) : F.admits (S i j) := by
    rw [show S i j = (Pi.single (a j) 1 : Fin n → ℂ) i from rfl,Pi.single_apply]
    split
    · exact F.one
    · exact F.zero
  have hB (i j) : F.admits (B i j) := ha i (a j)
  have he : A*S = B := by
    ext i j
    change (A *ᵥ Pi.single (a j) 1) i = A i (a j)
    rw [mulVec_single_one,col_apply]
  have hu := gram_unit B hli
  let P := columnProjection B
  have hp : IsProjection P := columnProjection_proj B hu
  let D := S * (Bᴴ*B)⁻¹ * Bᴴ
  have hd (i j) : F.admits (D i j) := by
    have hb (x y) : F.admits (Bᴴ x y) := Coeff.conj (hB y x)
    exact Coeff.product (Coeff.product hs (Coeff.nonsingular (Coeff.product hb hB))) hb i j
  have hD : A*D=P := by
    unfold D P columnProjection
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he]
  have hr : B.mulVecLin.range = A.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hsp
  have hfix : P*A=A := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x,hx⟩ := (show A *ᵥ Pi.single i 1 ∈ B.mulVecLin.range by
      rw [hr]; exact ⟨_,rfl⟩)
    rw [mulVecLin_apply] at hx
    rw [← hx,mulVec_mulVec,show P*B=B from columnProjection_fix B hu]
  refine ⟨P,D,hp,Coeff.projected hB,hd,hfix,hD,le_antisymm ?_ ?_⟩
  · rw [← hD]
    exact rank_mul_le_left _ _
  · exact (congrArg Matrix.rank hfix.symm).trans_le (rank_mul_le_left P A)

end BoundaryDomains.Factor
