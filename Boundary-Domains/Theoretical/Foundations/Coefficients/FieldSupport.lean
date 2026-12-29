import Theoretical.Foundations.Coefficients.FieldArithmetic
import Theoretical.Foundations.RankObstruction.RankCost

/-! # Supports, kernels and single-step trimming without a field extension -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped ComplexOrder

variable {F : Coeff} {d : ℕ} {A B P Q : Square d}

theorem IsProjection.mul_eq_of_range (hp : IsProjection P)
    (h : A.mulVecLin.range ≤ P.mulVecLin.range) : P*A=A := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨x,hx⟩ := h (show A *ᵥ Pi.single i 1 ∈ A.mulVecLin.range from ⟨_,rfl⟩)
  rw [mulVecLin_apply] at hx
  rw [← hx,mulVec_mulVec,hp.idem]

theorem field_support (ha : ∀ i j, F.admits (A i j)) :
    ∃ Q : Square d, IsProjection Q ∧ (∀ i j, F.admits (Q i j)) ∧
      Q.mulVecLin.range = A.mulVecLin.range := by
  classical
  obtain ⟨κ,a,hia,hsp,hli⟩ := exists_linearIndependent' ℂ A.col
  let : Fintype κ := Fintype.ofInjective a hia
  let B := A.submatrix id a
  have hu := gram_unit B hli
  have hr : B.mulVecLin.range = A.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hsp
  refine ⟨columnProjection B,columnProjection_proj B hu,
    Coeff.projected (X:=B) (fun i j => ha i (a j)),?_⟩
  rw [← hr]
  apply le_antisymm
  · rw [columnProjection, Matrix.mul_assoc, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · have he := congrArg Matrix.mulVecLin (columnProjection_fix B hu)
    rw [mulVecLin_mul] at he
    have h := LinearMap.range_comp_le_range B.mulVecLin (columnProjection B).mulVecLin
    rwa [he] at h

theorem IsProjection.reverse (hp : IsProjection P) (hq : IsProjection Q)
    (h : P*Q=Q) : Q*P=Q := by
  have hh := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul,hp.hermitian,hq.hermitian] at hh

theorem IsProjection.diff (hp : IsProjection P) (hq : IsProjection Q)
    (h : P*Q=Q) : IsProjection (P-Q) := by
  constructor
  · rw [conjTranspose_sub,hp.hermitian,hq.hermitian]
  · rw [sub_mul,mul_sub,mul_sub,hp.idem,h,hp.reverse hq h,hq.idem,sub_self,sub_zero]

theorem field_trim (hp : IsProjection P) (hc : ∀ i j, F.admits (P i j))
    (ha : ∀ i j, F.admits (A i j)) :
    ∃ Q : Square d, IsProjection Q ∧ (∀ i j, F.admits (Q i j)) ∧ P*Q=Q ∧ A*Q=0 ∧
      P.rank ≤ Q.rank + A.rank := by
  have hB := Coeff.product ha hc
  obtain ⟨D,hd,hf,hr⟩ := field_support (A:=(A*P)ᴴ) (F:=F) (fun i j => Coeff.conj (hB j i))
  have hfix := hd.mul_eq_of_range hr.ge
  have hPD : P*D=D := by
    apply hp.mul_eq_of_range
    rw [hr,conjTranspose_mul,hp.hermitian,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hAP := congrArg Matrix.conjTranspose hfix
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hd.hermitian] at hAP
  have hl : D.rank ≤ A.rank := by
    have he : D.rank = (A*P)ᴴ.rank := by rw [Matrix.rank,Matrix.rank,hr]
    rw [he,rank_conjTranspose]
    exact rank_mul_le_left _ _
  refine ⟨P-D,hp.diff hd hPD,fun i j => Coeff.sub (hc i j) (hf i j),?_,?_,?_⟩
  · rw [mul_sub,hp.idem,hPD]
  · rw [mul_sub]
    rwa [Matrix.mul_assoc,hPD,eq_comm,← sub_eq_zero] at hAP
  · have h := RankCost.add (P-D) D
    rw [sub_add_cancel] at h
    exact h.trans (Nat.add_le_add_left hl _)

end BoundaryDomains
