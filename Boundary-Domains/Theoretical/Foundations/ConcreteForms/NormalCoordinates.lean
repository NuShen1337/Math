import Statement.Foundations.ConcreteForms.RelativeTangent
import Theoretical.Foundations.GroupActions.Normalize

/-! # The positive square root implements the change of coordinates -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C : Sq d}

theorem sqrt_frame (ha : A.PosDef) :
    IsUnit (frameRoot A) ∧ IsUnit (frameRoot A)⁻¹ ∧ pull (frameRoot A)⁻¹ A = 1 := by
  have hs := CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt A) :=
    (IsUnit.mul_iff.mp (hs.symm ▸ ha.isUnit : IsUnit (CFC.sqrt A * CFC.sqrt A))).1
  have hd := (isUnit_iff_isUnit_det _).mp hu
  have hi : IsUnit (CFC.sqrt A)⁻¹ := (IsUnit.mul_iff.mp
    (show IsUnit ((CFC.sqrt A)⁻¹ * CFC.sqrt A) by rw [nonsing_inv_mul _ hd]; exact isUnit_one)).1
  refine ⟨hu,hi,?_⟩
  rw [pull,conjTranspose_nonsing_inv,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
  calc
    _ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rw [hs]
    _ = _ := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul,Matrix.mul_nonsing_inv _ hd]

theorem tangent_offset (ha : A.PosDef) (B : Sq d) :
    relativeTangent A B = offset (pull (frameRoot A)⁻¹ B) := by
  obtain ⟨hu,_,he⟩ := sqrt_frame ha
  have hi : 1 + pull (CFC.sqrt A)⁻¹ B = pull (CFC.sqrt A)⁻¹ (A+B) := by
    rw [← he,pull,pull,pull,mul_add,add_mul]
  rw [relativeTangent,offset,hi,pull,conjTranspose_nonsing_inv,
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)]
  simp only [Matrix.mul_assoc]

theorem tangent_trace [NeZero d] (ha : A.PosDef) (hb : B.PosDef) :
    (relativeTangent A B).IsHermitian ∧ frobeniusSquare (relativeTangent A B) = energy A B := by
  obtain ⟨_,hi,he⟩ := sqrt_frame ha
  obtain ⟨hh,_,ht⟩ := offset_bounds (pull_positive hi hb)
  rw [tangent_offset ha]
  refine ⟨hh,?_⟩
  rw [frobeniusSquare,hh.eq]
  change trSquare (offset (pull (CFC.sqrt A)⁻¹ B)) = _
  rw [ht,← he]
  exact energy_congr hi A B

theorem tangent_cross (ha : A.PosDef) (B C : Sq d) :
    (relativeTangent A B * relativeTangent A C).trace.re = cross A B C := by
  obtain ⟨_,hi,he⟩ := sqrt_frame ha
  have hc : cross (pull (CFC.sqrt A)⁻¹ A) (pull (CFC.sqrt A)⁻¹ B) (pull (CFC.sqrt A)⁻¹ C) =
      cross A B C := cross_congr hi A B C
  rw [he] at hc
  rw [tangent_offset ha,tangent_offset ha,← hc]
  simp only [offset,cross,center,Matrix.one_mul]

end BoundaryDomains.Forms
