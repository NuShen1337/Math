import Statement.Inverse.CommonKernel.TerminalSpace
import Theoretical.Foundations.Tables.Repair

/-! # A common kernel as a submodule and its maximum projected dimension -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem in_joint (X : Table V d) (L : J → Expr V) (P : Square d) :
    P.mulVecLin.range ≤ jointKernel L X ↔ ∀ j, eval X (L j)*P = 0 := by
  rw [jointKernel,le_iInf_iff]
  apply forall_congr'
  intro j
  rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVecLin_apply,h,Matrix.zero_mulVec]
    rfl
  · intro h
    rw [h,Matrix.mulVecLin_zero]

theorem projected_range {P : Square d} (hp : IsProjection P) (y : Fin d → ℂ) :
    y ∈ P.mulVecLin.range ↔ P *ᵥ y = y := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [Matrix.mulVecLin_apply,mulVec_mulVec,hp.idem]
  · exact fun h => ⟨y,h⟩

theorem range_image {P : Square d} {T : Square D} {B : Block ℂ D d}
    (hp : IsProjection P) (ht : IsProjection T)
    (he : ∀ x, T *ᵥ x = x ↔ ∃ y, P *ᵥ y = y ∧ B *ᵥ y = x) :
    T.mulVecLin.range = Submodule.map B.mulVecLin P.mulVecLin.range := by
  ext x
  simp only [projected_range ht,Submodule.mem_map,projected_range hp,Matrix.mulVecLin_apply]
  exact he x

theorem greatest_dimension {y : ℝ} (hy : IsGreatest (kernelScores L d) y) :
    IsGreatest (kernelDimensions L d) y := by
  have h : kernelDimensions L d ⊆ kernelScores L d := by
    rintro _ ⟨X,hx,rfl⟩
    obtain ⟨P,hp,hp'⟩ := projection_onto (jointKernel L X)
    refine ⟨X,P,hx,hp,(in_joint X L P).mp hp'.le,?_⟩
    rw [Matrix.rank,hp']
  have hu : ∀ z ∈ kernelDimensions L d, z ≤ y := fun _ hz => hy.2 (h hz)
  obtain ⟨X,P,hx,_,hk,hp⟩ := hy.1
  have h₁ := Submodule.finrank_mono ((in_joint X L P).mpr hk)
  have h₂ : (Module.finrank ℂ (jointKernel L X):ℝ)/d ∈ kernelDimensions L d := ⟨X,hx,rfl⟩
  have h₃ : y ≤ (Module.finrank ℂ (jointKernel L X):ℝ)/d := by
    rw [← hp,Matrix.rank]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)
  exact ⟨(le_antisymm (hu _ h₂) h₃) ▸ h₂,fun _ hz => hu _ hz⟩

end BoundaryDomains.Common
