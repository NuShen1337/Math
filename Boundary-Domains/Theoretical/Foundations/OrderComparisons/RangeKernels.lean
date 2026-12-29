import Theoretical.Foundations.Tables.Compactness
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The common image and the common kernel of two projections -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem stacked_kernel (A B : Square d) :
    (fromRows A B).mulVecLin.ker = A.mulVecLin.ker ⊓ B.mulVecLin.ker := by
  ext x
  change fromRows A B *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ B *ᵥ x = 0
  rw [fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun i => congrFun h (.inr i))⟩
  · rintro ⟨h,k⟩
    rw [h,k]
    ext (_|_) <;> rfl

theorem joined_ranges (A B : Square d) :
    (fromCols A B).mulVecLin.range = A.mulVecLin.range ⊔ B.mulVecLin.range := by
  ext x
  rw [LinearMap.mem_range,Submodule.mem_sup]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,⟨y ∘ Sum.inl,rfl⟩,_,⟨y ∘ Sum.inr,rfl⟩,(fromCols_mulVec A B y).symm⟩
  rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
  exact ⟨Sum.elim u v,fromCols_mulVec_sumElim A B u v⟩

theorem fixed_on_range (hp : IsProjection P) {x : Fin d → ℂ}
    (hx : x ∈ P.mulVecLin.range) : P *ᵥ x = x := by
  obtain ⟨y,rfl⟩ := hx
  change P *ᵥ (P *ᵥ y) = P *ᵥ y
  rw [mulVec_mulVec,hp.idem]

theorem kernel_split (hp : IsProjection P) (hq : IsProjection Q) :
    (P-Q).mulVecLin.ker =
      (P.mulVecLin.range ⊓ Q.mulVecLin.range) ⊔ (P.mulVecLin.ker ⊓ Q.mulVecLin.ker) ∧
    Disjoint (P.mulVecLin.range ⊓ Q.mulVecLin.range) (P.mulVecLin.ker ⊓ Q.mulVecLin.ker) := by
  constructor
  · ext x
    rw [LinearMap.mem_ker,Submodule.mem_sup]
    change (P-Q) *ᵥ x = 0 ↔ _
    rw [sub_mulVec,sub_eq_zero]
    constructor
    · intro h
      refine ⟨P *ᵥ x,⟨⟨x,rfl⟩,⟨x,h.symm⟩⟩,x-P *ᵥ x,?_,add_sub_cancel _ _⟩
      change P *ᵥ (x-P *ᵥ x) = 0 ∧ Q *ᵥ (x-P *ᵥ x) = 0
      exact ⟨by rw [mulVec_sub,mulVec_mulVec,hp.idem,sub_self],
        by rw [h,mulVec_sub,mulVec_mulVec,hq.idem,sub_self]⟩
    rintro ⟨y,⟨hy,hy'⟩,z,⟨hz,hz'⟩,rfl⟩
    change P *ᵥ z = 0 at hz
    change Q *ᵥ z = 0 at hz'
    rw [mulVec_add,mulVec_add,fixed_on_range hp hy,fixed_on_range hq hy',hz,hz']
  rw [Submodule.disjoint_def]
  exact fun _ hx hk => (fixed_on_range hp hx.1).symm.trans hk.1

end BoundaryDomains.OrderAudit
