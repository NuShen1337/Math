import Theoretical.Foundations.Tables.Compactness

/-! # Trace and rank under scalar extension of a finite projection -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem idempotent_trace {K : Type} [Field K] (A : Block K d d) (h : A*A = A) :
    A.trace = (A.rank : K) := by
  have hi : IsIdempotentElem (toLin' A) := by
    change toLin' A ∘ₗ toLin' A = _
    rw [← toLin'_mul,h]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin d)),
    LinearMap.toMatrix_eq_toMatrix'] at ht
  change (LinearMap.toMatrix' (LinearMap.toMatrix'.symm A)).trace = _ at ht
  rw [LinearEquiv.apply_symm_apply] at ht
  exact ht

theorem scalar_rank {K : Type} [Field K] (ι : K →+* ℂ) (A : Block K d d) (h : A*A = A) :
    (A.map ι).trace = ι A.trace ∧ (A.map ι).rank = A.rank := by
  have ht : (A.map ι).trace = ι A.trace := by simp [Matrix.trace]
  refine ⟨ht,?_⟩
  have hh : A.map ι * A.map ι = A.map ι := by rw [← Matrix.map_mul,h]
  rw [idempotent_trace _ hh,idempotent_trace _ h,map_natCast] at ht
  exact_mod_cast ht

end BoundaryDomains.OrderAudit
