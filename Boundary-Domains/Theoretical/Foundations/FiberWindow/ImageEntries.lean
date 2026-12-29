import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Foundations.FullWindow.RecoveryRadius

/-! # Coefficients of a projected subspace after removing one block -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

open Saturation

theorem image_entries (h : ImageOf B P Q z) (hb : Entries F B) (hp : Entries F P) :
    Entries F Q := by
  obtain ⟨R,hr,hf,he⟩ := field_support (((Entries.one F).sub hb).mul hp)
  have h₁ : Q*R = R := by
    apply h.proj.mul_eq_of_range
    rw [he,← h.action,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h₂ : R*Q = Q := by
    apply hr.mul_eq_of_range
    obtain ⟨X,hx,hy,_⟩ := h.lift
    have hu : (1-B)*P*X = Q := by rw [Matrix.mul_assoc,hx,hy]
    rw [he,← hu,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  rwa [← h₂,h.proj.reverse hr h₁]

theorem span_add (hp : IsProjection P) (hq : IsProjection Q) (ho : Q*P = 0) :
    IsProjection (P+Q) ∧ (P+Q).rank = P.rank + Q.rank := by
  have hr := congrArg Matrix.conjTranspose ho
  rw [conjTranspose_mul,hp.hermitian,hq.hermitian,conjTranspose_zero] at hr
  have h : IsProjection (P+Q) := by
    constructor
    · rw [conjTranspose_add,hp.hermitian,hq.hermitian]
    · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hp.idem,hq.idem,ho,hr,
        add_zero,zero_add]
  refine ⟨h,?_⟩
  have ht := h.trace_eq_rank
  rw [trace_add,hp.trace_eq_rank,hq.trace_eq_rank] at ht
  exact_mod_cast ht.symm

theorem span_test_sum (hq : IsProjection Q) (ho : Q*P = 0)
    (A : Square d) : ‖(P+Q)*A‖^2 ≤ ‖P*A‖^2 + ‖Q*A‖^2 := by
  have h : (Q*A)ᴴ*(P*A) = 0 := by
    rw [conjTranspose_mul,hq.hermitian,Matrix.mul_assoc,← Matrix.mul_assoc Q,ho,
      Matrix.zero_mul,Matrix.mul_zero]
  rw [add_comm P,Matrix.add_mul,add_comm (‖P*A‖^2)]
  exact orthogonal_cost h

end BoundaryDomains.Flips
