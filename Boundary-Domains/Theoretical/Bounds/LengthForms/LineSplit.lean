import Statement.Bounds.GramTree.GramTreeData
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Removing a line without leaving the coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem remove_line (h : IsProjection P) (hf : Entries F P) (hu : Column F P U x)
    (hx : 0 < x) : ∃ Q, Remaining F P Q U := by
  have hn : IsUnit (Uᴴ*U).det := by
    rw [hu.length,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,pow_one,mul_one]
    exact isUnit_iff_ne_zero.mpr hx.ne'
  let R := columnProjection U
  have hr : IsProjection R := columnProjection_proj U hn
  have he : P*R = R := by
    unfold R columnProjection
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu.resides]
  have he' : R*P = R := by
    simpa only [conjTranspose_mul,h.hermitian,hr.hermitian] using congrArg conjTranspose he
  have hq : IsProjection (P-R) := by
    refine ⟨by rw [conjTranspose_sub,h.hermitian,hr.hermitian],?_⟩
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h.idem,he,he',hr.idem,sub_self,sub_zero]
  refine ⟨P-R,hq,fun i j => Coeff.sub (hf i j) (Coeff.projected hu.field i j),
    by rw [Matrix.mul_sub,h.idem,he],?_,?_⟩
  · have hv : (P-R)*U = 0 := by
      rw [Matrix.sub_mul,hu.resides,show R*U = U from columnProjection_fix U hn,sub_self]
    simpa only [conjTranspose_mul,hq.hermitian,conjTranspose_zero] using congrArg conjTranspose hv
  have ht := hq.trace_eq_rank
  have ht' : R.rank = 1 := columnProjection_rank U hn
  have h₁ : P.trace = (P-R).trace+R.trace := by rw [trace_sub,sub_add_cancel]
  rw [h.trace_eq_rank,ht,hr.trace_eq_rank,ht'] at h₁
  exact le_of_eq (by exact_mod_cast h₁)

end BoundaryDomains.Bounds.Bag
