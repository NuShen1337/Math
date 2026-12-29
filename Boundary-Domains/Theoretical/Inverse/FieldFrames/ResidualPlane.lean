import Theoretical.Inverse.FieldFrames.FieldAxes
import Theoretical.Foundations.Coefficients.ColumnSupport

/-! # The largest part of one projection orthogonal to another -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem strict_part {W T : Square d} (hw : IsProjection W) (ht : IsProjection T)
    (ha : Entries F W) (hb : Entries F T) :
    ∃ X : Square d, IsProjection X ∧ Entries F X ∧ W*X=X ∧ T*X=0 ∧
      X.rank + (W*T).rank = W.rank := by
  obtain ⟨P,D,hp,hf,_,hf₁,hf₂,hr⟩ := Factor.range_matrix (ha.mul hb)
  have hwp : W*P = P := by
    rw [← hf₂,← Matrix.mul_assoc,← Matrix.mul_assoc,hw.idem]
  have hpw := congrArg Matrix.conjTranspose hwp
  rw [conjTranspose_mul,hw.hermitian,hp.hermitian] at hpw
  have hx : IsProjection (W-P) := by
    constructor
    · rw [conjTranspose_sub,hw.hermitian,hp.hermitian]
    · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hw.idem,hwp,hpw,hp.idem,sub_self,sub_zero]
  refine ⟨W-P,hx,ha.sub hf,by rw [Matrix.mul_sub,hw.idem,hwp],?_,?_⟩
  · have he := congrArg Matrix.conjTranspose hf₁
    simp only [conjTranspose_mul,hw.hermitian,ht.hermitian,hp.hermitian] at he
    rw [Matrix.mul_sub,← he,Matrix.mul_assoc,hwp,sub_self]
  · have he : (((W-P).rank:ℂ) + P.rank) = W.rank := by
      rw [← hx.trace_eq_rank,← hp.trace_eq_rank,← hw.trace_eq_rank,trace_sub,sub_add_cancel]
    rw [← hr]
    exact_mod_cast he

theorem planes_rank {B : Block ℂ d m} (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) :
    (plane A * plane B).rank = (Bᴴ*A).rank := by
  have he : (plane A * plane B)ᴴ = B * (Bᴴ*A) * Aᴴ := by
    rw [conjTranspose_mul,(plane_proj hb).hermitian,(plane_proj ha).hermitian]
    simp only [plane,Matrix.mul_assoc]
  rw [← rank_conjTranspose,he]
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have eq : Bᴴ * (B * (Bᴴ*A) * Aᴴ) * A = Bᴴ*A := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ,ha,Matrix.mul_one,← Matrix.mul_assoc,hb,Matrix.one_mul]
    exact (congrArg Matrix.rank eq.symm).trans_le
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

end BoundaryDomains.Compiler
