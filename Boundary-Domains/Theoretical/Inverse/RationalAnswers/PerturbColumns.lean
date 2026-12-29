import Statement.Inverse.RewardModel.Measuring
import Theoretical.Foundations.Coefficients.Density
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # An explicit rational projection perpendicular to an earlier sum -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem safe_star (hp : IsProjection P) (hq : IsProjection Q) :
    (safeGram P Q)ᴴ = safeGram P Q := by
  rw [safeGram,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
    conjTranspose_mul,hp.hermitian,hq.hermitian,Matrix.mul_assoc]

theorem safe_gram (hp : IsProjection P) (hq : IsProjection Q) :
    ((1-Q)*P)ᴴ*((1-Q)*P) = safeGram P Q - (1-P) := by
  rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp.hermitian,hq.hermitian,
    Matrix.mul_assoc,← Matrix.mul_assoc (1-Q)]
  have he : (1-Q)*(1-Q)=1-Q := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hq.idem,sub_self,sub_zero]
  rw [he,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,hp.idem,← Matrix.mul_assoc,safeGram]
  abel

theorem avoid_proj (hp : IsProjection P) (hq : IsProjection Q)
    (hu : IsUnit (safeGram P Q).det) : IsProjection (avoid P Q) := by
  let B := (1-Q)*P
  let M := safeGram P Q
  have hem : M*(1-P)=1-P := by
    rw [show M=1-P*Q*P by rfl,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      Matrix.mul_sub P,Matrix.mul_one,hp.idem,sub_self,Matrix.mul_zero,sub_zero]
  have hv : M⁻¹*(1-P)=1-P := by
    conv_lhs => arg 2; rw [← hem]
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul M hu,Matrix.one_mul]
  have hb : B*(1-P)=0 := by
    unfold B
    rw [Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hp.idem,sub_self,Matrix.mul_zero]
  have hr : B*M⁻¹*(Bᴴ*B)=B := by
    rw [show Bᴴ*B = M-(1-P) from safe_gram hp hq,Matrix.mul_assoc,Matrix.mul_sub,
      Matrix.nonsing_inv_mul M hu,hv,Matrix.mul_sub,Matrix.mul_one,hb,sub_zero]
  change IsProjection (B*M⁻¹*Bᴴ)
  refine ⟨?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      conjTranspose_nonsing_inv,show Mᴴ=M from safe_star hp hq,Matrix.mul_assoc B M⁻¹]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ,hr]

theorem avoid_left (P : Square d) (hq : IsProjection Q) : Q*avoid P Q=0 := by
  unfold avoid
  dsimp only
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_sub,Matrix.mul_one,hq.idem,sub_self,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.zero_mul]

theorem avoid_field (hp : Entries .rational P) (hq : Entries .rational Q) :
    Entries .rational (avoid P Q) := by
  have hb := ((Entries.one .rational).sub hq).mul hp
  have hm : Entries .rational (safeGram P Q) :=
    (Entries.one .rational).sub ((hp.mul hq).mul hp)
  exact (hb.mul (Coeff.nonsingular hm)).mul hb.star

end BoundaryDomains.Payment
