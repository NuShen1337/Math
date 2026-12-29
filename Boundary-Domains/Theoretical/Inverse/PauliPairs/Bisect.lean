import Theoretical.Inverse.SignRepair.SignBasics

/-! # Each anticommuting partner halves every common invariant support -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem corner_square (hp : IsProjection P) (ha : Symmetry 1 A) (h : P*A = A*P) :
    P*A*(P*A) = P := by
  rw [← Matrix.mul_assoc,h, Matrix.mul_assoc A P P,hp.idem,← h,Matrix.mul_assoc,ha.square,
    Matrix.mul_one]

theorem cut_proj (hp : IsProjection P) (ha : Symmetry 1 A) (h : P*A = A*P) :
    IsProjection (spectral P (P*A) false) := by
  have he : spectral P (P*A) false = (2:ℂ)⁻¹ • (P+P*A) := rfl
  rw [he]
  constructor
  · rw [conjTranspose_smul,star_inv₀,star_ofNat,conjTranspose_add,conjTranspose_mul,
      hp.hermitian,ha.hermitian,← h]
  · have hr : P*A*P = P*A := by rw [h,Matrix.mul_assoc,hp.idem]
    have hl : P*(P*A) = P*A := by rw [← Matrix.mul_assoc,hp.idem]
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      hp.idem,hl,hr,corner_square hp ha h]
    module

theorem trace_cancel (hb : Symmetry 1 B) (h : P*B = B*P) (he : A*B = -(B*A)) :
    (P*A).trace = 0 := by
  have ht : B*(P*A)*B = -(P*A) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc P,he,Matrix.mul_neg,← Matrix.mul_assoc P,
      h,Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,hb.square,Matrix.one_mul]
  have hg : (B*(P*A)*B).trace = (P*A).trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hb.square,Matrix.one_mul]
  rw [ht,trace_neg] at hg
  exact neg_eq_self.mp hg

theorem double_rank (hp : IsProjection P) (ha : Symmetry 1 A) (hb : Symmetry 1 B)
    (h : P*A = A*P) (g : P*B = B*P) (he : A*B = -(B*A)) :
    P.rank = 2*(spectral P (P*A) false).rank := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul,Nat.cast_ofNat,← hp.trace_eq_rank,← (cut_proj hp ha h).trace_eq_rank]
  simp only [spectral,Reader.flip,Bool.false_eq_true,ite_false,trace_smul,trace_add,
    trace_cancel hb g he,smul_eq_mul]
  ring

theorem cut_commute (h : P*C = C*P) (k : A*C = C*A) :
    spectral P (P*A) false * C = C * spectral P (P*A) false := by
  have he : spectral P (P*A) false = (2:ℂ)⁻¹ • (P+P*A) := rfl
  rw [he,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,h,
    Matrix.mul_assoc P,k,← Matrix.mul_assoc,h,Matrix.mul_assoc]

end BoundaryDomains.Pauli
