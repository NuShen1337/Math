import Theoretical.Inverse.SignRepair.SignBasics

/-! # The two eigenspaces of conjugation by a reflection -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem twist_sign (s : Bool) (ha : Symmetry 1 A) (hb : Symmetry 1 B) :
    Symmetry 1 (twist s A B) := by
  apply sign_of_square
  · rw [twist,conjTranspose_smul,phase_star,conjTranspose_mul,conjTranspose_mul,ha.hermitian,
      hb.hermitian,Matrix.mul_assoc]
  · unfold twist
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,phase_square,one_smul,
      Matrix.mul_assoc (A*B),← Matrix.mul_assoc A (A*B),← Matrix.mul_assoc A A,ha.square,
      Matrix.one_mul,Matrix.mul_assoc A B,← Matrix.mul_assoc B B, hb.square, Matrix.one_mul,ha.square]

theorem mean_star (s : Bool) (ha : Symmetry 1 A) (hb : Symmetry 1 B) :
    (mean s A B)ᴴ = mean s A B := by
  rw [mean,conjTranspose_smul,star_div₀,star_one,star_ofNat,conjTranspose_add,hb.hermitian,
    (twist_sign s ha hb).hermitian]

theorem mean_fixed (ha : Symmetry 1 A) (h : A*B = phase s • (B*A)) : mean s A B = B := by
  have he : twist s A B = B := by
    rw [twist,h,Matrix.smul_mul,smul_smul,phase_square,one_smul,Matrix.mul_assoc,ha.square,
      Matrix.mul_one]
  rw [mean,he,← two_smul ℂ B,smul_smul]
  norm_num

theorem mean_sign (ha : Symmetry 1 A) (s : Bool) (B : Square d) :
    A * mean s A B = phase s • (mean s A B * A) := by
  have hl : A * twist s A B = phase s • (B*A) := by
    rw [twist,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,ha.square,Matrix.one_mul]
  have hr : twist s A B * A = phase s • (A*B) := by
    rw [twist,Matrix.smul_mul,Matrix.mul_assoc (A*B),ha.square,Matrix.mul_one]
  rw [mean,Matrix.mul_smul,Matrix.mul_add,hl,Matrix.smul_mul,Matrix.add_mul,hr,
    smul_comm (phase s),smul_add (phase s),smul_smul (phase s),phase_square,one_smul,add_comm]

theorem keep_sign (h : P*A = phase t • (A*P)) (g : P*B = phase s • (B*P)) (u : Bool) :
    P * mean u A B = phase s • (mean u A B * P) := by
  have he : P * (A*B*A) = phase s • (A*B*A*P) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_assoc A P,g,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc A (B*P),
      Matrix.mul_assoc B,h,Matrix.mul_smul,Matrix.mul_smul,smul_comm (phase s) (phase t),
      smul_smul (phase t),phase_square,one_smul]
    simp only [Matrix.mul_assoc]
  have ht : P * twist u A B = phase s • (twist u A B * P) := by
    rw [twist,Matrix.mul_smul,he,Matrix.smul_mul,smul_comm]
  rw [mean,Matrix.mul_smul,Matrix.mul_add,g,ht,Matrix.smul_mul,Matrix.add_mul,
    smul_comm (phase s),smul_add (phase s)]

end BoundaryDomains.Pauli
