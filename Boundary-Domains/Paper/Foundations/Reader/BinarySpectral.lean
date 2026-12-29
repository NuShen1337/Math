import Statement.Foundations.Reader.JointData
import Paper.Foundations.Packing.JointAtoms
import Theoretical.Foundations.Reader.SignRules

/-! # The two spectral events of one involution on a corner -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem Resolution.symmetry (h : Resolution K R) (c : Cell) : Symmetry K (sign R c) := by
  exact ⟨h.proj_total,h.sign_star c,h.sign_left c,h.sign_right c,h.sign_square c⟩

theorem Symmetry.product (ha : Symmetry K A) (hb : Symmetry K B) (hc : A*B=B*A) :
    Symmetry K (A*B) := by
  refine ⟨ha.carrier,?_,?_,?_,?_⟩
  · rw [conjTranspose_mul,ha.hermitian,hb.hermitian,hc]
  · rw [← Matrix.mul_assoc,ha.left]
  · rw [Matrix.mul_assoc,hb.right]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc B,hc.symm,Matrix.mul_assoc A B B,
      hb.square,ha.right,ha.square]

theorem Symmetry.flipped (h : Symmetry K A) (s : Bool) : Symmetry K (flip s A) := by
  cases s
  · exact h
  · change Symmetry K (-A)
    exact ⟨h.carrier,by rw [conjTranspose_neg,h.hermitian],by rw [Matrix.mul_neg,h.left],
      by rw [Matrix.neg_mul,h.right],by rw [neg_mul_neg,h.square]⟩

theorem Symmetry.spectral_left (h : Symmetry K A) (s : Bool) :
    K * spectral K A s = spectral K A s := by
  rw [spectral,Matrix.mul_smul,Matrix.mul_add,h.carrier.idem,(h.flipped s).left]

theorem Symmetry.spectral_right (h : Symmetry K A) (s : Bool) :
    spectral K A s * K = spectral K A s := by
  rw [spectral,Matrix.smul_mul,Matrix.add_mul,h.carrier.idem,(h.flipped s).right]

theorem Symmetry.spectral_proj (h : Symmetry K A) (s : Bool) : IsProjection (spectral K A s) := by
  have h' := h.flipped s
  constructor
  · rw [spectral,conjTranspose_smul,conjTranspose_add,h'.hermitian,h.carrier.hermitian]
    simp
  · rw [spectral,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      h'.left,h'.right,h'.square,h.carrier.idem,add_comm (flip s A) K,
      ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem Symmetry.disjoint (h : Symmetry K A) (s : Bool) :
    spectral K A s * spectral K A (!s) = 0 := by
  have e : flip (!s) A = -flip s A := by cases s <;> simp [flip]
  have h' := h.flipped s
  rw [spectral,spectral,e,← sub_eq_add_neg,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_sub,h.carrier.idem,h'.left,h'.right,h'.square]
  simp

theorem spectral_total (K A : Square d) :
    spectral K A false + spectral K A true = K := by
  change (2:ℂ)⁻¹ • (K+A) + (2:ℂ)⁻¹ • (K + -A) = K
  rw [← smul_add,show K+A+(K+ -A) = (2:ℂ) • K by rw [two_smul];abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem spectral_difference (K A : Square d) :
    spectral K A false - spectral K A true = A := by
  change (2:ℂ)⁻¹ • (K+A) - (2:ℂ)⁻¹ • (K + -A) = A
  rw [← smul_sub,show K+A-(K+ -A) = (2:ℂ) • A by rw [two_smul];abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end BoundaryDomains.Reader
